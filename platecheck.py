#!/usr/bin/env python3
"""PlateCheck: separation preview. Needs Ghostscript and: pip install pymupdf pillow numpy"""
import base64, glob, json, os, re, shutil, subprocess, sys, tempfile, threading, zlib
import tkinter as tk
from tkinter import ttk, filedialog, simpledialog, messagebox, colorchooser
import numpy as np
import fitz
from PIL import Image, ImageTk
Image.MAX_IMAGE_PIXELS = None

CFG = os.path.expanduser("~/.platecheck.json")
UNITS = {"mm": 25.4, "cm": 2.54, "inch": 1.0, "pt": 72.0, "pica": 6.0}  # per inch
PROCESS = {"Cyan": ((0,174,239),15), "Magenta": ((236,0,140),75),
           "Yellow": ((255,242,0),0), "Black": ((35,31,32),45)}
SPOTS = {  # preview function, PostScript spot function
 "Round": (lambda x,y: x*x+y*y, "{dup mul exch dup mul add 1 exch sub}"),
 "Ellipse": (lambda x,y: x*x+(y/.75)**2, "{.75 div dup mul exch dup mul add 1 exch sub}"),
 "Square": (lambda x,y: np.maximum(abs(x),abs(y)), "{abs exch abs 2 copy lt {exch} if pop 1 exch sub}"),
 "Line": (lambda x,y: abs(y), "{exch pop abs 1 exch sub}"),
 "Euclidean": (lambda x,y: np.where(abs(x)+abs(y)<=1, x*x+y*y, 2-((1-abs(x))**2+(1-abs(y))**2)),
   "{abs exch abs 2 copy add 1 gt {1 sub dup mul exch 1 sub dup mul add 1 sub}"
   " {dup mul exch dup mul add 1 exch sub} ifelse}")}

def find_gs():
    here = getattr(sys, "_MEIPASS", os.path.dirname(os.path.abspath(__file__)))
    for p in ("gs/bin/gswin64c.exe", "gs/gs"):  # copy packed inside the app
        if os.path.isfile(os.path.join(here, p)): return os.path.join(here, p)
    for n in ("gswin64c", "gswin32c", "gs"):
        if shutil.which(n): return shutil.which(n)
    for p in ("/opt/homebrew/bin/gs", "/usr/local/bin/gs", "/opt/local/bin/gs"):
        if os.path.exists(p): return p  # Finder-launched apps lack these in PATH
    hits = glob.glob(r"C:\Program Files*\gs\*\bin\gswin*c.exe")
    return sorted(hits)[-1] if hits else None

def preflight(page, plates, limit):
    out = []; mm = 25.4/72
    trim, bleed = page.trimbox, page.bleedbox
    gap = min(trim.x0-bleed.x0, trim.y0-bleed.y0, bleed.x1-trim.x1, bleed.y1-trim.y1)*mm
    out.append(f"Trim size: {trim.width*mm:.2f} x {trim.height*mm:.2f} mm (before page rotation)")
    out.append(f"Smallest bleed box margin: {gap:.2f} mm" + ("  <-- under 3 mm" if gap < 2.99 else ""))
    for i in page.get_image_info():
        a,b,c,d = i["transform"][:4]
        ppi = min(i["width"]*72/np.hypot(a,b), i["height"]*72/np.hypot(c,d))
        cs = i.get("cs-name","?")
        flag = ("  <-- low resolution" if ppi < 299 else "") + ("  <-- RGB" if "RGB" in cs else "")
        out.append(f"Image {i['width']}x{i['height']}: {ppi:.0f} ppi, {cs}{flag}")
    for f in page.get_fonts():
        if f[1] == "n/a": out.append(f"Font not embedded: {f[3]}")
    thin = sum(1 for d in page.get_drawings() if "s" in d["type"] and (d.get("width") or 0) < .25)
    if thin: out.append(f"Lines declared thinner than 0.25 pt: {thin}")
    if plates:
        total = sum(255-p["data"].astype(np.uint16) for p in plates.values())
        out.append(f"\nHighest total ink: {total.max()/2.55:.1f}%")
        out.append(f"Page area over {limit:g}%: {(total > limit*2.55+.5).mean()*100:.3f}%")
        out.append("\nAverage coverage per plate:")
        out += [f"  {n}: {(255-p['data'].mean())/2.55:.2f}%" for n,p in plates.items()]
    return "\n".join(out)

class App:
    def __init__(s, root):
        root.report_callback_exception = lambda *e: messagebox.showerror("PlateCheck error", "".join(__import__("traceback").format_exception(*e))[-1200:])
        s.root = root; root.title("PlateCheck"); root.geometry("1200x760")
        try: s.cfg = json.load(open(CFG))
        except Exception: s.cfg = {}
        s.doc = None; s.plates = {}; s.files = []; s.undo = []; s.page = 0
        s.tac = tk.BooleanVar(); s.limit = tk.DoubleVar(value=300); s.guides = tk.BooleanVar(); s.mask = None
        s.job = None; s.all = []; s.root_dir = ""; s.search = tk.StringVar()
        s.z, s.x, s.y = 0.2, 0.0, 0.0; s.start = s.measure = None; s.tables = {}; s.tcache = {}; s.quick = False; s.hq = None; s.sepjob = None; s.keep = {}; s.gen = 0; s.tile = None; s.tilejob = None; s.tile_timer = None; s.tile_fail = -1
        s.tmp = tempfile.TemporaryDirectory()
        s.tool = tk.StringVar(value="Pan"); s.unit = tk.StringVar(value=s.cfg.get("unit","mm"))
        s.mode = tk.StringVar(value="CMYK + Spot"); s.shape = tk.StringVar(value=s.cfg.get("shape","Round"))
        s.dpi = tk.IntVar(value=s.cfg.get("dpi",600)); s.odpi = tk.IntVar(value=s.cfg.get("odpi",2400)); s.lpi = tk.DoubleVar(value=s.cfg.get("lpi",150))
        s.dots = tk.BooleanVar(); s.grey = tk.BooleanVar(); s.opacity = tk.IntVar(value=100)
        s.build(); s.load_folder(s.cfg.get("folder"))

    def build(s):
        top = ttk.Frame(s.root, padding=4); top.pack(fill="x")
        for text, cmd in (("📁 Set folder", s.pick_folder), ("Import PDF", s.import_pdf), ("⚙ Settings", s.settings), ("✔ Preflight", s.check),
                          ("💾 Save as", s.save_as), ("↶ Undo", s.do_undo), ("Fit", s.fit),
                          ("◀", lambda: s.turn(-1)), ("▶", lambda: s.turn(1))):
            ttk.Button(top, text=text, command=cmd).pack(side="left", padx=2)
        ttk.Separator(top, orient="vertical").pack(side="left", fill="y", padx=6)
        for t in ("Pan", "Measure", "Add text", "Add box", "Add line", "Edit text"):
            ttk.Radiobutton(top, text=t, value=t, variable=s.tool, style="Toolbutton").pack(side="left", padx=2)
        ttk.OptionMenu(top, s.unit, s.unit.get(), *UNITS, command=lambda _: s.draw()).pack(side="right")
        ttk.Label(top, text="Unit").pack(side="right")
        s.status = ttk.Label(s.root, text="Pick a folder, then click a PDF. Scroll to zoom.", padding=3)
        s.status.pack(side="bottom", fill="x")
        left = ttk.Frame(s.root, padding=4); left.pack(side="left", fill="y")
        ttk.Label(left, text="Files").pack(anchor="w")
        ttk.Entry(left, textvariable=s.search).pack(fill="x")
        s.search.trace_add("write", lambda *a: s.show_files())
        hs = ttk.Scrollbar(left, orient="horizontal"); hs.pack(side="bottom", fill="x")
        s.list = tk.Listbox(left, width=34, exportselection=False, xscrollcommand=hs.set); s.list.pack(fill="y", expand=True)
        hs.config(command=s.list.xview)
        s.list.bind("<<ListboxSelect>>", lambda e: s.list.curselection() and
                    s.open(s.files[s.list.curselection()[0]]))
        right = ttk.Frame(s.root, padding=6); right.pack(side="right", fill="y")
        def label(t): ttk.Label(right, text=t).pack(anchor="w", pady=(8,0))
        def combo(var, values, cmd):
            c = ttk.Combobox(right, textvariable=var, values=values, state="readonly", width=16)
            c.pack(anchor="w"); c.bind("<<ComboboxSelected>>", lambda e: cmd())
        label("Color view"); combo(s.mode, ["CMYK + Spot", "RGB"], s.plate_panel)
        label("Plates (click square to recolor)")
        s.panel = ttk.Frame(right); s.panel.pack(anchor="w")
        ttk.Checkbutton(right, text="Dot preview", variable=s.dots, command=s.draw).pack(anchor="w", pady=(8,0))
        label("Dot shape"); combo(s.shape, list(SPOTS), s.draw)
        label("Screen ruling (LPI)")
        e = ttk.Entry(right, textvariable=s.lpi, width=8); e.pack(anchor="w"); e.bind("<Return>", lambda e: s.draw())
        label("Separation DPI (whole page)"); combo(s.dpi, [300,600,1200,2400], s.separate)
        label("Detail DPI (plate machine, 0 = off)"); combo(s.odpi, [0,1200,2400,4800], lambda: (setattr(s, "tile", None), s.draw()))
        ttk.Checkbutton(right, text="Show ink over limit (%)", variable=s.tac, command=s.draw).pack(anchor="w")
        lim = ttk.Entry(right, textvariable=s.limit, width=8); lim.pack(anchor="w")
        lim.bind("<Return>", lambda e: (setattr(s, "mask", None), s.draw()))
        ttk.Checkbutton(right, text="Trim (cyan) and bleed (red)", variable=s.guides, command=s.draw).pack(anchor="w")
        label("Opacity"); ttk.Scale(right, from_=10, to=100, variable=s.opacity,
                                    command=lambda _: s.draw()).pack(fill="x")
        ttk.Checkbutton(right, text="Greyscale", variable=s.grey, command=s.draw).pack(anchor="w")
        mid = ttk.Frame(s.root); mid.pack(fill="both", expand=True)
        mid.rowconfigure(1, weight=1); mid.columnconfigure(1, weight=1)
        s.rx = tk.Canvas(mid, height=22, bg="white", highlightthickness=0); s.rx.grid(row=0, column=1, sticky="ew")
        s.ry = tk.Canvas(mid, width=34, bg="white", highlightthickness=0); s.ry.grid(row=1, column=0, sticky="ns")
        s.cv = c = tk.Canvas(mid, bg="#777", highlightthickness=0); c.grid(row=1, column=1, sticky="nsew")
        c.bind("<Configure>", lambda e: s.draw()); c.bind("<ButtonPress-1>", s.press)
        c.bind("<B1-Motion>", s.drag); c.bind("<ButtonRelease-1>", s.release)
        c.bind("<Motion>", s.readout); c.bind("<MouseWheel>", lambda e: s.zoom(e, e.delta>0))
        c.bind("<Button-4>", lambda e: s.zoom(e, True)); c.bind("<Button-5>", lambda e: s.zoom(e, False))

    # ---------- files and separation ----------
    def save_cfg(s, **kw):
        s.cfg.update(kw); json.dump(s.cfg, open(CFG,"w"))
    def pick_folder(s):
        d = filedialog.askdirectory()
        if d: s.save_cfg(folder=d); s.load_folder(d)
    def load_folder(s, d):
        if not d or not os.path.isdir(d): return
        found = []
        for base, _, names in os.walk(d):
            found += [os.path.join(base,n) for n in names if n.lower().endswith(".pdf")]
            if not s.cfg.get("subfolders", True): break
        s.root_dir = d; s.all = sorted(found); s.show_files()
    def show_files(s):
        q = s.search.get().lower(); s.list.delete(0,"end")
        s.files = [f for f in s.all if q in os.path.relpath(f, s.root_dir).lower()]
        for f in s.files: s.list.insert("end", os.path.relpath(f, s.root_dir))
    def settings(s):
        win = tk.Toplevel(s.root); win.title("Settings"); win.transient(s.root)
        rows = [("Separation DPI (whole page)","dpi",tk.IntVar(value=s.dpi.get()),[300,600,1200,2400]),
                ("Detail DPI (plate machine, 0 = off)","odpi",tk.IntVar(value=s.odpi.get()),[0,1200,2400,4800]),
                ("Screen ruling (LPI)","lpi",tk.DoubleVar(value=s.lpi.get()),None),
                ("Unit","unit",tk.StringVar(value=s.unit.get()),list(UNITS)),
                ("Dot shape","shape",tk.StringVar(value=s.shape.get()),list(SPOTS)),
                ("Ghostscript path (blank = auto)","gs",tk.StringVar(value=s.cfg.get("gs","")),None)]
        for i,(text,_,var,values) in enumerate(rows):
            ttk.Label(win, text=text).grid(row=i, column=0, sticky="w", padx=8, pady=4)
            w = ttk.Combobox(win, textvariable=var, values=values, state="readonly") if values else ttk.Entry(win, textvariable=var)
            w.grid(row=i, column=1, padx=8)
        sub = tk.BooleanVar(value=s.cfg.get("subfolders", True))
        ttk.Checkbutton(win, text="Scan subfolders", variable=sub).grid(row=6, column=0, padx=8, sticky="w")
        def save():
            old = s.dpi.get(); new = {k: var.get() for _,k,var,_ in rows}
            s.save_cfg(subfolders=sub.get(), **new)
            for k in ("dpi","odpi","lpi","unit","shape"): getattr(s,k).set(new[k])
            s.tile = None
            win.destroy(); s.load_folder(s.cfg.get("folder"))
            if s.doc and old != new["dpi"]: s.separate(fit=True)
            else: s.draw()
        ttk.Button(win, text="Save", command=save).grid(row=6, column=1, pady=8)
    def import_pdf(s):
        f = filedialog.askopenfilename(filetypes=[("PDF","*.pdf")])
        if f: s.open(f)
    def open(s, path):
        try:
            s.doc = fitz.open(path); s.page = 0; s.undo = []; s.separate(fit=True)
        except Exception as ex: messagebox.showerror("Cannot open", str(ex))
    def turn(s, step):
        if s.doc and 0 <= s.page+step < len(s.doc):
            s.page += step; s.separate(fit=True)
    def preview(s):  # instant picture of the page while plates are being made
        try:
            cw, ch = max(50, s.cv.winfo_width()), max(50, s.cv.winfo_height())
            pg = s.doc[s.page]; k = min(cw/pg.rect.width, ch/pg.rect.height)
            pix = pg.get_pixmap(matrix=fitz.Matrix(k,k), alpha=False)
            s.img = ImageTk.PhotoImage(Image.frombytes("RGB", (pix.width,pix.height), pix.samples))
            s.cv.delete("all"); s.cv.create_image(0,0,image=s.img,anchor="nw")
            s.cv.create_text(10,10,anchor="nw",fill="#0a84ff",text="Separating plates…")
        except Exception: pass
    def gs_worker(s, job, cmd, d, prefix, gs):  # runs in a background thread
        kw = dict(stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)  # windowed apps have no stdin
        if sys.platform == "win32": kw["creationflags"] = 0x08000000  # no console window
        try:
            job["proc"] = proc = subprocess.Popen(cmd, **kw)
            if job["cancel"]: proc.kill()
            out = proc.communicate()[0] or ""
            if job["cancel"]: return
            if proc.returncode: raise RuntimeError(f"Ghostscript failed (code {proc.returncode}) at\n{gs}\n\n" + out[-800:])
            found = {}
            for f in os.listdir(d):
                m = re.match(r"^%s[.(](.+?)\)?\.tif$" % prefix, f)
                if m: found[m[1]] = os.path.join(d,f)
            if not found: raise RuntimeError("Ghostscript made no plates.\n\n" + out[-800:])
            job["data"] = {n: np.array(Image.open(f).convert("L")) for n,f in found.items()}
        except Exception as ex:
            job["error"] = str(ex)
        finally:
            job["done"] = True; shutil.rmtree(d, ignore_errors=True)
    def stop(s, job):
        if job:
            job["cancel"] = True
            try: job["proc"] and job["proc"].kill()
            except Exception: pass
    def separate(s, fit=False):  # runs Ghostscript in the background so the window stays responsive
        if not s.doc: return
        gs = s.cfg.get("gs") or find_gs()
        if not gs: return messagebox.showerror("Missing", "Please install Ghostscript first.")
        s.stop(s.sepjob); s.stop(s.tilejob); s.tilejob = None; s.tile = None; s.gen += 1  # older results are now stale
        if s.tile_timer: s.root.after_cancel(s.tile_timer); s.tile_timer = None
        if fit:
            if s.plates: s.keep = s.plates
            s.plates = {}; s.mask = None; s.plate_panel(); s.preview()
        s.status.config(text="Separating plates…"); s.root.config(cursor="watch")
        try:
            d = tempfile.mkdtemp(dir=s.tmp.name); src = os.path.join(d,"src.pdf"); s.doc.save(src)
        except Exception as ex:
            s.root.config(cursor=""); return messagebox.showerror("PlateCheck", str(ex))
        cmd = [gs,"-dSAFER","-dBATCH","-dNOPAUSE","-q","-dUseCropBox","-dTextAlphaBits=4","-dGraphicsAlphaBits=4","-sDEVICE=tiffsep",
               f"-r{s.dpi.get()}", f"-dFirstPage={s.page+1}", f"-dLastPage={s.page+1}", "-o", os.path.join(d,"p.tif"), src]
        job = s.sepjob = dict(cancel=False, proc=None, done=False, data=None, error=None)
        threading.Thread(target=s.gs_worker, args=(job, cmd, d, "p", gs), daemon=True).start()
        s.poll_sep(job, fit)
    def poll_sep(s, job, fit):
        if job is not s.sepjob: return  # replaced by a newer request
        if not job["done"]: return s.root.after(40, s.poll_sep, job, fit)
        s.sepjob = None; s.root.config(cursor="")
        if job["error"] or job["cancel"]:
            s.status.config(text="Separation failed")
            if job["error"]: messagebox.showerror("PlateCheck", job["error"])
            return
        old = s.plates or s.keep; s.plates = {}
        for n in sorted(job["data"], key=lambda n: list(PROCESS).index(n) if n in PROCESS else 9):
            color, angle = PROCESS.get(n, ((0,150,80),45))
            p = old.get(n) or dict(color=color, angle=tk.DoubleVar(value=angle), on=tk.BooleanVar(value=True))
            p["data"] = job["data"][n]; s.plates[n] = p
        s.keep = {}; s.mask = None; s.plate_panel()
        if fit: s.fit()
        s.status.config(text=f"Page {s.page+1}/{len(s.doc)} · {len(s.plates)} plates · {s.dpi.get()} dpi")
    # ---------- plate-machine detail: re-render only the visible area at the plate machine's dpi ----------
    def source(s, x0, y0, w, h, z):  # plate arrays + sampling box (+ whether the detail tile is used)
        W,H = s.size(); dpi = s.dpi.get()
        x1, y1 = min(W, x0+w/z), min(H, y0+h/z)
        T = s.tile
        if T and T["gen"] == s.gen and T["page"] == s.page and all(n in T["data"] for n in s.plates):
            k, f = T["dpi"]/72, 72/dpi
            th, tw = next(iter(T["data"].values())).shape
            b = ((x0*f-T["x0"])*k, (y0*f-T["y0"])*k, (x1*f-T["x0"])*k, (y1*f-T["y0"])*k)
            if b[0] >= -2 and b[1] >= -2 and b[2] <= tw+2 and b[3] <= th+2:
                return T["data"], (max(0,b[0]), max(0,b[1]), min(tw,b[2]), min(th,b[3])), True
        return {n: p["data"] for n,p in s.plates.items()}, (x0, y0, x1, y1), False
    def detail_label(s):
        o = s.odpi.get()
        if s.mode.get() == "RGB" or not s.plates or o <= s.dpi.get() or s.z <= 1: return ""
        if s.tile_fail == s.gen: return "Detail unavailable"
        if s.source(s.x, s.y, s.cv.winfo_width(), s.cv.winfo_height(), s.z)[2]: return f"Detail {o} dpi"
        return f"Loading {o} dpi detail…" if (s.tilejob or s.tile_timer) else ""
    def want_tile(s):  # called after every repaint: once the view settles, fetch the detail
        if s.tile_timer: s.root.after_cancel(s.tile_timer); s.tile_timer = None
        if not (s.doc and s.plates and not s.sepjob and s.mode.get() != "RGB" and s.odpi.get() > s.dpi.get()
                and s.z > 1 and s.tile_fail != s.gen): return
        if s.source(s.x, s.y, s.cv.winfo_width(), s.cv.winfo_height(), s.z)[2]: return
        s.tile_timer = s.root.after(350, s.start_tile)
    def start_tile(s):
        s.tile_timer = None
        if not (s.doc and s.plates and not s.sepjob): return
        gs = s.cfg.get("gs") or find_gs()
        if not gs: return
        dpi, o = s.dpi.get(), s.odpi.get(); W,H = s.size(); f = 72/dpi; k = o/72
        cw, ch = s.cv.winfo_width(), s.cv.winfo_height()
        v = [s.x*f, s.y*f, min(W, s.x+cw/s.z)*f, min(H, s.y+ch/s.z)*f]   # visible area, in points
        mx, my = (v[2]-v[0])*.3, (v[3]-v[1])*.3
        R = [max(0,v[0]-mx), max(0,v[1]-my), min(W*f,v[2]+mx), min(H*f,v[3]+my)]  # with a margin for panning
        area = lambda r: (r[2]-r[0])*(r[3]-r[1])*k*k
        if area(R) > 120e6: R = v
        if area(R) > 120e6 or R[2]-R[0] < 1 or R[3]-R[1] < 1: return
        page = s.doc[s.page]; box = page.cropbox
        r = fitz.Rect(*R)*page.derotation_matrix; r.normalize()  # view (rotated) -> page coordinates
        rb = fitz.Rect(r.x0+box.x0, r.y0+box.y0, r.x1+box.x0, r.y1+box.y0) & box
        if rb.is_empty: return
        s.stop(s.tilejob)
        try:
            d = tempfile.mkdtemp(dir=s.tmp.name); src = os.path.join(d,"tile.pdf")
            try: page.set_cropbox(rb); s.doc.save(src)
            finally: page.set_cropbox(box)
        except Exception: return
        cmd = [gs,"-dSAFER","-dBATCH","-dNOPAUSE","-q","-dUseCropBox","-sDEVICE=tiffsep",
               f"-r{o}", f"-dFirstPage={s.page+1}", f"-dLastPage={s.page+1}", "-o", os.path.join(d,"t.tif"), src]
        job = s.tilejob = dict(cancel=False, proc=None, done=False, data=None, error=None, gen=s.gen, page=s.page, R=R, o=o)
        threading.Thread(target=s.gs_worker, args=(job, cmd, d, "t", gs), daemon=True).start()
        s.draw(); s.poll_tile(job)
    def poll_tile(s, job):
        if job is not s.tilejob: return
        if not job["done"]: return s.root.after(60, s.poll_tile, job)
        s.tilejob = None
        if job["cancel"] or job["gen"] != s.gen or job["page"] != s.page: return
        if job["error"] or not job["data"]:
            s.tile_fail = s.gen; return s.draw()
        data, R = job["data"], job["R"]
        th, tw = max(a.shape for a in job["data"].values())
        data = {n: data.get(n, np.full((th,tw), 255, np.uint8)) for n in s.plates}  # a plate with no ink here may be omitted
        # safety check: the detail must line up with the whole-page plates, otherwise do not use it
        f = 72/s.dpi.get(); bx = [int(R[0]/f), int(R[1]/f), int(R[2]/f), int(R[3]/f)]
        if bx[2]-bx[0] >= 4 and bx[3]-bx[1] >= 4:
            diff = 0
            for n,p in s.plates.items():
                base = p["data"][bx[1]:bx[3], bx[0]:bx[2]].astype(np.float32)
                small = np.asarray(Image.fromarray(data[n]).resize((bx[2]-bx[0], bx[3]-bx[1]), Image.BOX), np.float32)
                diff = max(diff, float(np.abs(base-small).mean()))
            if diff > 18: s.tile_fail = s.gen; return s.draw()
        s.tile = dict(gen=job["gen"], page=job["page"], x0=R[0], y0=R[1], dpi=job["o"], data=data)
        s.draw()
    def plate_panel(s):
        for w in s.panel.winfo_children(): w.destroy()
        if s.mode.get()=="RGB":
            s.rgb = [tk.BooleanVar(value=True) for _ in range(3)]
            for n,v in zip(("Red","Green","Blue"), s.rgb):
                ttk.Checkbutton(s.panel, text=n, variable=v, command=s.draw).pack(anchor="w")
        else:
            for n,p in s.plates.items():
                row = ttk.Frame(s.panel); row.pack(anchor="w")
                b = tk.Label(row, bg="#%02x%02x%02x"%p["color"], width=2); b.pack(side="left")
                b.bind("<Button-1>", lambda e,p=p: s.recolor(p))
                ttk.Checkbutton(row, text=n, variable=p["on"], command=s.draw, width=13).pack(side="left")
                a = ttk.Entry(row, textvariable=p["angle"], width=4); a.pack(side="left")
                a.bind("<Return>", lambda e: s.draw())
        s.draw()
    def recolor(s, p):
        c = colorchooser.askcolor()[0]
        if c: p["color"] = tuple(int(v) for v in c); s.plate_panel()

    # ---------- rendering ----------
    def size(s):
        h,w = next(iter(s.plates.values()))["data"].shape; return w,h
    def spot_table(s):  # 1024x1024 rank-normalised spot function (keeps tint % = dot area %), 16-bit
        name = s.shape.get()
        if name not in s.tables:
            N = 1024; g = (np.arange(N)+.5)/N*2-1
            F = np.asarray(SPOTS[name][0](*np.meshgrid(g,g)), np.float64)
            T = np.searchsorted(np.sort(F, axis=None), F)/F.size
            s.tables[name] = (N, (T*65535).astype(np.uint16).ravel())
        return s.tables[name]
    def thr_map(s, x0, y0, w, h, z, ss, angle):  # threshold per sub-pixel, cached while view is unchanged
        key = (s.shape.get(), s.lpi.get(), s.dpi.get(), angle, x0, y0, w, h, z, ss)
        t = s.tcache.get(key)
        if t is None:
            N, T = s.spot_table(); dpi, L, a = s.dpi.get(), s.lpi.get(), np.radians(angle)
            k = z*ss
            X = (x0+(np.arange(w*ss)+.5)/k)/dpi
            Y = -(y0+(np.arange(h*ss)+.5)/k)/dpi
            c, sn = np.cos(a)*L, np.sin(a)*L
            fr = lambda q: (q-np.floor(q)).astype(np.float32)  # frac(a+b) = frac(frac a + frac b): exact far from origin
            ux, uy, vx, vy = fr(X*c), fr(Y*sn), fr(-X*sn), fr(Y*c)
            u = uy[:,None]+ux[None,:]; np.subtract(u, 1, out=u, where=u>=1)
            v = vy[:,None]+vx[None,:]; np.subtract(v, 1, out=v, where=v>=1)
            idx = (v*N).astype(np.int32); idx *= N; idx += (u*N).astype(np.int32)
            np.minimum(idx, N*N-1, out=idx)
            t = T.take(idx)
            if len(s.tcache) >= 5: s.tcache.pop(next(iter(s.tcache)))
            s.tcache[key] = t
        return t
    def render(s, x0, y0, w, h, z, overlay=True, quick=False):
        W,H = s.size(); dpi = s.dpi.get()
        w = max(1, min(w, int((W-x0)*z))); h = max(1, min(h, int((H-y0)*z)))
        if s.mode.get()=="RGB":
            k = dpi/72
            pix = s.doc[s.page].get_pixmap(matrix=fitz.Matrix(k*z,k*z), alpha=False,
                    clip=fitz.Rect(x0, y0, x0+w/z, y0+h/z)/k)
            rgb = np.frombuffer(pix.samples, np.uint8).reshape(pix.height,pix.width,3).astype(np.float32)
            for i,v in enumerate(s.rgb):
                if not v.get(): rgb[...,i] = 0
        else:
            rgb = np.full((h,w,3), 255, np.float32)
            cell = dpi/s.lpi.get()*z  # screen pixels per halftone cell
            dots = s.dots.get() and cell >= 6
            ss = 1 if quick else (3 if cell < 12 else 2 if cell < 40 else 1)  # anti-aliasing sub-samples
            src, box, _ = s.source(x0, y0, w, h, z)
            zz = w/max(1e-9, box[2]-box[0])  # screen pixels per source pixel
            for n,p in s.plates.items():
                if not p["on"].get(): continue
                if dots:
                    im = Image.fromarray(src[n]).resize((w*ss,h*ss), Image.BILINEAR if zz>1 else Image.BOX, box=box)
                    ink16 = (255-np.asarray(im)).astype(np.uint16)*257
                    hit = ink16 > s.thr_map(x0, y0, w, h, z, ss, p["angle"].get())
                    ink = hit.reshape(h,ss,w,ss).sum((1,3), dtype=np.float32)/(ss*ss) if ss>1 else hit.astype(np.float32)
                else:
                    im = Image.fromarray(src[n]).resize((w,h), Image.BICUBIC if zz>1 else Image.BOX, box=box)
                    ink = 1-np.asarray(im, np.float32)/255
                rgb *= 1-ink[...,None]*(1-np.array(p["color"], np.float32)/255)
        if s.grey.get(): rgb[:] = (rgb @ np.array([.299,.587,.114], np.float32))[...,None]
        rgb = 255-(255-rgb)*(s.opacity.get()/100)
        rgb = rgb.astype(np.uint8)
        if overlay and s.tac.get():  # measured on all plates at full resolution
            if s.mask is None:
                total = sum(255-p["data"].astype(np.uint16) for p in s.plates.values())
                s.mask = Image.fromarray((total > s.limit.get()*2.55+.5).astype(np.uint8)*255)
            vh,vw = rgb.shape[:2]
            m = s.mask.resize((vw,vh), Image.NEAREST if z>=1 else Image.BOX,
                              box=(x0, y0, min(W, x0+w/z), min(H, y0+h/z)))
            rgb[np.asarray(m) > 0] = (0,255,0)
        return Image.fromarray(rgb)
    def draw(s):  # merge bursts of events into one repaint
        if s.job is None: s.job = s.root.after(15, s.paint)
    def paint(s):
        s.job = None
        if not s.plates: return
        s.cv.delete("all")
        quick, s.quick = s.quick, False
        if s.hq: s.root.after_cancel(s.hq); s.hq = None
        s.img = ImageTk.PhotoImage(s.render(s.x, s.y, s.cv.winfo_width(), s.cv.winfo_height(), s.z, quick=quick))
        if quick: s.hq = s.root.after(250, s.draw)  # full-quality dots once zooming stops
        s.cv.create_image(0,0,image=s.img,anchor="nw")
        s.rulers(); s.draw_measure()
        msg = s.detail_label()
        if msg: s.cv.create_text(s.cv.winfo_width()-10, 10, anchor="ne", fill="#0a84ff", text=msg)
        s.want_tile()
        if s.guides.get():
            page = s.doc[s.page]; o = page.cropbox
            for box,color in ((page.trimbox,"#00bcd4"), (page.bleedbox,"red")):
                q = fitz.Rect(box.x0-o.x0, box.y0-o.y0, box.x1-o.x0, box.y1-o.y0)*page.rotation_matrix
                v = [(q.x0, s.x), (q.y0, s.y), (q.x1, s.x), (q.y1, s.y)]
                s.cv.create_rectangle(*[(a*s.dpi.get()/72-off)*s.z for a,off in v], outline=color, dash=(5,3))
        if s.dots.get() and s.dpi.get()/s.lpi.get()*s.z < 6:
            s.cv.create_text(10,10,anchor="nw",fill="red",text="Zoom in to see dots")
    def rulers(s):
        per_px = UNITS[s.unit.get()]/s.dpi.get()
        raw = 60/s.z*per_px; mag = 10**np.floor(np.log10(raw))
        step = next(m*mag for m in (1,2,5,10) if m*mag >= raw)
        for cv, off, length, horiz in ((s.rx,s.x,s.cv.winfo_width(),True), (s.ry,s.y,s.cv.winfo_height(),False)):
            cv.delete("all"); n = int(off*per_px/step)
            while (pos := (n*step/per_px-off)*s.z) < length:
                if horiz:
                    cv.create_line(pos,12,pos,22); cv.create_text(pos+2,8,text=f"{n*step:g}",anchor="w",font=("",7))
                else:
                    cv.create_line(24,pos,34,pos); cv.create_text(2,pos+7,text=f"{n*step:g}",anchor="w",font=("",7))
                n += 1
    def fit(s):
        if not s.plates: return
        s.root.update_idletasks(); W,H = s.size()
        s.z = min(s.cv.winfo_width()/W, s.cv.winfo_height()/H); s.x = s.y = 0; s.draw()
    def zoom(s, e, zin):
        if not s.plates: return
        px,py = s.x+e.x/s.z, s.y+e.y/s.z
        s.z = min(32, max(.02, s.z*(1.25 if zin else .8)))
        s.x, s.y = max(0, px-e.x/s.z), max(0, py-e.y/s.z); s.quick = True; s.draw()

    # ---------- tools ----------
    def pos(s, e): return (s.x+e.x/s.z, s.y+e.y/s.z)
    def press(s, e):
        if s.plates: s.start = s.pos(e); s.last = (e.x,e.y)
    def drag(s, e):
        if not s.start: return
        if s.tool.get()=="Pan":
            W,H = s.size()
            ox, oy = s.x, s.y
            s.x = min(W-1, max(0, s.x-(e.x-s.last[0])/s.z))
            s.y = min(H-1, max(0, s.y-(e.y-s.last[1])/s.z)); s.last=(e.x,e.y)
            s.cv.move("all", (ox-s.x)*s.z, (oy-s.y)*s.z); s.rulers()  # no re-render while dragging
        elif s.tool.get() in ("Measure","Add box","Add line"):
            s.measure = (s.start, s.pos(e)); s.draw_measure()
    def draw_measure(s):
        s.cv.delete("m")
        if not s.measure: return
        (ax,ay),(bx,by) = s.measure
        pts = [(ax-s.x)*s.z, (ay-s.y)*s.z, (bx-s.x)*s.z, (by-s.y)*s.z]
        s.cv.create_line(*pts, fill="#0a84ff", width=2, tags="m")
        k = UNITS[s.unit.get()]/s.dpi.get(); u = s.unit.get()
        s.cv.create_text(pts[2]+8, pts[3]+8, anchor="nw", fill="#0a84ff", tags="m",
            text=f"{np.hypot(bx-ax,by-ay)*k:.3f} {u}\nW {abs(bx-ax)*k:.3f}  H {abs(by-ay)*k:.3f}")
    def release(s, e):
        if not s.start: return
        tool, a, b = s.tool.get(), s.start, s.pos(e); s.start = None
        if tool=="Pan": return s.draw()
        if tool=="Measure": return
        page = s.doc[s.page]
        def pt(p): return fitz.Point(p[0]*72/s.dpi.get(), p[1]*72/s.dpi.get())*page.derotation_matrix
        span = None; text = None; size = 12
        if tool=="Edit text":
            for bl in page.get_text("dict")["blocks"]:
                for ln in bl.get("lines",[]):
                    for sp in ln["spans"]:
                        if pt(b) in fitz.Rect(sp["bbox"]): span = sp
            if not span: return
        if "text" in tool:
            text = simpledialog.askstring(tool, "Text:", initialvalue=span["text"] if span else "")
            if text is None: return
            size = simpledialog.askfloat(tool, "Size (pt):", initialvalue=round(span["size"],2) if span else 12)
        ink = simpledialog.askstring("Color", "C,M,Y,K in %:", initialvalue="0,0,0,100")
        s.measure = None
        if not ink or not size: return s.draw()
        try: color = [float(v)/100 for v in ink.split(",")]; assert len(color)==4
        except Exception: return messagebox.showerror("Color", "Use four numbers, like 0,100,100,0")
        s.undo = s.undo[-9:] + [s.doc.tobytes()]
        if span:
            page.add_redact_annot(fitz.Rect(span["bbox"]), fill=False)
            page.apply_redactions(images=fitz.PDF_REDACT_IMAGE_NONE, graphics=0)
            page.insert_text(span["origin"], text, fontsize=size, color=color)
        elif tool=="Add text": page.insert_text(pt(b), text, fontsize=size, color=color)
        elif tool=="Add line": page.draw_line(pt(a), pt(b), color=color, width=1)
        else: page.draw_rect(fitz.Rect(pt(a),pt(b)).normalize(), color=color, width=1)
        s.separate()
    def do_undo(s):
        if s.undo: s.doc = fitz.open("pdf", s.undo.pop()); s.separate()
    def readout(s, e):
        if not s.plates: return
        x,y = (int(v) for v in s.pos(e)); W,H = s.size()
        if x>=W or y>=H: return
        ink = {n:(255-int(p["data"][y,x]))/2.55 for n,p in s.plates.items()}
        s.status.config(text="  ".join(f"{n} {v:.0f}%" for n,v in ink.items()) + f"   |  Total ink {sum(ink.values()):.0f}%")

    def check(s):
        if not s.doc: return
        win = tk.Toplevel(s.root); win.title("Preflight, page %d" % (s.page+1))
        box = tk.Text(win, width=72, height=24); box.pack(fill="both", expand=True)
        box.insert("1.0", preflight(s.doc[s.page], s.plates, s.limit.get())); box.config(state="disabled")

    # ---------- export ----------
    def save_as(s):
        if not s.plates: return
        path = filedialog.asksaveasfilename(defaultextension=".png", filetypes=[
            ("PNG (current view colors)","*.png"), ("JPEG","*.jpg"), ("PDF with edits","*.pdf"),
            ("PostScript separations","*.ps"), ("TIFF plates","*.tif")])
        if not path: return
        ext = os.path.splitext(path)[1].lower(); dpi = s.dpi.get()
        if ext==".pdf": s.doc.save(path)
        elif ext==".ps": s.save_ps(path)
        elif ext==".tif":
            base = path[:-4]
            for n,p in s.plates.items():
                if p["on"].get():
                    Image.fromarray(p["data"]).save(f"{base}_{n}.tif", dpi=(dpi,dpi), compression="tiff_lzw")
        else:
            W,H = s.size(); out = Image.new("RGB",(W,H),"white")
            for y in range(0,H,1024): out.paste(s.render(0,y,W,min(1024,H-y),1,False), (0,y))
            out.save(path, dpi=(dpi,dpi), quality=95, subsampling=0)
        s.status.config(text="Saved " + path)
    def save_ps(s, path):
        W,H = s.size(); dpi = s.dpi.get(); w,h = W*72/dpi, H*72/dpi
        on = [(n,p) for n,p in s.plates.items() if p["on"].get()]
        with open(path,"wb") as f:
            f.write(f"%!PS-Adobe-3.0\n%%LanguageLevel: 3\n%%Pages: {len(on)}\n".encode())
            for i,(n,p) in enumerate(on,1):
                f.write(f"%%Page: {i} {i}\n%%PlateColor: {n}\n<< /PageSize [{w} {h}] >> setpagedevice\ngsave\n"
                    f"{s.lpi.get()} {p['angle'].get()} {SPOTS[s.shape.get()][1]} setscreen\n{w} {h} scale\n"
                    f"/DeviceGray setcolorspace\n<< /ImageType 1 /Width {W} /Height {H} /BitsPerComponent 8 "
                    f"/Decode [0 1] /ImageMatrix [{W} 0 0 {-H} 0 {H}] "
                    "/DataSource currentfile /ASCII85Decode filter /FlateDecode filter >> image\n".encode())
                f.write(base64.a85encode(zlib.compress(p["data"].tobytes()), wrapcol=80))
                f.write(b"~>\ngrestore\nshowpage\n")
            f.write(b"%%EOF\n")

if __name__ == "__main__":
    root = tk.Tk(); App(root); root.mainloop()
