#!/usr/bin/env python3
"""PlateCheck: separation preview. Needs Ghostscript and: pip install pymupdf pillow numpy"""
import base64, ctypes, concurrent.futures as cf, glob, hashlib, json, os, re, shutil, struct, subprocess, sys, tempfile, threading, time, zlib
import types
import tkinter as tk
import tkinter.font as tkfont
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

def preflight_data(page, plates, limit):
    mm = 25.4/72; trim, bleed = page.trimbox, page.bleedbox
    d = dict(trim=(trim.width*mm, trim.height*mm),
             gap=min(trim.x0-bleed.x0, trim.y0-bleed.y0, bleed.x1-trim.x1, bleed.y1-trim.y1)*mm,
             images=0, low=0, rgb=0, unembedded=0, thin=0, peak=None, over=None, cov={})
    for i in page.get_image_info():
        a,b,c,e = i["transform"][:4]
        ppi = min(i["width"]*72/np.hypot(a,b), i["height"]*72/np.hypot(c,e))
        d["images"] += 1; d["low"] += ppi < 299; d["rgb"] += "RGB" in i.get("cs-name","?")
    d["unembedded"] = sum(1 for f in page.get_fonts() if f[1] == "n/a")
    d["thin"] = sum(1 for g in page.get_drawings() if "s" in g["type"] and (g.get("width") or 0) < .25)
    if plates: d["peak"], d["over"], d["cov"] = ink_stats(plates, limit)
    return d


# ---------- Harlequin PGB page buffers (/Compressed 7, 1-bit) ----------
PGB_ORDER = ["cyan", "magenta", "yellow", "black"]
def pgb_info(path):
    """Header facts of one .pgb file (one plate)."""
    with open(path, "rb") as f: h = f.read(4096).decode("latin1")
    def num(k):
        m = re.search(r"/%s\s+(\d+)" % k, h); return int(m.group(1)) if m else 0
    if num("Compressed") != 7 or num("RasterDepth") != 1: raise ValueError("only /Compressed 7, 1-bit PGB files are supported")
    m = re.search(r"/JobName\s*\((.*?)\)\s*\r?\n", h, re.S); full = (m.group(1) if m else os.path.basename(path)).replace("\\(", "(").replace("\\)", ")")
    base = re.sub(r"^\d+\.\s+", "", re.sub(r"\s*\([^()]*\)\s*$", "", full)).strip() or full
    name = (re.search(r"/ColorName\s*\((.*?)\)", h) or [0, os.path.basename(path)])[1]
    rgb = re.search(r"/sRGBEquivalent\s*\[\s*([\d.]+)\s+([\d.]+)\s+([\d.]+)", h)
    cm = re.search(r"/CMYKEquivalent\s*\[\s*([\d.]+)\s+([\d.]+)\s+([\d.]+)\s+([\d.]+)", h)
    info = dict(path=path, job=base, color=name, cmyk=tuple(float(v) for v in cm.groups()) if cm else None, rgb=tuple(round(float(v)*255) for v in rgb.groups()) if rgb else None,
                bh=num("BandHeight"), bl=num("BytesInLine"), nb=num("MaxBand"), W=num("ImageWidth"), H=num("ImageHeight"),
                pu=num("PackingUnit") or 8, hbf=bool(re.search(r"/HighByteFirst\s+true", h)),
                device=(re.search(r"/DeviceName\s*\((.*?)\)", h) or [0, ""])[1], cassette=(re.search(r"/cassette\s*\((.*?)\)", h) or [0, ""])[1].strip(),
                res=num("XResolution") or 2400, nsep=num("NumSeparations"), jobno=num("JobNumber"), page=num("PageNumber"))
    info["key"] = (info["jobno"], info["page"], info["W"], info["H"], base)
    return info

def pgb_plate_rank(i):
    n = i["color"].lower()
    return (PGB_ORDER.index(n), n) if n in PGB_ORDER else (9, n)

def pgb_group(paths):
    """Group plate files of the same job. Returns {first_path: [info, ...]}."""
    groups = {}
    for p_ in sorted(paths):
        try: i = pgb_info(p_)
        except Exception: continue
        groups.setdefault(i["key"], []).append(i)
    out = {}
    for infos in groups.values():
        infos.sort(key=pgb_plate_rank); out[infos[0]["path"]] = infos
    return out

_DEC = False
def pgb_lib():
    """The compiled helpers (pgbdec.c) if they are installed next to the app, else None (a slower Python path is used)."""
    global _DEC
    if _DEC is not False: return _DEC
    _DEC = None
    names = ["pgbdec.dll"] if sys.platform == "win32" else ["libpgbdec.dylib"] if sys.platform == "darwin" else ["libpgbdec.so"]
    for d in (getattr(sys, "_MEIPASS", None), os.path.dirname(os.path.abspath(__file__)), os.getcwd()):
        for n in names:
            if d and os.path.exists(os.path.join(d, n)):
                try:
                    lib = ctypes.CDLL(os.path.join(d, n)); V, I, L = ctypes.c_void_p, ctypes.c_int, ctypes.c_int64
                    lib.pgb_unpack.argtypes = [ctypes.c_char_p, L, V, L, L]; lib.pgb_unpack.restype = I
                    lib.pgb_finish.argtypes = [V, I, I, I]; lib.pgb_finish.restype = None
                    lib.pgb_rowsum16.argtypes = [V, I, I, I, V]; lib.pgb_rowsum16.restype = None
                    _DEC = lib; return lib
                except Exception: pass
    return None

def pgb_unpack(x, size):
    """Expand one compressed band. The result is still XOR-delta coded."""
    out = bytearray(size + 70000)
    if not x: return out
    if x[0] != 7: raise ValueError("unknown band type %d" % x[0])
    p_, n, ff = 1, 0, b"\xff"
    while p_ < len(x):
        o = x[p_]; p_ += 1
        if o == 0xff: break                                   # end of band
        if o in (0xfb, 0xfc):                                 # run of 00 (8 / 16 bit count)
            w = 1 if o == 0xfb else 2; n += int.from_bytes(x[p_:p_+w], "little"); p_ += w
        elif o in (0xfd, 0xfe):                               # run of FF
            w = 1 if o == 0xfd else 2; k = int.from_bytes(x[p_:p_+w], "little"); p_ += w
            out[n:n+k] = ff*k; n += k
        elif o > 0xc8:                                        # plain literals
            k = o - 0xc8; out[n:n+k] = x[p_:p_+k]; n += k; p_ += k
        elif o == 0xc8: raise ValueError("opcode C8 has not been seen; format unknown")
        elif o < 0x72:                                        # (3..40) x 00, then 1..3 literals
            fam, z = divmod(o, 38); n += z + 3; k = fam + 1
            out[n:n+k] = x[p_:p_+k]; n += k; p_ += k
        elif o < 0x98:                                        # (3..40) x FF, then 1 literal
            k = o - 0x72 + 3; out[n:n+k] = ff*k; n += k; out[n] = x[p_]; n += 1; p_ += 1
        else:                                                 # bitmask group: 1..48 bytes
            length = o - 0x97
            for s_ in range(0, length, 8):
                mask = x[p_]; p_ += 1
                for i in range(min(8, length - s_)):
                    if mask >> i & 1: out[n + s_ + i] = x[p_]; p_ += 1
            n += length
    if n != size: raise ValueError(f"band decoded to {n} bytes, expected {size}")
    return out

class PGBFile:
    def __init__(self, info):
        self.i = info; n = info["nb"]
        with open(info["path"], "rb") as f: f.seek(4096); t_ = f.read(12*n)
        self.sizes = struct.unpack_from("<%dI" % n, t_, 0); self.offs = struct.unpack_from("<%dQ" % n, t_, 4*n)
    def lines(self, b): return min(self.i["bh"], self.i["H"] - b*self.i["bh"])
    def band(self, b):
        """Band b as a (lines, BytesInLine) array of raster bytes in pixel order: 1 = ink, leftmost pixel = highest bit.
        (The RIP stores 64-bit words: inside every 8 bytes the byte order is reversed, so it is put right here.)"""
        ln, bl = self.lines(b), self.i["bl"]
        if self.sizes[b]:
            with open(self.i["path"], "rb") as f: f.seek(self.offs[b]); x = f.read(self.sizes[b])
        else: x = b""
        g = self.i["pu"] // 8; lib = pgb_lib()
        if lib:   # compiled path: unpack, delta-decode and word-swap in C
            cap = ln*bl + 70000; out = np.zeros(cap, np.uint8); rc = lib.pgb_unpack(x, len(x), out.ctypes.data, ln*bl, cap)
            if rc: raise ValueError(f"PGB band {b} could not be decoded (code {rc})")
            a = out[:ln*bl].reshape(ln, bl); swap8 = g == 8 and not self.i["hbf"] and bl % 8 == 0
            lib.pgb_finish(a.ctypes.data, ln, bl, int(swap8))
            if g > 1 and not swap8 and not self.i["hbf"] and bl % g == 0: a = np.ascontiguousarray(a.reshape(ln, bl // g, g)[:, :, ::-1]).reshape(ln, bl)
            return a
        raw = np.frombuffer(pgb_unpack(x, ln*bl), np.uint8, ln*bl)
        a = np.bitwise_xor.accumulate(raw.reshape(ln, bl), axis=0)   # PackingUnit 64 with HighByteFirst false: bytes sit reversed inside every 8-byte word
        if g > 1 and not self.i["hbf"] and bl % g == 0: a = np.ascontiguousarray(a.reshape(ln, bl // g, g)[:, :, ::-1]).reshape(ln, bl)
        return a

def pgb_ping():
    time.sleep(0.3); return os.getpid()

def pgb_cache_dir():
    d = os.path.join(os.path.dirname(CFG), ".platecheck_cache"); os.makedirs(d, exist_ok=True); return d

def tmp_name(final):  # every process writes its own temp file, so two jobs for the same plate can never collide
    return f"{final}.{os.getpid()}.{os.urandom(3).hex()}.tmp"

def finish_file(tmp, final):
    try: os.replace(tmp, final)
    except OSError:   # another process finished the same file first (Windows refuses to replace a file in use): keep theirs
        if os.path.exists(final):
            try: os.remove(tmp)
            except OSError: pass
        else: raise

def pgb_prune_cache(limit_gb=12):
    """Keep the overview cache below limit_gb by deleting the least recently used files (and stale temp files)."""
    try:
        d = pgb_cache_dir()
        for n in os.listdir(d):
            if n.endswith(".tmp") and time.time() - os.path.getmtime(os.path.join(d, n)) > 900:
                try: os.remove(os.path.join(d, n))
                except OSError: pass
        d = pgb_cache_dir(); fs = sorted((os.stat(os.path.join(d, n)) .st_atime, os.path.join(d, n)) for n in os.listdir(d))
        total = sum(os.path.getsize(p_) for _, p_ in fs)
        for _, p_ in fs:
            if total <= limit_gb * 2**30: break
            total -= os.path.getsize(p_); os.remove(p_)
    except Exception: pass

PGBX_SW = 1024   # stripe width in bytes (8192 pixels)
def pgbx_path(path):
    st = os.stat(path); return os.path.join(pgb_cache_dir(), hashlib.sha1(f"v3|{os.path.abspath(path)}|{st.st_size}|{st.st_mtime_ns}".encode()).hexdigest() + ".pgbx")

class PGBXWriter:
    def __init__(self, path, info):
        self.path, self.i = path, info; self.ns = -(-info["bl"] // PGBX_SW); n = info["nb"]
        self.tmp = tmp_name(path); self.f = open(self.tmp, "wb"); self.f.write(b"PGBX1\0\0\0" + struct.pack("<6I", n, info["bh"], info["bl"], info["W"], info["H"], PGBX_SW)); self.f.write(b"\0" * (n*self.ns*12))
        self.offs = np.zeros((n, self.ns), np.uint64); self.lens = np.zeros((n, self.ns), np.uint32)
    def add_band(self, b, a):
        for si in range(self.ns):
            z = zlib.compress(np.ascontiguousarray(a[:, si*PGBX_SW:(si+1)*PGBX_SW]).tobytes(), 1)
            self.offs[b, si] = self.f.tell(); self.lens[b, si] = len(z); self.f.write(z)
    def close(self):
        self.f.seek(32); self.f.write(self.offs.tobytes()); self.f.write(self.lens.tobytes()); self.f.close(); finish_file(self.tmp, self.path)

class PGBXReader:
    def __init__(self, path, info):
        self.i = info; self.f = open(path, "rb"); h = self.f.read(32); n, self.bh, self.bl, self.W, self.H, self.sw = struct.unpack("<6I", h[8:32]); self.ns = -(-self.bl // self.sw)
        idx = self.f.read(n*self.ns*12); self.offs = np.frombuffer(idx[:n*self.ns*8], np.uint64).reshape(n, self.ns); self.lens = np.frombuffer(idx[n*self.ns*8:], np.uint32).reshape(n, self.ns)
    def block(self, b, r0, r1, bx0, bx1):
        ln = min(self.bh, self.H - b*self.bh); parts = []
        for si in range(bx0 // self.sw, (bx1 - 1) // self.sw + 1):
            wd = min(self.sw, self.bl - si*self.sw); self.f.seek(int(self.offs[b, si]))
            raw = np.frombuffer(zlib.decompress(self.f.read(int(self.lens[b, si]))), np.uint8).reshape(ln, wd)
            parts.append(raw[r0:r1, max(bx0 - si*self.sw, 0): min(bx1 - si*self.sw, wd)])
        return np.concatenate(parts, axis=1)

def pgb_preview_job(path, scales):
    """One decoding pass over the plate: writes the overview at every scale s (2400/s dpi) as memory-mapped .npy files
    (uint8, 255 = no ink, not rotated). Without the compiled helpers it also writes the decoded bands as compressed
    stripes (.pgbx) so zooming stays fast. Returns {scale: file}. Existing files are reused."""
    st = os.stat(path); base = hashlib.sha1(f"v2|{os.path.abspath(path)}|{st.st_size}|{st.st_mtime_ns}".encode()).hexdigest()
    outs = {s_: os.path.join(pgb_cache_dir(), f"{base}_{s_}.npy") for s_ in scales}
    lib = pgb_lib(); todo = [s_ for s_ in scales if not os.path.exists(outs[s_])]; xp = pgbx_path(path); need_x = lib is None and not os.path.exists(xp)
    if not todo and not need_x: return outs
    f = PGBFile(pgb_info(path)); i = f.i; dims = {s_: (i["H"] // s_, i["W"] // s_) for s_ in todo}
    tmps = {s_: tmp_name(outs[s_]) for s_ in todo}
    mm = {s_: np.lib.format.open_memmap(tmps[s_], mode="w+", dtype=np.uint8, shape=dims[s_]) for s_ in todo}
    fast = lib is not None and 16 in todo and i["bl"] >= 2*dims[16][1] and i["bl"] % 8 == 0; other = [s_ for s_ in todo if not (fast and s_ == 16)]
    carry = {s_: None for s_ in other}; row = {s_: 0 for s_ in other}; wr = PGBXWriter(xp, i) if need_x else None
    if fast: acc = np.zeros(i["bl"] // 2 + 8, np.uint32); filled = 0; row16 = 0; w16 = dims[16][1]
    for b in range(i["nb"]):
        ln = f.lines(b)
        if ln <= 0: break
        a = f.band(b)
        if wr: wr.add_band(b, a)
        if fast:   # 16 x 16 pixel blocks: count the ink bits in C, one output line per 16 input lines
            r = 0
            while r < ln:
                take = min(16 - filled, ln - r); lib.pgb_rowsum16(a.ctypes.data + r*i["bl"], take, i["bl"], w16, acc.ctypes.data); filled += take; r += take
                if filled == 16:
                    if row16 < dims[16][0]: mm[16][row16] = np.uint8(np.round(255 - acc[:w16] * (255.0 / 256)))
                    row16 += 1; acc[:] = 0; filled = 0
        if not other: continue
        cols = {s_: np.empty((ln, dims[s_][1]), np.uint16) for s_ in other}
        for r in range(0, ln, 256):   # in chunks: unpacking a whole band at once would need 250 MB
            bits = np.unpackbits(a[r:r+256], axis=1)
            for s_ in other:
                w = dims[s_][1]; cols[s_][r:r+256] = bits[:, :w*s_].reshape(len(bits), w, s_).sum(2, dtype=np.uint16)
        for s_ in other:
            c = cols[s_] if carry[s_] is None else np.concatenate([carry[s_], cols[s_]]); m = len(c) // s_
            if m: mm[s_][row[s_]:row[s_]+m] = np.uint8(np.round(255 - c[:m*s_].reshape(m, s_, -1).sum(1, dtype=np.uint32) * (255.0 / (s_*s_))))
            row[s_] += m; carry[s_] = c[m*s_:]
    for s_ in todo:
        mm[s_].flush(); del mm[s_]; finish_file(tmps[s_], outs[s_])
    if wr: wr.close()
    return outs

def pgb_tile_job(path, k, X0, Y0, X1, Y1):
    """Rectangle of the rotated artwork at 2400/k dpi (full detail when k = 1): uint8 coverage, 255 = no ink.
    X/Y are rotated-image pixels at full resolution and must be multiples of k."""
    f = PGBFile(pgb_info(path)); i = f.i; Wo = i["W"]; bh = i["bh"]
    xp = pgbx_path(path); rd = PGBXReader(xp, i) if os.path.exists(xp) else None   # decoded stripes: no RIP decoding needed
    xlo, xhi = Wo - Y1, Wo - Y0                 # rotated Y is original x, mirrored
    bx0, bx1 = xlo // 8, (xhi + 7) // 8
    parts = []
    for b in range(X0 // bh, (X1 - 1) // bh + 1):
        ln = f.lines(b); r0 = max(X0, b*bh) - b*bh; r1 = min(X1, b*bh + ln) - b*bh
        parts.append(rd.block(b, r0, r1, bx0, bx1) if rd else f.band(b)[r0:r1, bx0:bx1])
    bits = np.unpackbits(np.concatenate(parts), axis=1, bitorder="big")[:, xlo - bx0*8: xhi - bx0*8]
    T = bits[:, ::-1].T                          # rows = rotated Y, cols = rotated X
    if k > 1:
        hh, ww = (T.shape[0] // k) * k, (T.shape[1] // k) * k
        T = T[:hh, :ww].reshape(hh // k, k, ww // k, k).sum((1, 3), dtype=np.uint32) * (255.0 / (k*k))
        return np.uint8(np.round(255 - T))
    return np.uint8(255 - T.astype(np.uint8) * 255)

def pgb_tiff_job(path, out):
    """Full-resolution 1-bit Deflate TIFF (original orientation), one strip per band."""
    f = PGBFile(pgb_info(path)); i = f.i; w, h, rps = i["W"], i["H"], i["bh"]; rb = (w + 7) // 8
    offs, lens = [], []
    with open(out, "wb") as o:
        o.write(b"II*\0\0\0\0\0")
        for b in range(i["nb"]):
            if f.lines(b) <= 0: break
            z = zlib.compress(f.band(b)[:, :rb].tobytes(), 6); offs.append(o.tell()); lens.append(len(z)); o.write(z)
        def blob(fmt, vals):
            if o.tell() % 2: o.write(b"\0")
            at = o.tell(); o.write(struct.pack("<%d%s" % (len(vals), fmt), *vals)); return at
        po, pl = blob("I", offs), blob("I", lens); res = blob("I", [i["res"], 1])
        tags = [(256,4,1,w), (257,4,1,h), (258,3,1,1), (259,3,1,8), (262,3,1,0), (273,4,len(offs),po), (278,4,1,rps),
                (279,4,len(lens),pl), (282,5,1,res), (283,5,1,res), (296,3,1,2)]
        if o.tell() % 2: o.write(b"\0")
        ifd = o.tell(); o.write(struct.pack("<H", len(tags)))
        for tg in tags: o.write(struct.pack("<HHII", *tg))
        o.write(b"\0\0\0\0"); o.seek(4); o.write(struct.pack("<I", ifd))
    return out

def pgb_profile_job(path, k, X0, Y0, X1, Y1, p0, p1, res=2400, aperture_mm=0.5):
    """Dot % along the line p0 -> p1 (full-resolution rotated pixels), each sample averaged over an aperture_mm square."""
    T = pgb_tile_job(path, k, X0, Y0, X1, Y1); ppm = res/k/25.4
    L = float(np.hypot(p1[0]-p0[0], p1[1]-p0[1]))/(res/25.4)            # length in mm
    n = int(min(800, max(30, L/0.2))); u = np.linspace(0, 1, n)
    cx = (p0[0] + (p1[0]-p0[0])*u - X0)/k; cy = (p0[1] + (p1[1]-p0[1])*u - Y0)/k
    hw = max(1, int(round(aperture_mm*ppm/2))); h, w = T.shape
    ii = np.zeros((h+1, w+1), np.int64); ii[1:, 1:] = np.cumsum(np.cumsum(255 - T.astype(np.int16), 0, dtype=np.int64), 1)
    x0 = np.clip(np.round(cx-hw).astype(int), 0, w-1); x1 = np.clip(np.round(cx+hw).astype(int)+1, 1, w)
    y0 = np.clip(np.round(cy-hw).astype(int), 0, h-1); y1 = np.clip(np.round(cy+hw).astype(int)+1, 1, h)
    s_ = ii[y1, x1] - ii[y0, x1] - ii[y1, x0] + ii[y0, x0]
    return u*L, s_/((x1-x0)*(y1-y0))/2.55

def pgb_screen_job(path):
    """Measure the screen of one plate from its dots: (ruling in lpi, angle in degrees, tint %) or None. Uses a flat mid-tint patch."""
    info = pgb_info(path); f = PGBFile(info); bh = info["bh"]
    ov = np.load(pgb_preview_job(path, [16])[16], mmap_mode="r"); H, W = ov.shape; best = None
    for B in (256, 128):   # 4096 px, then 2048 px patches (in overview pixels)
        nr, nc = H // B, W // B
        if nr < 1 or nc < 1: continue
        a = (255 - np.asarray(ov[:nr*B, :nc*B], dtype=np.float32)) / 255; blk = a.reshape(nr, B, nc, B); mean, std = blk.mean((1,3)), blk.std((1,3))
        ok = (mean > 0.2) & (mean < 0.8) & (std < 0.30)
        if ok.any():
            r, c = np.argwhere(ok)[np.argmin(std[ok])]; best = (int(r)*B*16, int(c)*B*16, B*16, float(mean[r, c])); break
    if best is None: return None
    y0, x0, n, m = best; rows = []
    for b in range(y0 // bh, (y0 + n - 1) // bh + 1):
        a_ = f.band(b); r0 = max(y0, b*bh) - b*bh; r1 = min(y0 + n, b*bh + len(a_)) - b*bh; rows.append(a_[r0:r1, x0//8: x0//8 + n//8])
    bits = np.unpackbits(np.concatenate(rows), axis=1).astype(np.float32); bits -= bits.mean()
    F = np.abs(np.fft.fftshift(np.fft.fft2(bits * (np.hanning(n)[:, None] * np.hanning(n)[None, :])))); cy = cx = n // 2
    yy, xx = np.indices(F.shape); ring = np.hypot(yy - cy, xx - cx) / n * info["res"]
    G = np.where((ring > 120) & (ring < 240), F, 0); ky, kx = np.unravel_index(np.argmax(G), G.shape)
    if ky < 1 or kx < 1 or ky >= n-1 or kx >= n-1: return None
    def sub(v0, v1, v2): d = v0 - 2*v1 + v2; return 0.0 if d == 0 else 0.5*(v0 - v2)/d   # peak position between bins
    fy, fx = (ky + sub(G[ky-1,kx], G[ky,kx], G[ky+1,kx]) - cy) / n, (kx + sub(G[ky,kx-1], G[ky,kx], G[ky,kx+1]) - cx) / n
    return float(np.hypot(fx, fy) * info["res"]), float(np.degrees(np.arctan2(-fy, fx)) % 90), round(m*100)

def ink_stats(plates, limit):
    """Peak total ink, % of area over the limit and per-plate coverage, from plate arrays (255 = no ink)."""
    arr = {n: (p["lv"][max(p["lv"])] if "lv" in p else p["data"]) for n,p in plates.items()}
    H = next(iter(arr.values())).shape[0]; peak = over = cells = 0
    for y in range(0, H, 512):  # in strips, so a big page does not need a second full copy in memory
        tot = sum(255 - a[y:y+512].astype(np.uint16) for a in arr.values())
        peak = max(peak, int(tot.max())); over += int((tot > limit*2.55 + .5).sum()); cells += tot.size
    return peak/2.55, over/cells*100, {n: (255 - float(a.mean()))/2.55 for n,a in arr.items()}

# ---------- process colours: Neugebauer model with real overprint colours (SWOP-like), instead of multiplying four tints ----------
NEUG = None
def neugebauer(c, m, y, k):
    """Colour of C/M/Y/K dot areas (arrays 0..1) printed on white paper, as float RGB 0..255."""
    global NEUG
    if NEUG is None:
        base = {(0,0,0): (255,255,255), (1,0,0): (0,174,239), (0,1,0): (236,0,140), (0,0,1): (255,242,0),
                (1,1,0): (46,49,146), (1,0,1): (0,166,81), (0,1,1): (237,28,36), (1,1,1): (54,54,56)}
        P = np.zeros((2,2,2,2,3), np.float32)
        for (ci,mi,yi), rgb in base.items(): P[ci,mi,yi,0] = rgb; P[ci,mi,yi,1] = np.array(rgb, np.float32) * np.array((35,31,32), np.float32) / 255
        NEUG = P.reshape(16, 3)
    h, w = c.shape; two = lambda a: np.stack([1 - a, a])
    w1 = (two(c)[:, None] * two(m)[None]).reshape(4, h, w); w2 = (w1[:, None] * two(y)[None]).reshape(8, h, w); w3 = (w2[:, None] * two(k)[None]).reshape(16, h*w)
    out = np.empty((h, w, 3), np.float32)
    for ch in range(3): out[..., ch] = (NEUG[:, ch] @ w3).reshape(h, w)
    return out

MACHINE_DPI, MACHINE_LPI = 2400, 175   # the one plate setter used here (dot shape is always Euclidean)

def rot_pt(k, x, y, W, H):
    """Point (x, y) in a W x H image after k counter-clockwise quarter turns: returns x, y, new W, new H."""
    for _ in range(k % 4): x, y, W, H = y, W - x, H, W
    return x, y, W, H
def unrot_pt(k, x, y, W, H):
    """Inverse of rot_pt: (x, y) in the rotated W x H image back to the unrotated image."""
    for _ in range(k % 4): x, y, W, H = H - y, x, H, W
    return x, y, W, H
def rot_rect(k, r, W, H):
    (xa, ya), (xb, yb) = rot_pt(k, r[0], r[1], W, H)[:2], rot_pt(k, r[2], r[3], W, H)[:2]
    return min(xa, xb), min(ya, yb), max(xa, xb), max(ya, yb)

# ---------- look and feel ----------
BG, PANEL, BORDER, MAT, ACCENT, TEXT, MUTED = "#FFFFFF", "#F4F4F5", "#E4E4E7", "#27272A", "#2563EB", "#18181B", "#71717A"
OK, WARN, TRIM, BLEED = "#15803D", "#C2410C", "#06B6D4", "#EF4444"
FONTS = {}
def init_fonts(root):
    fam = set(tkfont.families(root))
    pick = lambda opts: next((o for o in opts if o in fam), "TkDefaultFont")
    ui = pick(("Plus Jakarta Sans", "Segoe UI", "SF Pro Text", "Helvetica Neue", "Arial"))
    mono = pick(("JetBrains Mono", "Consolas", "Menlo", "Courier New"))
    FONTS.update(ui=(ui,10), uib=(ui,10,"bold"), small=(ui,9), h=(ui,13,"bold"), mono=(mono,9), monos=(mono,8))

class Btn(tk.Label):  # flat label that behaves like a button (works the same on Windows and macOS)
    KINDS = {"plain": (BG, TEXT, PANEL), "ghost": (BG, TEXT, PANEL), "primary": (ACCENT, "#FFFFFF", "#1D4ED8"), "dark": (TEXT, "#FFFFFF", "#3F3F46")}
    def __init__(self, master, text, command=None, kind="plain", padx=12, pady=5):
        self.bg, self.fg, self.hover = self.KINDS[kind]; self.cmd = command; self.enabled = True
        super().__init__(master, text=text, bg=self.bg, fg=self.fg, font=FONTS["ui"], padx=padx, pady=pady, cursor="hand2",
                         highlightthickness=1 if kind == "plain" else 0, highlightbackground=BORDER, highlightcolor=BORDER)
        self.bind("<Enter>", lambda e: self.enabled and self.config(bg=self.hover))
        self.bind("<Leave>", lambda e: self.config(bg=self.bg))
        self.bind("<ButtonRelease-1>", self.click)
    def click(self, e):
        if self.enabled and self.cmd and 0 <= e.x < self.winfo_width() and 0 <= e.y < self.winfo_height(): self.cmd()
    def set_enabled(self, on):
        self.enabled = on; self.config(fg=self.fg if on else "#A1A1AA", cursor="hand2" if on else "arrow")

def watch(widget, var, fn):  # call fn when var changes, and stop when the widget is destroyed
    tid = var.trace_add("write", lambda *a: fn())
    def gone(e):
        if e.widget is widget:
            try: var.trace_remove("write", tid)
            except Exception: pass
    widget.bind("<Destroy>", gone, add="+")

class Seg(tk.Frame):  # segmented control
    def __init__(self, master, options, var, command=None):
        super().__init__(master, bg=PANEL, padx=2, pady=2); self.var, self.cmd, self.items = var, command, {}
        for o in options:
            l = tk.Label(self, text=o, font=FONTS["ui"], padx=12, pady=4, cursor="hand2", highlightthickness=1)
            l.pack(side="left", expand=True, fill="x"); l.bind("<Button-1>", lambda e,o=o: self.pick(o)); self.items[o] = l
        watch(self, var, self.paint); self.paint()
    def pick(self, o):
        self.var.set(o)
        if self.cmd: self.cmd()
    def paint(self):
        for o,l in self.items.items():
            on = self.var.get() == o
            l.config(bg=BG if on else PANEL, fg=TEXT if on else MUTED, highlightbackground=BORDER if on else PANEL)

class Switch(tk.Canvas):
    def __init__(self, master, var, command=None, bg=BG):
        super().__init__(master, width=36, height=20, bg=bg, highlightthickness=0, cursor="hand2")
        self.var, self.cmd, self.enabled = var, command, True; self.bind("<Button-1>", self.toggle); watch(self, var, self.paint); self.paint()
    def toggle(self, e=None):
        if not self.enabled: return
        self.var.set(not self.var.get())
        if self.cmd: self.cmd()
    def paint(self):
        self.delete("all"); on = self.var.get(); c = ("#93C5FD" if on else "#E4E4E7") if not self.enabled else ACCENT if on else "#D4D4D8"
        self.create_oval(1,2,17,18,fill=c,outline=c); self.create_oval(19,2,35,18,fill=c,outline=c); self.create_rectangle(9,2,27,18,fill=c,outline=c)
        x = 20 if on else 4; self.create_oval(x,4,x+12,16,fill="#FFFFFF",outline="#FFFFFF")

class Eye(tk.Canvas):  # plate visibility toggle
    def __init__(self, master, var, command=None, bg=BG):
        super().__init__(master, width=22, height=16, bg=bg, highlightthickness=0, cursor="hand2")
        self.var, self.cmd = var, command; self.bind("<Button-1>", self.toggle); watch(self, var, self.paint); self.paint()
    def toggle(self, e=None):
        self.var.set(not self.var.get())
        if self.cmd: self.cmd()
    def paint(self):
        self.delete("all"); on = self.var.get(); c = TEXT if on else "#A1A1AA"
        self.create_oval(2,3,20,13,outline=c,width=1.5)
        if on: self.create_oval(8,5,14,11,fill=c,outline=c)
        else: self.create_line(4,14,18,2,fill=c,width=1.5)

EXPORTS = [("png", "PNG Composite", "Current view colors, flattened at the page DPI", ".png"),
           ("jpg", "JPEG Composite", "Current view colors as a smaller JPEG", ".jpg"),
           ("pdf", "Edited PDF", "The PDF including your text, box and line edits", ".pdf"),
           ("plates_png", "Separated Plates (PNG)", "One 8-bit grayscale PNG per visible plate", ".png"),
           ("plates_tif", "Separated Plates (TIFF)", "One LZW-compressed TIFF per visible plate", ".tif"),
           ("ps", "PostScript Separations (.ps)", "One screened page per visible plate", ".ps")]

class App:
    def __init__(s, root):
        root.report_callback_exception = lambda *e: messagebox.showerror("PlateCheck error", "".join(__import__("traceback").format_exception(*e))[-1200:])
        s.root = root; root.title("PlateCheck"); root.geometry("1200x760")
        try: s.cfg = json.load(open(CFG))
        except Exception: s.cfg = {}
        s.doc = None; s.plates = {}; s.files = []; s.undo = []; s.page = 0
        s.tac = tk.BooleanVar(); s.limit = tk.DoubleVar(value=300); s.guides = tk.BooleanVar(); s.mask = None
        s.job = None; s.all = []; s.root_dir = ""; s.search = tk.StringVar()
        s.z, s.x, s.y = 0.2, 0.0, 0.0; s.start = s.measure = None; s.meas = []; s.sel = None; s.space = False; s.tables = {}; s.tcache = {}; s.quick = False; s.hq = None; s.sepjob = None; s.keep = {}; s.gen = 0; s.tile = None; s.tilejob = None; s.tile_timer = None; s.tile_fail = -1
        s.tmp = tempfile.TemporaryDirectory()
        s.tool = tk.StringVar(value="Pan"); s.unit = tk.StringVar(value=s.cfg.get("unit","mm"))
        s.mode = tk.StringVar(value="CMYK + Spot"); s.shape = tk.StringVar(value=s.cfg.get("shape","Euclidean"))
        s.dpi = tk.IntVar(value=s.cfg.get("dpi",600)); s.odpi = tk.IntVar(value=s.cfg.get("odpi",MACHINE_DPI)); s.lpi = tk.DoubleVar(value=s.cfg.get("lpi",MACHINE_LPI))
        s.dots = tk.BooleanVar(); s.grey = tk.BooleanVar(); s.opacity = tk.IntVar(value=100)
        s.cur = ""; s.rows = {}; s.meta = {}; s.meta_todo = []; s.meta_job = None; s.exp = tk.StringVar(value="png")
        s.opx = set(); s.rot_pref = 0; s.pgb_dpi = 150; s.groups = {}; s.pgb = None; s.pool = None; s.pgbjob = None; s.busy = ""
        root.protocol("WM_DELETE_WINDOW", s.quit)
        s.build(); s.load_folder(s.cfg.get("folder"))

    def build(s):
        r = s.root; init_fonts(r); r.configure(bg=BG); r.geometry("1380x860"); r.minsize(1000, 760)
        st = ttk.Style(r)
        try: st.theme_use("clam")
        except Exception: pass
        st.configure("TCombobox", fieldbackground=BG, background=BG, foreground=TEXT, bordercolor=BORDER, lightcolor=BORDER,
                     darkcolor=BORDER, arrowcolor=TEXT, padding=4)
        st.map("TCombobox", fieldbackground=[("readonly", BG)], foreground=[("readonly", TEXT)],
               selectbackground=[("readonly", BG)], selectforeground=[("readonly", TEXT)])
        st.configure("TCheckbutton", background=BG, foreground=TEXT, font=FONTS["ui"]); st.map("TCheckbutton", background=[("active", BG)])
        st.configure("Horizontal.TScale", background=BG, troughcolor=BORDER)
        st.configure("Vertical.TScrollbar", background="#D4D4D8", troughcolor=BG, bordercolor=BG, arrowcolor=BG, lightcolor="#D4D4D8", darkcolor="#D4D4D8")
        r.option_add("*TCombobox*Listbox.font", FONTS["ui"])

        # ---- top bar ----
        top = tk.Frame(r, bg=BG); top.pack(fill="x"); top.columnconfigure(1, weight=1)
        L = tk.Frame(top, bg=BG); L.grid(row=0, column=0, sticky="w", padx=(10,0), pady=9)
        Btn(L, "☰", s.toggle_drawer, kind="ghost", padx=8).pack(side="left")
        tk.Label(L, text="PlateCheck", font=FONTS["h"], bg=BG, fg=TEXT).pack(side="left", padx=(8,6))
        tk.Label(L, text="/", font=FONTS["ui"], bg=BG, fg="#A1A1AA").pack(side="left")
        s.doc_lbl = tk.Label(L, text="No document", font=FONTS["small"], bg=BG, fg=MUTED, width=26, anchor="w"); s.doc_lbl.pack(side="left", padx=(6,6))
        Btn(L, "‹", lambda: s.turn(-1), kind="ghost", padx=7).pack(side="left")
        s.page_lbl = tk.Label(L, text="–", font=FONTS["mono"], bg=BG, fg=TEXT, width=5); s.page_lbl.pack(side="left")
        Btn(L, "›", lambda: s.turn(1), kind="ghost", padx=7).pack(side="left")
        C = tk.Frame(top, bg=BG); C.grid(row=0, column=1, pady=9)
        Seg(C, ["Pan", "Zoom", "Measure", "Profile", "Text", "Box", "Line"], s.tool).pack(side="left")
        tk.Frame(C, bg=BORDER, width=1, height=22).pack(side="left", padx=10)
        s.undo_btn = Btn(C, "Undo", s.do_undo, kind="ghost"); s.undo_btn.pack(side="left"); s.undo_btn.set_enabled(False)
        Btn(C, "Fit", s.fit, kind="ghost").pack(side="left"); Btn(C, "Rotate", s.rotate, kind="ghost").pack(side="left")
        R = tk.Frame(top, bg=BG); R.grid(row=0, column=2, sticky="e", padx=(0,12), pady=9)
        Btn(R, "⚙", s.settings, kind="ghost", padx=9).pack(side="left", padx=(0,6))
        Btn(R, "Preflight", s.check).pack(side="left", padx=(0,8))
        Btn(R, "Import file", s.import_pdf).pack(side="left", padx=(0,8))
        Btn(R, "Export", s.export, kind="primary").pack(side="left")
        tk.Frame(r, bg=BORDER, height=1).pack(fill="x")

        # ---- status bar ----
        bar = tk.Frame(r, bg="#18181B"); bar.pack(side="bottom", fill="x")
        s.status = tk.Label(bar, text="Set a folder, then click a PDF. Scroll to zoom.", font=FONTS["mono"], bg="#18181B", fg="#A1A1AA", anchor="w", padx=12, pady=4)
        s.status.pack(fill="x")
        body = tk.Frame(r, bg=BG); body.pack(fill="both", expand=True)

        # ---- file drawer (folder selection kept) ----
        d = s.drawer = tk.Frame(body, bg=BG, width=240, highlightthickness=1, highlightbackground=BORDER)
        d.pack(side="left", fill="y"); d.pack_propagate(False)
        inner = tk.Frame(d, bg=BG); inner.pack(fill="both", expand=True, padx=12, pady=12)
        hd = tk.Frame(inner, bg=BG); hd.pack(fill="x")
        tk.Label(hd, text="Documents", font=FONTS["uib"], bg=BG, fg=TEXT).pack(side="left")
        s.count_lbl = tk.Label(hd, text="0", font=FONTS["mono"], bg=BG, fg=MUTED); s.count_lbl.pack(side="right")
        Btn(inner, "📁  Set folder…", s.pick_folder).pack(fill="x", pady=(10,0))
        s.folder_lbl = tk.Label(inner, text="No folder selected", font=FONTS["small"], bg=BG, fg=MUTED, anchor="w", justify="left", wraplength=210)
        s.folder_lbl.pack(fill="x", pady=(4,0))
        sb_ = tk.Frame(inner, bg=BG, highlightthickness=1, highlightbackground=BORDER, highlightcolor=ACCENT); sb_.pack(fill="x", pady=(8,8))
        e = tk.Entry(sb_, textvariable=s.search, relief="flat", bd=0, bg=BG, fg=TEXT, font=FONTS["ui"], insertbackground=TEXT, highlightthickness=0)
        e.pack(fill="x", padx=8, pady=6)
        ph = tk.Label(sb_, text="⌕  Filter files…", bg=BG, fg=MUTED, font=FONTS["ui"]); ph.place(x=8, rely=0.5, anchor="w"); ph.bind("<Button-1>", lambda ev: e.focus_set())
        def ph_sync(*a):
            if s.search.get(): ph.place_forget()
            else: ph.place(x=8, rely=0.5, anchor="w")
        s.search.trace_add("write", lambda *a: (ph_sync(), s.show_files()))
        dz = tk.Canvas(inner, height=64, bg=BG, highlightthickness=0, cursor="hand2"); dz.pack(side="bottom", fill="x", pady=(10,0))
        def dzdraw(ev=None):
            dz.delete("all"); w = dz.winfo_width()
            dz.create_rectangle(1, 1, w-2, 62, outline="#D4D4D8", dash=(4,3))
            dz.create_text(w/2, 22, text="↑", fill=MUTED, font=FONTS["h"]); dz.create_text(w/2, 46, text="Import a file (click to browse)", fill=MUTED, font=FONTS["small"])
        dz.bind("<Configure>", dzdraw); dz.bind("<Button-1>", lambda ev: s.import_pdf())
        lf = tk.Frame(inner, bg=BG); lf.pack(fill="both", expand=True)
        s.lc = tk.Canvas(lf, bg=BG, highlightthickness=0, yscrollincrement=20)
        sb = ttk.Scrollbar(lf, orient="vertical", command=s.lc.yview); s.lc.configure(yscrollcommand=sb.set)
        sb.pack(side="right", fill="y"); s.lc.pack(side="left", fill="both", expand=True)
        s.li = tk.Frame(s.lc, bg=BG); s.lwin = s.lc.create_window((0,0), window=s.li, anchor="nw")
        s.li.bind("<Configure>", lambda ev: s.lc.configure(scrollregion=s.lc.bbox("all")))
        s.lc.bind("<Configure>", lambda ev: s.lc.itemconfigure(s.lwin, width=ev.width))
        s.bind_wheel(s.lc)

        # ---- inspector ----
        ins = s.inspector = tk.Frame(body, bg=BG, width=272, highlightthickness=1, highlightbackground=BORDER)
        ins.pack(side="right", fill="y"); ins.pack_propagate(False)
        def section(title):
            f = tk.Frame(ins, bg=BG); f.pack(fill="x", padx=16, pady=(14,12))
            head = tk.Frame(f, bg=BG); head.pack(fill="x")
            tk.Label(head, text=title, font=FONTS["uib"], bg=BG, fg=TEXT).pack(side="left")
            return f, head
        def rule(): tk.Frame(ins, bg=BORDER, height=1).pack(fill="x")
        def caption(parent, text): return tk.Label(parent, text=text, font=FONTS["small"], bg=BG, fg=MUTED, anchor="w")
        def combo(parent, var, values, cmd):
            c = ttk.Combobox(parent, textvariable=var, values=values, state="readonly", width=9)
            c.bind("<<ComboboxSelected>>", lambda ev: cmd()); return c
        f, _ = section("Color & Plates")
        Seg(f, ["CMYK + Spot", "RGB"], s.mode, command=s.plate_panel).pack(fill="x", pady=(10,6))
        s.panel = tk.Frame(f, bg=BG); s.panel.pack(fill="x")
        tk.Label(f, text="Click a plate name to set its transparency", font=FONTS["small"], bg=BG, fg=MUTED).pack(anchor="w", pady=(4,0))
        rule()
        f, head = section("Halftone & Proof")
        s.ht_dots = Switch(head, s.dots, s.draw); s.ht_dots.pack(side="right"); tk.Label(head, text="Dots", font=FONTS["small"], bg=BG, fg=MUTED).pack(side="right", padx=(0,8))
        g = tk.Frame(f, bg=BG); g.pack(fill="x", pady=(10,0)); g.columnconfigure(0, weight=1, uniform="c"); g.columnconfigure(1, weight=1, uniform="c")
        s.cap_shape = caption(g, "Dot shape"); s.cap_shape.grid(row=0, column=0, sticky="w"); s.cap_lpi = caption(g, "Ruling (LPI)"); s.cap_lpi.grid(row=0, column=1, sticky="w", padx=(8,0))
        s.ht_shape = combo(g, s.shape, list(SPOTS), s.draw); s.ht_shape.grid(row=1, column=0, sticky="ew", pady=(2,8))
        s.ht_lpi = s.num_entry(g, s.lpi, 6, s.draw); s.ht_lpi.grid(row=1, column=1, sticky="ew", padx=(8,0), pady=(2,8), ipady=3)
        s.cap_dpi = caption(g, "Page DPI"); s.cap_dpi.grid(row=2, column=0, sticky="w"); s.cap_odpi = caption(g, "Detail DPI"); s.cap_odpi.grid(row=2, column=1, sticky="w", padx=(8,0))
        s.ht_dpi = combo(g, s.dpi, [150,300,600,1200,2400], lambda: s.separate(fit=True)); s.ht_dpi.grid(row=3, column=0, sticky="ew", pady=(2,8))
        s.ht_odpi = combo(g, s.odpi, [0,1200,2400,4800], lambda: (setattr(s, "tile", None), s.draw())); s.ht_odpi.grid(row=3, column=1, sticky="ew", padx=(8,0), pady=(2,8))
        s.rip_lbl = tk.Label(f, text="", font=FONTS["small"], bg=BG, fg=MUTED, wraplength=232, justify="left")
        oh = s.op_row = tk.Frame(f, bg=BG); oh.pack(fill="x"); caption(oh, "Ink opacity").pack(side="left")
        s.op_lbl = tk.Label(oh, text="100%", font=FONTS["mono"], bg=BG, fg=MUTED); s.op_lbl.pack(side="right")
        ttk.Scale(f, from_=10, to=100, variable=s.opacity, command=lambda v: (s.op_lbl.config(text=f"{int(float(v))}%"), s.draw())).pack(fill="x", pady=(2,8))
        ttk.Checkbutton(f, text="Greyscale preview", variable=s.grey, command=s.draw).pack(anchor="w")
        rule()
        f, _ = section("Inspection")
        tr = tk.Frame(f, bg=BG); tr.pack(fill="x", pady=(10,0))
        ttk.Checkbutton(tr, text="Ink limit (TAC)", variable=s.tac, command=s.draw).pack(side="left")
        tk.Label(tr, text="%", font=FONTS["mono"], bg=BG, fg=MUTED).pack(side="right")
        s.num_entry(tr, s.limit, 5, lambda: (setattr(s, "mask", None), s.draw())).pack(side="right", padx=(0,4), ipady=2)
        gr = tk.Frame(f, bg=BG); gr.pack(fill="x", pady=(12,0))
        tk.Label(gr, text="Trim & bleed boxes", font=FONTS["ui"], bg=BG, fg=TEXT).pack(side="left")
        Switch(gr, s.guides, s.draw).pack(side="right")
        lg = tk.Frame(f, bg=BG); lg.pack(fill="x", pady=(6,0))
        for col, name in ((TRIM, "Trim"), (BLEED, "Bleed")):
            tk.Frame(lg, bg=col, width=14, height=2).pack(side="left", pady=8); tk.Label(lg, text=name, font=FONTS["small"], bg=BG, fg=MUTED).pack(side="left", padx=(4,14))

        # ---- canvas with rulers ----
        s.mid = mid = tk.Frame(body, bg=MAT); mid.pack(side="left", fill="both", expand=True)
        mid.rowconfigure(1, weight=1); mid.columnconfigure(1, weight=1)
        s.corner = tk.Label(mid, text=s.unit.get(), font=FONTS["monos"], bg=PANEL, fg=MUTED, cursor="hand2", width=4)
        s.corner.grid(row=0, column=0, sticky="nsew"); s.corner.bind("<Button-1>", s.unit_menu)
        s.rx = tk.Canvas(mid, height=24, bg="#FAFAFA", highlightthickness=0); s.rx.grid(row=0, column=1, sticky="ew")
        s.ry = tk.Canvas(mid, width=34, bg="#FAFAFA", highlightthickness=0); s.ry.grid(row=1, column=0, sticky="ns")
        s.cv = c = tk.Canvas(mid, bg=MAT, highlightthickness=0); c.grid(row=1, column=1, sticky="nsew")
        c.bind("<Configure>", lambda ev: s.draw()); c.bind("<ButtonPress-1>", s.press)
        c.bind("<B1-Motion>", s.drag); c.bind("<ButtonRelease-1>", s.release)
        c.bind("<Motion>", s.readout); c.bind("<MouseWheel>", lambda ev: s.zoom(ev, ev.delta>0))
        c.bind("<Button-4>", lambda ev: s.zoom(ev, True)); c.bind("<Button-5>", lambda ev: s.zoom(ev, False))
        c.bind("<Leave>", lambda ev: s.hud.config(text=s.HUD0)); c.bind("<Enter>", lambda ev: None if s.typing() else c.focus_set())
        r.bind("<KeyPress-space>", s.space_down); r.bind("<KeyRelease-space>", s.space_up)
        r.bind("<Delete>", s.del_measure); r.bind("<BackSpace>", s.del_measure)
        s.HUD0 = "Hover page for ink percentages"
        s.hud = tk.Label(c, text=s.HUD0, font=FONTS["mono"], bg="#18181B", fg="#E4E4E7", padx=10, pady=6)
        s.hud.place(x=16, rely=1.0, y=-16, anchor="sw")
        zc = tk.Frame(c, bg="#18181B"); zc.place(relx=1.0, rely=1.0, x=-16, y=-16, anchor="se")
        Btn(zc, "−", lambda: s.zoom_by(False), kind="dark", padx=10).pack(side="left")
        s.zoom_lbl = tk.Label(zc, text="—", font=FONTS["mono"], bg="#18181B", fg="#E4E4E7", width=6); s.zoom_lbl.pack(side="left")
        Btn(zc, "+", lambda: s.zoom_by(True), kind="dark", padx=10).pack(side="left")
        Btn(zc, "Fit", s.fit, kind="dark", padx=10).pack(side="left")

    # ---------- small UI helpers ----------
    def num_entry(s, parent, var, width, cb):
        en = tk.Entry(parent, textvariable=var, width=width, font=FONTS["mono"], relief="flat", bg=BG, fg=TEXT, justify="right",
                      insertbackground=TEXT, highlightthickness=1, highlightbackground=BORDER, highlightcolor=ACCENT)
        last = [var.get()]
        def commit(ev=None, force=False):
            try: v = var.get()
            except Exception: var.set(last[0]); v = last[0]
            if force or v != last[0]: last[0] = v; cb()
        en.bind("<Return>", lambda ev: commit(force=True)); en.bind("<FocusOut>", commit)
        return en
    def bind_wheel(s, w):
        def wheel(ev): s.lc.yview_scroll(-1 if (ev.delta > 0 or getattr(ev, "num", 0) == 4) else 1, "units")
        w.bind("<MouseWheel>", wheel); w.bind("<Button-4>", wheel); w.bind("<Button-5>", wheel)
    def toggle_drawer(s):
        if s.drawer.winfo_ismapped(): s.drawer.pack_forget()
        else: s.drawer.pack(side="left", fill="y", before=s.mid)
    def unit_menu(s, ev):
        m = tk.Menu(s.root, tearoff=0)
        for u in UNITS: m.add_radiobutton(label=u, variable=s.unit, value=u, command=lambda: (s.save_cfg(unit=s.unit.get()), s.draw()))
        m.tk_popup(ev.x_root, ev.y_root)
    def zoom_by(s, zin):
        s.zoom(types.SimpleNamespace(x=s.cv.winfo_width()/2, y=s.cv.winfo_height()/2), zin)
    def sync_ui(s):
        n = len(s.doc) if s.doc else 0
        s.doc_lbl.config(text=s.title(s.cur) if s.cur else ("Untitled" if s.doc else "No document"))
        s.page_lbl.config(text=f"{s.page+1}/{n}" if n else "–"); s.undo_btn.set_enabled(bool(s.undo))
    def modal(s, title):
        win = tk.Toplevel(s.root); win.title(title); win.configure(bg=BG); win.transient(s.root); win.resizable(False, False); return win
    def present(s, win):
        win.update_idletasks()
        x = s.root.winfo_rootx() + (s.root.winfo_width()-win.winfo_reqwidth())//2
        y = s.root.winfo_rooty() + max(20, (s.root.winfo_height()-win.winfo_reqheight())//3)
        win.geometry(f"+{x}+{y}")
        try: win.grab_set()
        except Exception: pass

    # ---------- files and separation ----------
    def save_cfg(s, **kw):
        s.cfg.update(kw); json.dump(s.cfg, open(CFG,"w"))
    def pick_folder(s):
        d = filedialog.askdirectory()
        if d: s.save_cfg(folder=d); s.load_folder(d)
    def exts(s):  # which files the folder scan lists (Settings > Scan for); PGB = Harlequin page buffer
        return {"PGB": (".pgb",), "PDF": (".pdf",), "PGB + PDF": (".pgb", ".pdf")}.get(s.cfg.get("filetype", "PGB"), (".pgb",))
    def load_folder(s, d):
        if not d or not os.path.isdir(d): return
        found = []
        for base, _, names in os.walk(d):
            found += [os.path.join(base,n) for n in names if n.lower().endswith(s.exts())]
            if not s.cfg.get("subfolders", True): break
        s.groups = pgb_group([f for f in found if f.lower().endswith(".pgb")])
        for k,v in s.groups.items(): s.meta[k] = ("grp", len(v), v[0]["nsep"], v[0]["H"]/v[0]["res"]*25.4, v[0]["W"]/v[0]["res"]*25.4)
        s.root_dir = d; s.all = sorted([f for f in found if not f.lower().endswith(".pgb")] + list(s.groups))
        s.folder_lbl.config(text=os.path.basename(d) or d); s.show_files()
        if s.groups: s.root.after(300, s.warm_pool)
    def show_files(s):
        q = s.search.get().lower()
        s.files = [f for f in s.all if q in os.path.relpath(f, s.root_dir).lower() or q in s.title(f).lower()]
        for w in s.li.winfo_children(): w.destroy()
        s.rows = {}; s.count_lbl.config(text=str(len(s.files)))
        for f in s.files: s.add_row(f)
        s.lc.yview_moveto(0); s.hl()
        if s.meta_job: s.root.after_cancel(s.meta_job); s.meta_job = None
        s.meta_todo = [f for f in s.files if f not in s.meta]; s.pump_meta()
    def title(s, f):
        return s.groups[f][0]["job"] if f in s.groups else os.path.basename(f)
    def meta_text(s, f):
        folder = os.path.dirname(os.path.relpath(f, s.root_dir)); m = s.meta.get(f, "…"); parts = [folder] if folder else []
        if m is None: parts.append("unreadable PDF")
        elif m == "…": parts.append("…")
        elif m[0] == "pgb": parts.append(f"PGB · {m[1]/1048576:.1f} MB")
        elif m[0] == "grp": parts += [f"{m[1]} plates" + (f" (of {m[2]})" if m[1] < m[2] else ""), f"{m[3]:.0f} × {m[4]:.0f} mm"]
        else: parts += [f"{m[0]} page" + ("s" if m[0] != 1 else ""), f"{m[1]} × {m[2]} mm"]
        return " · ".join(parts)
    def add_row(s, f):
        row = tk.Frame(s.li, bg=BG, cursor="hand2", padx=10, pady=8); row.pack(fill="x", pady=1)
        n = tk.Label(row, text=s.title(f), bg=BG, fg=TEXT, font=FONTS["ui"], anchor="w", justify="left", wraplength=180)
        m = tk.Label(row, text=s.meta_text(f), bg=BG, fg=MUTED, font=FONTS["small"], anchor="w", justify="left", wraplength=180)
        n.pack(fill="x"); m.pack(fill="x")
        for w in (row, n, m): w.bind("<Button-1>", lambda ev, f=f: s.open(f)); s.bind_wheel(w)
        s.rows[f] = (row, n, m)
    def hl(s):  # highlight the open document
        for f,(row,n,m) in s.rows.items():
            on = f == s.cur; bg = "#EFF6FF" if on else BG
            row.config(bg=bg); n.config(bg=bg, fg=ACCENT if on else TEXT); m.config(bg=bg)
    def pump_meta(s):  # page count and trim size for each file, a few at a time so the window never freezes
        s.meta_job = None
        for _ in range(4):
            if not s.meta_todo: return
            f = s.meta_todo.pop(0)
            try:
                if f.lower().endswith(".pgb"): s.meta[f] = ("pgb", os.path.getsize(f)); s.rows[f][2].config(text=s.meta_text(f)) if f in s.rows else None; continue
                d = fitz.open(f); pg = d[0]; tb = pg.trimbox; w, h = tb.width*25.4/72, tb.height*25.4/72
                if pg.rotation in (90, 270): w, h = h, w
                s.meta[f] = (len(d), round(w), round(h)); d.close()
            except Exception: s.meta[f] = None
            if f in s.rows: s.rows[f][2].config(text=s.meta_text(f))
        s.meta_job = s.root.after(10, s.pump_meta)
    def settings(s):
        win = tk.Toplevel(s.root); win.title("Settings"); win.transient(s.root)
        rows = [("Page DPI","dpi",tk.IntVar(value=s.dpi.get()),[150,300,600,1200,2400]),
                ("Detail DPI (0 = off)","odpi",tk.IntVar(value=s.odpi.get()),[0,1200,2400,4800]),
                ("Screen ruling (LPI)","lpi",tk.DoubleVar(value=s.lpi.get()),None),
                ("Unit","unit",tk.StringVar(value=s.unit.get()),list(UNITS)),
                ("Dot shape","shape",tk.StringVar(value=s.shape.get()),list(SPOTS)),
                ("Scan folders for","filetype",tk.StringVar(value=s.cfg.get("filetype","PGB")),["PGB","PDF","PGB + PDF"]),
                ("Ghostscript path (blank = auto)","gs",tk.StringVar(value=s.cfg.get("gs","")),None)]
        for i,(text,_,var,values) in enumerate(rows):
            ttk.Label(win, text=text).grid(row=i, column=0, sticky="w", padx=8, pady=4)
            w = ttk.Combobox(win, textvariable=var, values=values, state="readonly") if values else ttk.Entry(win, textvariable=var)
            w.grid(row=i, column=1, padx=8)
        sub = tk.BooleanVar(value=s.cfg.get("subfolders", True))
        ttk.Checkbutton(win, text="Scan subfolders", variable=sub).grid(row=7, column=0, padx=8, sticky="w")
        def save():
            old = s.dpi.get(); new = {k: var.get() for _,k,var,_ in rows}
            s.save_cfg(subfolders=sub.get(), **new)
            for k in ("dpi","odpi","lpi","unit","shape"): getattr(s,k).set(new[k])
            if s.pgb: s.dpi.set(150)
            s.tile = None
            win.destroy(); s.load_folder(s.cfg.get("folder"))
            if s.doc and old != new["dpi"]: s.separate(fit=True)
            else: s.draw()
        ttk.Button(win, text="Save", command=save).grid(row=7, column=1, pady=8)
    def import_pdf(s):
        f = filedialog.askopenfilename(filetypes=[("PageBuffer (PGB)","*.pgb"), ("PDF","*.pdf")])
        if f: s.open(f)
    def open(s, path):
        if path.lower().endswith(".pgb"):
            g = s.groups.get(path)
            if g is None:  # a single plate picked with Import: find the other plates of the same job beside it
                try: gg = pgb_group(glob.glob(os.path.join(os.path.dirname(path), "*.[pP][gG][bB]")))
                except Exception as ex: return messagebox.showerror("Cannot open", str(ex))
                key = next((k for k,v in gg.items() if any(i["path"] == path for i in v)), None)
                if key is None: return messagebox.showerror("Cannot open", "This PGB file is not supported (only /Compressed 7, 1-bit).")
                s.groups[key] = gg[key]; path, g = key, gg[key]
            return s.open_pgb_group(path, g)
        s.pgb = None; s.stop(s.pgbjob); s.pgbjob = None; s.busy = ""; s.lock_halftone(False, ""); s.meas = []; s.sel = None
        try:
            s.doc = fitz.open(path); s.page = 0; s.undo = []; s.cur = path; s.hl(); s.sync_ui(); s.separate(fit=True)
        except Exception as ex: messagebox.showerror("Cannot open", str(ex))
    # ---------- PGB jobs ----------
    def submit(s, fn, *a):  # heavy decoding runs in other processes so every plate decodes at once and the window stays free
        if s.pool is None:
            try: s.pool = cf.ProcessPoolExecutor(max_workers=s.pool_size())
            except Exception: s.pool = cf.ThreadPoolExecutor(4)
        try: return s.pool.submit(fn, *a)
        except Exception:
            s.pool = cf.ThreadPoolExecutor(4); return s.pool.submit(fn, *a)
    def quit(s):
        try:
            if s.pool: s.pool.shutdown(wait=False, cancel_futures=True)
        except Exception: pass
        s.root.destroy()
    def pool_size(s): return max(2, min(6, os.cpu_count() or 2))
    def warm_pool(s):  # start the worker processes in advance (on Windows this alone takes a few seconds)
        if s.pool is not None or not s.groups: return
        try:
            s.pool = cf.ProcessPoolExecutor(max_workers=s.pool_size())
            for _ in range(s.pool_size()): s.pool.submit(pgb_ping)
        except Exception: s.pool = None
    def reset_pool(s):  # stop workers that are still busy with something nobody wants any more
        p_, s.pool = s.pool, None
        if p_ is None: return
        try:
            procs = list(getattr(p_, "_processes", {}).values()); p_.shutdown(wait=False, cancel_futures=True)
            for pr in procs: pr.terminate()
        except Exception: pass
    def open_pgb_group(s, key, infos, dpi=None):
        if s.pgb and s.pgb["key"] == key and (s.pgbjob or s.plates): return   # already open or opening (e.g. a double-click)
        if s.pgbjob: s.reset_pool()   # an unfinished job of another design is still decoding
        s.stop(s.sepjob); s.stop(s.tilejob); s.stop(s.pgbjob); s.sepjob = s.tilejob = None; s.meas = []; s.sel = None
        s.gen += 1; s.tile = None; s.tile_fail = -1
        s.doc = None; s.page = 0; s.undo = []; s.cur = key; s.hl()
        if s.plates: s.keep = s.plates
        dpi = 150; sc = 16   # the overview is always 150 dpi; the real 2400 dpi bits are read on demand
        s.plates = {}; s.mask = None; s.dots.set(False); s.dpi.set(dpi)  # a PGB is already screened: no dot simulation
        s.pgb = dict(key=key, infos=infos, job=infos[0]["job"], sc=sc, levels=[16], rot=s.rot_pref, ov={}, org=(0, 0))
        pgb_prune_cache(); i0 = infos[0]; s.odpi.set(i0["res"]); s.lpi.set(MACHINE_LPI)   # the file stores the resolution; the ruling is the machine's
        s.rip_info = " · ".join(x for x in (i0["device"], ("plate " + i0["cassette"]) if i0["cassette"] else "") if x)
        s.lock_halftone(True, "As ripped by Harlequin, shown exactly as in the page buffer: nothing here can be edited.\n" + s.rip_info + "\nMeasuring the screen from the dots…")
        s.plate_panel(); s.sync_ui(); s.cv.delete("all"); s.root.config(cursor="watch")
        job = s.pgbjob = dict(f={i["color"]: s.submit(pgb_preview_job, i["path"], s.pgb["levels"]) for i in infos}, infos=infos, cancel=False, proc=None)
        s.busy = f"Decoding {len(infos)} plates…"; s.draw(); s.poll_pgb(job)
    def poll_pgb(s, job):
        if job is not s.pgbjob: return
        n = len(job["f"]); done = sum(f.done() for f in job["f"].values())
        if done < n:
            s.busy = f"Decoding plates… {done}/{n}   (first time only, then cached)"; s.status.config(text=s.busy); s.draw()
            return s.root.after(300, s.poll_pgb, job)
        s.pgbjob = None; s.root.config(cursor=""); s.busy = ""
        try: data = {name: f.result() for name,f in job["f"].items()}
        except Exception as ex:
            s.status.config(text="Decoding failed"); return messagebox.showerror("PGB", f"Could not decode the plates:\n{ex}")
        s.keep = {}; s.plates = {}; s.pgb["org"] = s.pgb_origin()
        for i in job["infos"]:
            name = i["color"]
            if name in PROCESS: color = PROCESS[name][0]
            elif i.get("cmyk"): color = tuple(int(round(float(v))) for v in neugebauer(*[np.full((1,1), c, np.float32) for c in i["cmyk"]])[0,0])  # spot colour as the RIP's CMYK equivalent
            else: color = i["rgb"] or (90,90,90)
            s.pgb["ov"][name] = data[name]; a = np.ascontiguousarray(np.rot90(np.load(data[name][16]), 1 + s.pgb["rot"]))   # in RAM, so drawing never touches the disk
            s.plates[name] = dict(color=color, angle=tk.DoubleVar(value=0), on=tk.BooleanVar(value=True), op=tk.IntVar(value=100), data=a, lv={16: a})
        s.mask = None; s.plate_panel(); s.fit(); s.sync_ui()
        s.scr = {i["color"]: s.submit(pgb_screen_job, i["path"]) for i in job["infos"] if i["color"] in PROCESS}; s.poll_screen(s.pgb["key"])
        s.status.config(text=f"{s.pgb['job']}  ·  {len(s.plates)} plates  ·  {job['infos'][0]['res']} dpi  ·  zoom in for full detail")
    def lock_halftone(s, on, text):  # a PGB is already screened by the RIP: the halftone settings are shown but cannot be changed
        for w in (s.ht_shape, s.ht_dpi, s.ht_odpi): w.configure(state="disabled" if on else "readonly")
        s.ht_lpi.config(state="disabled" if on else "normal"); s.ht_dots.enabled = not on; s.ht_dots.paint()
        if on:   # a PGB carries one fixed setting: this machine's dot shape, ruling and resolution; nothing to choose
            s.shape.set("Euclidean")
            for w in (s.cap_dpi, s.ht_dpi): w.grid_remove()
            s.cap_odpi.config(text="Resolution (dpi)"); s.cap_lpi.config(text="Ruling (lpi)"); s.cap_odpi.grid(row=2, column=0, sticky="w", padx=0); s.ht_odpi.grid(row=3, column=0, sticky="ew", padx=0, pady=(2,8))
        else:
            s.cap_odpi.config(text="Detail DPI"); s.cap_lpi.config(text="Ruling (LPI)")
            s.cap_shape.grid(row=0, column=0, sticky="w"); s.ht_shape.grid(row=1, column=0, sticky="ew", pady=(2,8)); s.cap_dpi.grid(row=2, column=0, sticky="w"); s.ht_dpi.grid(row=3, column=0, sticky="ew", pady=(2,8))
            s.cap_odpi.grid(row=2, column=1, sticky="w", padx=(8,0)); s.ht_odpi.grid(row=3, column=1, sticky="ew", padx=(8,0), pady=(2,8))
        s.rip_lbl.config(text=text)
        if on: s.rip_lbl.pack(anchor="w", pady=(0,8), before=s.op_row)
        else: s.rip_lbl.pack_forget()
    def poll_screen(s, key):  # screen ruling and angles measured from the real dots, shown under the locked settings
        if not s.pgb or s.pgb["key"] != key: return
        if not all(f.done() for f in s.scr.values()): return s.root.after(300, s.poll_screen, key)
        short = {"Cyan": "C", "Magenta": "M", "Yellow": "Y", "Black": "K"}; rows = []
        for n, fu in s.scr.items():
            try: r = fu.result()
            except Exception: r = None
            if r: rows.append(f"{short[n]} {r[1]:.0f}° · {r[0]:.0f} lpi")
        s.lock_halftone(True, "As ripped by Harlequin, shown exactly as in the page buffer: nothing here can be edited.\n" + s.rip_info + ("\nMeasured from the dots: " + ",  ".join(rows) if rows else ""))
    def reopen_pgb(s):  # the Page DPI box was changed while a PGB is open: rebuild the overview at that resolution
        want = s.dpi.get(); cur = s.pgb["sc"] and 2400 // s.pgb["sc"]
        if want not in (150, 300, 600): want = min((150, 300, 600), key=lambda v: abs(v - want))
        if want == 600 and not messagebox.askyesno("600 dpi overview", "A 600 dpi overview uses about 2.3 GB of disk space for this job and takes several minutes the first time (only once; it is cached).\n\nContinue?"):
            want = cur
        s.dpi.set(want)
        if want != cur: s.open_pgb_group(s.pgb["key"], s.pgb["infos"], want)
    def pgb_dims(s):  # rotated image size at full resolution
        i0 = s.pgb["infos"][0]; Wd0, Hd0 = i0["H"], i0["W"]
        return (Wd0, Hd0) if s.pgb["rot"] % 2 == 0 else (Hd0, Wd0)
    def pgb_origin(s):  # where pixel (0, 0) of the overview sits, in rotated full-resolution pixels
        P = s.pgb; i0 = P["infos"][0]; sc = P["sc"]; dy = i0["W"] - (i0["W"]//sc)*sc
        r = rot_rect(P["rot"], (0, dy, (i0["H"]//sc)*sc, i0["W"]), i0["H"], i0["W"]); return (r[0], r[1])
    def rotate(s, cw=True):  # turn the view by 90 degrees (a PDF gets its page rotation changed, a PGB is re-oriented)
        if s.pgb:
            if not s.plates: return
            P = s.pgb; P["rot"] = s.rot_pref = (P["rot"] + (3 if cw else 1)) % 4
            s.stop(s.tilejob); s.tilejob = None; s.tile = None; s.mask = None; s.gen += 1
            for n,p in s.plates.items(): a = np.ascontiguousarray(np.rot90(np.load(P["ov"][n][16]), 1 + P["rot"])); p["data"] = a; p["lv"] = {16: a}
            P["org"] = s.pgb_origin(); s.meas = []; s.sel = None; s.fit()
        elif s.doc:
            s.undo = s.undo[-9:] + [s.doc.tobytes()]; pg = s.doc[s.page]; pg.set_rotation((pg.rotation + (90 if cw else 270)) % 360)
            s.sync_ui(); s.separate(fit=True)
    def start_pgb_tile(s):  # decode only the part you are looking at, at the best resolution the zoom needs
        P = s.pgb; infos = P["infos"]; sc = P["sc"]; W, H = s.size(); i0 = infos[0]; r = P["rot"]; ox, oy = P["org"]
        cw, ch, z = s.cv.winfo_width(), s.cv.winfo_height(), s.z
        x0, y0, x1, y1 = s.x, s.y, min(W, s.x+cw/z), min(H, s.y+ch/z)
        Wd0, Hd0 = i0["H"], i0["W"]; Wr, Hr = s.pgb_dims()
        k = 1
        while k*2 <= sc/z and k < 8: k *= 2
        def base_rect(m, k):  # the wanted area (with a margin of m) as a rectangle of the unrotated image, aligned to k pixels
            mx, my = (x1-x0)*m, (y1-y0)*m
            Xa, Ya = max(0, ox + (x0-mx)*sc), max(0, oy + (y0-my)*sc); Xb, Yb = min(Wr, ox + (x1+mx)*sc), min(Hr, oy + (y1+my)*sc)
            pa, pb = unrot_pt(r, Xa, Ya, Wr, Hr)[:2], unrot_pt(r, Xb, Yb, Wr, Hr)[:2]
            bx0, bx1 = sorted((pa[0], pb[0])); by0, by1 = sorted((pa[1], pb[1]))
            X0, Y0 = int(max(0, bx0))//k*k, int(max(0, by0))//k*k; X1, Y1 = -(-int(min(Wd0, bx1))//k)*k, -(-int(min(Hd0, by1))//k)*k
            return X0, Y0, min(X1, Wd0//k*k), min(Y1, Hd0//k*k)
        while True:
            b = base_rect(.3, k)
            if (b[2]-b[0])*(b[3]-b[1])/(k*k) <= 30e6: break
            b = base_rect(0, k)
            if (b[2]-b[0])*(b[3]-b[1])/(k*k) <= 30e6: break
            k *= 2
        if b[2]-b[0] < k or b[3]-b[1] < k: return
        s.stop(s.tilejob); path = {i["color"]: i["path"] for i in infos}
        job = s.tilejob = dict(cancel=False, proc=None, f={n: s.submit(pgb_tile_job, path[n], k, *b) for n in s.plates}, gen=s.gen, b=b, k=k, rot=r, org=(ox, oy), dims=(Wd0, Hd0), res=i0["res"])
        s.draw(); s.poll_pgb_tile(job)
    def poll_pgb_tile(s, job):
        if job is not s.tilejob or job["cancel"]: return
        if not all(f.done() for f in job["f"].values()): return s.root.after(80, s.poll_pgb_tile, job)
        s.tilejob = None
        if job["gen"] != s.gen: return
        try: data = {n: f.result() for n,f in job["f"].items()}
        except Exception: s.tile_fail = s.gen; return s.draw()
        res = job["res"]; ra = rot_rect(job["rot"], job["b"], *job["dims"])   # the tile as it sits in the rotated image
        if job["rot"]: data = {n: np.ascontiguousarray(np.rot90(a, job["rot"])) for n,a in data.items()}
        s.tile = dict(gen=job["gen"], page=s.page, x0=(ra[0]-job["org"][0])*72/res, y0=(ra[1]-job["org"][1])*72/res, dpi=res/job["k"], k=job["k"], data=data); s.draw()
    def profile(s, a, b):  # dot % along a line you drew, from the real bits: shows steps, banding and jumps in gradients
        if not s.pgb or not s.plates: return messagebox.showinfo("Profile", "The Profile tool works on PGB jobs: drag a line across a gradient.")
        sc, i0 = s.pgb["sc"], s.pgb["infos"][0]; res = i0["res"]; Wd, Hd = i0["H"], i0["W"]; (ox, oy), Wr, Hr = s.pgb["org"], *s.pgb_dims()
        to_base = lambda q: unrot_pt(s.pgb["rot"], ox + q[0]*sc, oy + q[1]*sc, Wr, Hr)[:2]
        p0, p1 = to_base(a), to_base(b)
        if np.hypot(p1[0]-p0[0], p1[1]-p0[1]) < res/25.4: return messagebox.showinfo("Profile", "Draw a longer line (at least 1 mm).")
        r = int(res/25.4*0.5) + 2; lo = (min(p0[0],p1[0])-r, min(p0[1],p1[1])-r); hi = (max(p0[0],p1[0])+r, max(p0[1],p1[1])+r)
        def box(k): return (max(0,int(lo[0]))//k*k, max(0,int(lo[1]))//k*k, min(Wd//k*k, -(-int(hi[0])//k)*k), min(Hd//k*k, -(-int(hi[1])//k)*k))
        k = 1
        while (box(k)[2]-box(k)[0])*(box(k)[3]-box(k)[1])/(k*k) > 8e6: k *= 2
        bx = box(k); paths = {i["color"]: i["path"] for i in s.pgb["infos"]}
        futs = {n: s.submit(pgb_profile_job, paths[n], k, *bx, p0, p1, res) for n,p in s.plates.items() if p["on"].get()}
        s.status.config(text="Measuring the profile from the 2400 dpi bits…"); s.root.config(cursor="watch"); s.poll_profile(futs)
    def poll_profile(s, futs):
        if not all(f.done() for f in futs.values()): return s.root.after(100, s.poll_profile, futs)
        s.root.config(cursor="")
        try: res = {n: f.result() for n,f in futs.items()}
        except Exception as ex: return messagebox.showerror("Profile", str(ex))
        s.status.config(text="Profile ready"); s.show_profile(res)
    def show_profile(s, res):
        win = s.modal("Dot % profile"); body = tk.Frame(win, bg=BG, padx=22, pady=16); body.pack()
        tk.Label(body, text="Dot % along the line", font=FONTS["h"], bg=BG, fg=TEXT).pack(anchor="w")
        tk.Label(body, text="Each point is the average dot area of a 0.5 mm square, counted from the real RIP bits.", font=FONTS["small"], bg=BG, fg=MUTED).pack(anchor="w", pady=(0,8))
        Wc, Hc, ml, mb = 640, 270, 44, 26; cv = tk.Canvas(body, width=Wc, height=Hc, bg=BG, highlightthickness=1, highlightbackground=BORDER); cv.pack()
        L = max(float(d[-1]) for d,v in res.values()); ymax = max(20, int(np.ceil(max(float(v.max()) for d,v in res.values())/10)*10))
        X = lambda mm: ml + (Wc-ml-12)*mm/L; Y = lambda pc: 12 + (Hc-mb-12)*(1-pc/ymax)
        for g in range(0, ymax+1, 10 if ymax <= 60 else 20):
            cv.create_line(ml, Y(g), Wc-12, Y(g), fill=BORDER); cv.create_text(ml-6, Y(g), text=f"{g}%", anchor="e", font=FONTS["monos"], fill=MUTED)
        for g in np.linspace(0, L, 6): cv.create_text(X(g), Hc-mb+12, text=f"{g:.1f} mm", font=FONTS["monos"], fill=MUTED)
        short = {"Cyan":"C", "Magenta":"M", "Yellow":"Y", "Black":"K"}; notes = []
        for n,(d,v) in res.items():
            col = "#%02x%02x%02x" % s.plates[n]["color"]; cv.create_line(*[c for xy in zip((X(m) for m in d), (Y(q) for q in v)) for c in xy], fill=col, width=2)
            dv = np.abs(np.diff(v)); lim = max(5.0, 4*float(np.median(dv)) + 2)
            for i in np.where(dv > lim)[0][:3]: notes.append(f"{short.get(n,n)}: jump of {dv[i]:.1f}% at {d[i]:.1f} mm")
            notes_range = f"{short.get(n,n)} {v[0]:.1f}% → {v[-1]:.1f}%"; tk.Label(body, text=notes_range, font=FONTS["mono"], bg=BG, fg=col if sum(s.plates[n]["color"]) < 640 else TEXT).pack(anchor="w")
        tk.Label(body, text="\n".join(notes) if notes else "No sudden jumps found along this line.", font=FONTS["ui"], bg=BG, fg=WARN if notes else OK, justify="left").pack(anchor="w", pady=(10,0))
        tk.Label(body, text="A smooth gradient rises or falls steadily. Jumps can be real hard edges in the artwork, or banding/steps from the RIP: compare with the PDF.",
                 font=FONTS["small"], bg=BG, fg=MUTED, wraplength=620, justify="left").pack(anchor="w", pady=(6,0))
        Btn(body, "Done", win.destroy, kind="dark").pack(anchor="e", pady=(12,0)); s.present(win)
    def pgb_report(s):
        i0 = s.pgb["infos"][0]; peak, over, cov = ink_stats(s.plates, s.limit.get())
        return dict(trim=(i0["H"]/i0["res"]*25.4, i0["W"]/i0["res"]*25.4), gap=None, peak=peak, over=over, cov=cov, res=i0["res"],
                    plates=len(s.plates), nsep=i0["nsep"], job=s.pgb["job"])
    def turn(s, step):
        if s.doc and 0 <= s.page+step < len(s.doc):
            s.page += step; s.sync_ui(); s.separate(fit=True)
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
            try: job.get("proc") and job["proc"].kill()
            except Exception: pass
            for f in (job.get("f") or {}).values(): f.cancel()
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
            p["data"] = job["data"][n]; p.setdefault("op", tk.IntVar(value=100)); s.plates[n] = p
        s.keep = {}; s.mask = None; s.plate_panel()
        if fit: s.fit()
        s.status.config(text=f"Page {s.page+1}/{len(s.doc)} · {len(s.plates)} plates · {s.dpi.get()} dpi")
    # ---------- plate-machine detail: re-render only the visible area at the plate machine's dpi ----------
    def sample(s, a, box, size, mode):
        """Resize the part of array a under box. Only that part is copied, so huge memory-mapped plates stay cheap."""
        Hh, Ww = a.shape; x0, y0, x1, y1 = box
        ix0, iy0 = max(0, int(np.floor(x0)) - 2), max(0, int(np.floor(y0)) - 2); ix1, iy1 = min(Ww, int(np.ceil(x1)) + 2), min(Hh, int(np.ceil(y1)) + 2)
        sub = np.ascontiguousarray(a[iy0:iy1, ix0:ix1])
        return Image.fromarray(sub).resize(size, mode, box=(x0-ix0, y0-iy0, x1-ix0, y1-iy0))
    def source(s, x0, y0, w, h, z):  # plate arrays + sampling box (+ whether the detail tile is used)
        W,H = s.size(); dpi = s.dpi.get()
        x1, y1 = min(W, x0+w/z), min(H, y0+h/z)
        T = s.tile
        if T and T["gen"] == s.gen and T["page"] == s.page and all(n in T["data"] for n in s.plates):
            k, f = T["dpi"]/72, 72/dpi
            th, tw = next(iter(T["data"].values())).shape
            b = ((x0*f-T["x0"])*k, (y0*f-T["y0"])*k, (x1*f-T["x0"])*k, (y1*f-T["y0"])*k)
            if b[0] >= -2 and b[1] >= -2 and b[2] <= tw+2 and b[3] <= th+2 and not (T.get("k", 1) > 1 and w/max(1e-9, b[2]-b[0]) > 1.5):
                return T["data"], (max(0,b[0]), max(0,b[1]), min(tw,b[2]), min(th,b[3])), True
        if s.pgb and len(s.pgb["levels"]) > 1:  # use the coarsest overview that is still sharp enough at this zoom
            sb = s.pgb["sc"]; lv = max((l for l in s.pgb["levels"] if z*l/sb <= 1), default=min(s.pgb["levels"]))
            if lv != sb:
                i0 = s.pgb["infos"][0]; dyb, dyl = i0["W"] - (i0["W"]//sb)*sb, i0["W"] - (i0["W"]//lv)*lv; f = sb/lv
                ya, yb_ = (y0*sb + dyb - dyl)/lv, (y1*sb + dyb - dyl)/lv
                return {n: p["lv"][lv] for n,p in s.plates.items()}, (x0*f, ya, x1*f, yb_), False
        return {n: p["data"] for n,p in s.plates.items()}, (x0, y0, x1, y1), False
    def detail_label(s):
        if s.pgb:
            if s.mode.get() == "RGB" or not s.plates or s.z <= 1: return ""
            if s.tile_fail == s.gen: return "Detail unavailable"
            if s.source(s.x, s.y, s.cv.winfo_width(), s.cv.winfo_height(), s.z)[2]: return f"Detail {round(s.tile['dpi'])} dpi"
            return "Loading detail…" if (s.tilejob or s.tile_timer) else ""
        o = s.odpi.get()
        if s.mode.get() == "RGB" or not s.plates or o <= s.dpi.get() or s.z <= 1: return ""
        if s.tile_fail == s.gen: return "Detail unavailable"
        if s.source(s.x, s.y, s.cv.winfo_width(), s.cv.winfo_height(), s.z)[2]: return f"Detail {o} dpi"
        return f"Loading {o} dpi detail…" if (s.tilejob or s.tile_timer) else ""
    def want_tile(s):  # called after every repaint: once the view settles, fetch the detail
        if s.tile_timer: s.root.after_cancel(s.tile_timer); s.tile_timer = None
        if s.tilejob: return   # a detail job is already running: wait for it (restarting it on every repaint meant it never finished)
        base = s.plates and s.mode.get() != "RGB" and s.z > 1 and s.tile_fail != s.gen
        if not (base and not s.pgbjob if s.pgb else base and s.doc and not s.sepjob and s.odpi.get() > s.dpi.get()): return
        if s.source(s.x, s.y, s.cv.winfo_width(), s.cv.winfo_height(), s.z)[2]: return
        s.tile_timer = s.root.after(120 if s.pgb else 350, s.start_tile)
    def start_tile(s):
        s.tile_timer = None
        if s.pgb: return s.start_pgb_tile()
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
        def row(name, swatch, var, angle=None, recolor=None, p=None):
            r = tk.Frame(s.panel, bg=BG); r.pack(fill="x", pady=3)
            sw = tk.Canvas(r, width=16, height=16, bg=BG, highlightthickness=0, cursor="hand2" if recolor else "")
            sw.create_oval(1, 1, 15, 15, fill=swatch, outline=swatch); sw.pack(side="left")
            if recolor: sw.bind("<Button-1>", lambda ev: recolor())
            nl = tk.Label(r, text=name + (f"  {p['op'].get()}%" if p is not None and p["op"].get() != 100 else ""), font=FONTS["ui"], bg=BG, fg=TEXT)
            nl.pack(side="left", padx=(8,0))
            if p is not None: nl.config(cursor="hand2"); nl.bind("<Button-1>", lambda ev, n=name: (s.opx.symmetric_difference_update({n}), s.plate_panel()))
            Eye(r, var, s.draw).pack(side="right")
            if angle is not None:
                tk.Label(r, text="°", font=FONTS["mono"], bg=BG, fg=MUTED).pack(side="right", padx=(0,8))
                s.num_entry(r, angle, 4, s.draw).pack(side="right", ipady=2)
            if p is not None and name in s.opx:  # transparency slider for this plate
                q = tk.Frame(s.panel, bg=BG); q.pack(fill="x", pady=(0,4))
                val = tk.Label(q, text=f"{p['op'].get()}%", font=FONTS["mono"], bg=BG, fg=MUTED, width=5, anchor="e"); val.pack(side="right")
                ttk.Scale(q, from_=0, to=100, variable=p["op"], command=lambda v, val=val: (val.config(text=f"{int(float(v))}%"), s.draw())).pack(side="left", fill="x", expand=True, padx=(24,6))
        if s.mode.get() == "RGB":
            s.rgb = [tk.BooleanVar(value=True) for _ in range(3)]
            for (n, col), v in zip((("Red","#EF4444"), ("Green","#22C55E"), ("Blue","#3B82F6")), s.rgb): row(n, col, v)
        else:
            for n,p in s.plates.items(): row(n, "#%02x%02x%02x" % p["color"], p["on"], None if s.pgb else p["angle"], lambda p=p: s.recolor(p), p)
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
            dots = s.dots.get() and cell >= 6 and not s.pgb
            ss = 1 if quick else (3 if cell < 12 else 2 if cell < 40 else 1)  # anti-aliasing sub-samples
            proc = {}; src, box, used = s.source(x0, y0, w, h, z)
            zz = w/max(1e-9, box[2]-box[0])  # screen pixels per source pixel
            for n,p in s.plates.items():
                if not p["on"].get(): continue
                if dots:
                    im = s.sample(src[n], box, (w*ss,h*ss), Image.BILINEAR if zz>1 else Image.BOX)
                    ink16 = (255-np.asarray(im)).astype(np.uint16)*257
                    hit = ink16 > s.thr_map(x0, y0, w, h, z, ss, p["angle"].get())
                    ink = hit.reshape(h,ss,w,ss).sum((1,3), dtype=np.float32)/(ss*ss) if ss>1 else hit.astype(np.float32)
                else:
                    im = s.sample(src[n], box, (w,h), Image.NEAREST if (s.pgb and used and zz>1) else Image.BICUBIC if zz>1 else Image.BOX)
                    ink = 1-np.asarray(im, np.float32)/255
                if "op" in p and p["op"].get() != 100: ink = ink * (p["op"].get()/100)   # per-plate transparency
                if n in PROCESS and tuple(p["color"]) == tuple(PROCESS[n][0]): proc[n] = ink   # standard process ink: combined below
                else: rgb *= 1-ink[...,None]*(1-np.array(p["color"], np.float32)/255)         # spot / recoloured plate: sits on top
            if proc:
                z0 = np.zeros((h, w), np.float32); g = lambda n: proc.get(n, z0)
                rgb = neugebauer(g("Cyan"), g("Magenta"), g("Yellow"), g("Black")) * (rgb / 255)
        if s.grey.get(): rgb[:] = (rgb @ np.array([.299,.587,.114], np.float32))[...,None]
        rgb = 255-(255-rgb)*(s.opacity.get()/100)
        rgb = rgb.astype(np.uint8)
        if overlay and s.tac.get():  # measured on all plates at full resolution
            if s.mask is None:
                total = sum(255-(p["lv"][max(p["lv"])] if "lv" in p else p["data"]).astype(np.uint16) for p in s.plates.values())
                s.mask = Image.fromarray((total > s.limit.get()*2.55+.5).astype(np.uint8)*255)
            vh,vw = rgb.shape[:2]; fm = s.mask.size[0]/W   # the mask may be coarser than the plates (PGB overview)
            m = s.mask.resize((vw,vh), Image.NEAREST if z*fm>=1 else Image.BOX,
                              box=(x0*fm, y0*fm, min(W, x0+w/z)*fm, min(H, y0+h/z)*fm))
            rgb[np.asarray(m) > 0] = (0,255,0)
        return Image.fromarray(rgb)
    def draw(s):  # merge bursts of events into one repaint
        if s.job is None: s.job = s.root.after(15, s.paint)
    def pill(s, x, y, text, anchor="ne", fg="#E4E4E7"):
        t = s.cv.create_text(x, y, text=text, anchor=anchor, fill=fg, font=FONTS["mono"])
        x0, y0, x1, y1 = s.cv.bbox(t); r = s.cv.create_rectangle(x0-8, y0-5, x1+8, y1+5, fill="#18181B", outline="#3F3F46"); s.cv.tag_lower(r, t)
    def paint(s):
        s.job = None; s.corner.config(text=s.unit.get())
        if not s.plates:
            if s.busy:
                s.cv.delete("all"); w, h = s.cv.winfo_width(), s.cv.winfo_height()
                s.cv.create_text(w/2, h/2-12, text=s.pgb["job"] if s.pgb else "", fill="#E4E4E7", font=FONTS["h"])
                s.cv.create_text(w/2, h/2+16, text=s.busy, fill="#A1A1AA", font=FONTS["ui"])
            elif not s.doc and not s.cur:
                s.cv.delete("all"); w, h = s.cv.winfo_width(), s.cv.winfo_height()
                s.cv.create_text(w/2, h/2-12, text="No document open", fill="#A1A1AA", font=FONTS["h"])
                s.cv.create_text(w/2, h/2+14, text="Set a folder on the left, or import a file", fill="#71717A", font=FONTS["ui"])
            return
        s.cv.delete("all")
        quick, s.quick = s.quick, False
        if s.hq: s.root.after_cancel(s.hq); s.hq = None
        cw_, ch_ = s.cv.winfo_width(), s.cv.winfo_height()
        if quick and cw_*ch_ > 250000:   # while zooming draw at half size and stretch: 4x faster, sharp again 0.25 s after you stop
            sm = s.render(s.x, s.y, cw_//2, ch_//2, s.z/2, quick=True); im_ = sm.resize((sm.width*2, sm.height*2), Image.BILINEAR)
        else: im_ = s.render(s.x, s.y, cw_, ch_, s.z, quick=quick)
        s.img = ImageTk.PhotoImage(im_)
        if quick: s.hq = s.root.after(250, s.draw)  # full-quality dots once zooming stops
        s.cv.create_image(0,0,image=s.img,anchor="nw")
        s.rulers(); s.draw_measure()
        msg = s.detail_label()
        if msg: s.pill(s.cv.winfo_width()-24, 22, msg, fg="#93C5FD")
        s.want_tile()
        if s.guides.get() and s.doc:
            page = s.doc[s.page]; o = page.cropbox
            for box,color in ((page.trimbox,TRIM), (page.bleedbox,BLEED)):
                q = fitz.Rect(box.x0-o.x0, box.y0-o.y0, box.x1-o.x0, box.y1-o.y0)*page.rotation_matrix
                v = [(q.x0, s.x), (q.y0, s.y), (q.x1, s.x), (q.y1, s.y)]
                s.cv.create_rectangle(*[(a*s.dpi.get()/72-off)*s.z for a,off in v], outline=color, dash=(5,3))
        if s.dots.get() and not s.pgb and s.dpi.get()/s.lpi.get()*s.z < 6: s.pill(24, 22, "Zoom in to see dots", "nw", "#FCA5A5")
        s.zoom_lbl.config(text=f"{round(s.z*s.dpi.get()/72*100)}%")
    def rulers(s):
        per_px = UNITS[s.unit.get()]/s.dpi.get()
        raw = 60/s.z*per_px; mag = 10**np.floor(np.log10(raw))
        step = next(m*mag for m in (1,2,5,10) if m*mag >= raw)
        for cv, off, length, horiz in ((s.rx,s.x,s.cv.winfo_width(),True), (s.ry,s.y,s.cv.winfo_height(),False)):
            cv.delete("all"); n = int(off*per_px/step)
            while (pos := (n*step/per_px-off)*s.z) < length:
                if horiz:
                    cv.create_line(pos,12,pos,24,fill="#A1A1AA"); cv.create_text(pos+3,9,text=f"{n*step:g}",anchor="w",font=FONTS["monos"],fill=MUTED)
                else:
                    cv.create_line(22,pos,34,pos,fill="#A1A1AA"); cv.create_text(3,pos+8,text=f"{n*step:g}",anchor="w",font=FONTS["monos"],fill=MUTED)
                n += 1
    def fit(s):
        if not s.plates: return
        s.root.update_idletasks(); W,H = s.size()
        s.z = min(s.cv.winfo_width()/W, s.cv.winfo_height()/H); s.x = s.y = 0; s.draw()
    def zoom_rect(s, a, b):  # drag a box to zoom into it; a plain click zooms in 2x around the point
        cw, ch = s.cv.winfo_width(), s.cv.winfo_height(); x0, x1 = sorted((a[0], b[0])); y0, y1 = sorted((a[1], b[1])); top = 160 if s.pgb else 32
        if (x1-x0)*s.z < 6 or (y1-y0)*s.z < 6: z, cx, cy = min(top, s.z*2), a[0], a[1]
        else: z, cx, cy = min(top, cw/(x1-x0), ch/(y1-y0)), (x0+x1)/2, (y0+y1)/2
        s.z = z; s.x, s.y = max(0, cx - cw/(2*z)), max(0, cy - ch/(2*z)); s.quick = True; s.draw()
    def zoom(s, e, zin):
        if not s.plates: return
        px,py = s.x+e.x/s.z, s.y+e.y/s.z
        s.z = min(160 if s.pgb else 32, max(.02, s.z*(1.25 if zin else .8)))  # a PGB can be zoomed until single 2400 dpi pixels are large
        s.x, s.y = max(0, px-e.x/s.z), max(0, py-e.y/s.z); s.quick = True; s.draw()

    # ---------- tools ----------
    def pos(s, e): return (s.x+e.x/s.z, s.y+e.y/s.z)
    def cur_tool(s): return "Pan" if s.space else s.tool.get()   # holding Space turns any tool into the hand
    def typing(s):
        w = s.root.focus_get(); return isinstance(w, (tk.Entry, tk.Text, ttk.Entry, ttk.Combobox))
    def space_down(s, e=None):
        if s.typing(): return
        if not s.space: s.space = True; s.cv.config(cursor="fleur")
    def space_up(s, e=None):
        s.space = False; s.cv.config(cursor="")
    def del_measure(s, e=None):  # Delete / Backspace: remove the selected measurement, else the last one
        if s.typing(): return
        if s.sel is not None and s.sel < len(s.meas): s.meas.pop(s.sel)
        elif s.meas: s.meas.pop()
        elif s.measure: s.measure = None
        s.sel = None; s.draw_measure()
    def hit_measure(s, x, y):  # which stored measurement (if any) is under the mouse (screen pixels)?
        for i in range(len(s.meas) - 1, -1, -1):
            (ax, ay), (bx, by) = s.meas[i]; x0, y0, x1, y1 = (ax-s.x)*s.z, (ay-s.y)*s.z, (bx-s.x)*s.z, (by-s.y)*s.z
            dx, dy = x1-x0, y1-y0; L2 = dx*dx + dy*dy; u = 0 if L2 == 0 else max(0, min(1, ((x-x0)*dx + (y-y0)*dy)/L2))
            if np.hypot(x - (x0 + u*dx), y - (y0 + u*dy)) <= 7: return i
        return None
    def press(s, e):
        if not s.plates: return
        s.cv.focus_set(); s.start = s.pos(e); s.last = (e.x, e.y)
        if s.cur_tool() == "Measure":   # clicking an existing measurement selects it (then Delete removes it)
            hit = s.hit_measure(e.x, e.y); s.sel = hit
            if hit is not None: s.start = None
            s.draw_measure()
    def drag(s, e):
        if not s.start: return
        if s.cur_tool()=="Pan":
            W,H = s.size()
            ox, oy = s.x, s.y
            s.x = min(W-1, max(0, s.x-(e.x-s.last[0])/s.z))
            s.y = min(H-1, max(0, s.y-(e.y-s.last[1])/s.z)); s.last=(e.x,e.y)
            s.cv.move("all", (ox-s.x)*s.z, (oy-s.y)*s.z); s.rulers()  # no re-render while dragging
        elif s.cur_tool() in ("Zoom","Measure","Profile","Box","Line"):
            s.measure = (s.start, s.pos(e)); s.draw_measure()
    def draw_seg(s, a, b, sel=False):
        (ax, ay), (bx, by) = a, b; pts = [(ax-s.x)*s.z, (ay-s.y)*s.z, (bx-s.x)*s.z, (by-s.y)*s.z]
        col, txt = ("#FBBF24", "#FDE68A") if sel else ("#60A5FA", "#93C5FD")
        s.cv.create_line(*pts, fill=col, width=3 if sel else 2, tags="m")
        for q in (0, 2): s.cv.create_oval(pts[q]-3, pts[q+1]-3, pts[q]+3, pts[q+1]+3, fill=col, outline=col, tags="m")
        k = UNITS[s.unit.get()]/s.dpi.get(); u = s.unit.get()
        s.cv.create_text(pts[2]+8, pts[3]+8, anchor="nw", fill=txt, font=FONTS["mono"], tags="m",
            text=f"{np.hypot(bx-ax,by-ay)*k:.3f} {u}\nW {abs(bx-ax)*k:.3f}  H {abs(by-ay)*k:.3f}")
    def draw_measure(s):
        s.cv.delete("m")
        for i, (a, b) in enumerate(s.meas): s.draw_seg(a, b, i == s.sel)
        if not s.measure: return
        (ax,ay),(bx,by) = s.measure
        if s.tool.get() == "Zoom": return s.cv.create_rectangle((ax-s.x)*s.z, (ay-s.y)*s.z, (bx-s.x)*s.z, (by-s.y)*s.z, outline="#60A5FA", dash=(5,3), width=2, tags="m")
        s.draw_seg((ax, ay), (bx, by))
    def popover(s, title, text=None, size=12, color=(0,0,0,100)):  # small dialog: text, size and CMYK % ink with presets
        win = s.modal(title); out = []
        body = tk.Frame(win, bg=BG, padx=18, pady=16); body.pack()
        cap = lambda parent, tx: tk.Label(parent, text=tx, font=FONTS["small"], bg=BG, fg=MUTED)
        ent = lambda parent, var, w: tk.Entry(parent, textvariable=var, width=w, font=FONTS["mono"], relief="flat", bg=BG, fg=TEXT,
                                              highlightthickness=1, highlightbackground=BORDER, highlightcolor=ACCENT, insertbackground=TEXT)
        tk.Label(body, text=title, font=FONTS["uib"], bg=BG, fg=TEXT).grid(row=0, column=0, columnspan=4, sticky="w", pady=(0,10))
        tv, sv = tk.StringVar(value=text or ""), tk.StringVar(value=str(size)); cm = [tk.StringVar(value=str(v)) for v in color]; first = None
        if text is not None:
            cap(body, "Text").grid(row=1, column=0, columnspan=3, sticky="w"); cap(body, "Size (pt)").grid(row=1, column=3, sticky="w", padx=(10,0))
            first = ent(body, tv, 30); first.grid(row=2, column=0, columnspan=3, sticky="ew", ipady=4, pady=(2,10))
            ent(body, sv, 6).grid(row=2, column=3, sticky="ew", padx=(10,0), ipady=4, pady=(2,10))
        cap(body, "Ink (CMYK %)").grid(row=3, column=0, columnspan=4, sticky="w")
        inks = tk.Frame(body, bg=BG); inks.grid(row=4, column=0, columnspan=4, sticky="w", pady=(2,8))
        for n, v in zip("CMYK", cm):
            tk.Label(inks, text=n, font=FONTS["mono"], bg=BG, fg=MUTED).pack(side="left", padx=(0,3)); ent(inks, v, 4).pack(side="left", padx=(0,10), ipady=3)
        ch = tk.Frame(body, bg=BG); ch.grid(row=5, column=0, columnspan=4, sticky="w", pady=(0,12))
        for name, vals in (("100% K",(0,0,0,100)), ("Cyan",(100,0,0,0)), ("Magenta",(0,100,0,0)), ("Rich Blk",(60,40,40,100))):
            Btn(ch, name, lambda vals=vals: [v.set(str(x)) for v,x in zip(cm, vals)], padx=8, pady=3).pack(side="left", padx=(0,6))
        def apply():
            try:
                c = [min(100, max(0, float(v.get())))/100 for v in cm]; sz = float(sv.get()); assert sz > 0
                if text is not None and not tv.get().strip(): raise ValueError
            except Exception: return messagebox.showerror(title, "Check the text, the size and the four ink values.", parent=win)
            out.append((tv.get(), sz, c)); win.destroy()
        bt = tk.Frame(body, bg=BG); bt.grid(row=6, column=0, columnspan=4, sticky="e")
        Btn(bt, "Cancel", win.destroy).pack(side="left", padx=(0,8)); Btn(bt, "Apply", apply, kind="primary").pack(side="left")
        win.bind("<Return>", lambda ev: apply()); win.bind("<Escape>", lambda ev: win.destroy()); s.present(win)
        if first: first.focus_set(); first.select_range(0, "end")
        s.root.wait_window(win)
        return out[0] if out else None
    def release(s, e):
        if not s.start: return
        tool, a, b = s.cur_tool(), s.start, s.pos(e); s.start = None
        if tool=="Pan": return s.draw()
        if tool=="Zoom": s.measure = None; s.cv.delete("m"); return s.zoom_rect(a, b)
        if tool=="Profile": return s.profile(a, b)
        if tool=="Measure":   # keep the measurement on screen until you delete it
            s.measure = None
            if np.hypot(b[0]-a[0], b[1]-a[1])*s.z >= 4: s.meas.append((a, b)); s.sel = len(s.meas) - 1
            return s.draw_measure()
        if not s.doc: return
        page = s.doc[s.page]
        def pt(p): return fitz.Point(p[0]*72/s.dpi.get(), p[1]*72/s.dpi.get())*page.derotation_matrix
        span = None
        if tool=="Text":  # clicking existing text edits it, clicking empty space adds new text
            for bl in page.get_text("dict")["blocks"]:
                for ln in bl.get("lines",[]):
                    for sp in ln["spans"]:
                        if pt(b) in fitz.Rect(sp["bbox"]): span = sp
        res = s.popover(tool, text=((span["text"] if span else "") if tool=="Text" else None), size=round(span["size"],2) if span else 12)
        s.measure = None
        if not res: return s.draw()
        text, size, color = res
        s.undo = s.undo[-9:] + [s.doc.tobytes()]
        if span:
            page.add_redact_annot(fitz.Rect(span["bbox"]), fill=False)
            page.apply_redactions(images=fitz.PDF_REDACT_IMAGE_NONE, graphics=0)
            page.insert_text(span["origin"], text, fontsize=size, color=color)
        elif tool=="Text": page.insert_text(pt(b), text, fontsize=size, color=color)
        elif tool=="Line": page.draw_line(pt(a), pt(b), color=color, width=1)
        else: page.draw_rect(fitz.Rect(pt(a),pt(b)).normalize(), color=color, width=1)
        s.sync_ui(); s.separate()
    def do_undo(s):
        if s.undo: s.doc = fitz.open("pdf", s.undo.pop()); s.sync_ui(); s.separate()
    def readout(s, e):
        if not s.plates: return
        x,y = (int(v) for v in s.pos(e)); W,H = s.size()
        if x>=W or y>=H: return
        short = {"Cyan":"C", "Magenta":"M", "Yellow":"Y", "Black":"K"}
        if s.pgb:
            ink, src = s.dot_percent(*s.pos(e))
            s.hud.config(text="  ".join(f"{short.get(n,n)} {v:.1f}" for n,v in ink.items()) + f"   |   Total {sum(ink.values()):.1f}%   ·   {src}")
            return
        ink = {n:(255-int(p["data"][y,x]))/2.55 for n,p in s.plates.items()}
        s.hud.config(text="  ".join(f"{short.get(n,n)} {v:.0f}" for n,v in ink.items()) + f"   |   Total {sum(ink.values()):.0f}%")
    def dot_percent(s, x, y, aperture_mm=1.0):
        """Dot area % per plate in a round-ish aperture (1 mm square) around the point, counted from the real bits when the
        full-detail tile is loaded, otherwise from the 150 dpi overview (which is an exact area average of the same bits)."""
        T = s.tile; dpi = s.dpi.get()
        if T and T["gen"] == s.gen and all(n in T["data"] for n in s.plates):
            ppm = T["dpi"]/25.4; cx, cy = (x*72/dpi - T["x0"])*T["dpi"]/72, (y*72/dpi - T["y0"])*T["dpi"]/72; r = aperture_mm*ppm/2
            th, tw = next(iter(T["data"].values())).shape
            a, b, c, d = int(round(cx-r)), int(round(cy-r)), int(round(cx+r)), int(round(cy+r))
            if a >= 0 and b >= 0 and c <= tw and d <= th and c > a and d > b:
                return {n: (255 - float(T["data"][n][b:d, a:c].mean()))/2.55 for n in s.plates}, f"{aperture_mm:g} mm @ {T['dpi']:.0f} dpi"
        r = max(1, int(round(aperture_mm/25.4*dpi/2))); W, H = s.size(); xi, yi = int(x), int(y)
        a, b, c, d = max(0, xi-r), max(0, yi-r), min(W, xi+r), min(H, yi+r)
        return {n: (255 - float(p["data"][b:d, a:c].mean()))/2.55 for n,p in s.plates.items()}, f"{aperture_mm:g} mm @ overview"

    def check(s):
        if s.pgb:
            if not s.plates: return
            d = s.pgb_report()
        elif not s.doc: return
        else: d = preflight_data(s.doc[s.page], s.plates, s.limit.get())
        lim = s.limit.get()
        win = s.modal("Preflight Inspection")
        head = tk.Frame(win, bg=BG); head.pack(fill="x", padx=24, pady=(18,12))
        tt = tk.Frame(head, bg=BG); tt.pack(side="left")
        tk.Label(tt, text="Preflight Inspection", font=FONTS["h"], bg=BG, fg=TEXT).pack(anchor="w")
        tk.Label(tt, text=s.pgb["job"] if s.pgb else f"Page {s.page+1}", font=FONTS["small"], bg=BG, fg=MUTED, wraplength=380, justify="left").pack(anchor="w")
        Btn(head, "×", win.destroy, kind="ghost", padx=8).pack(side="right", anchor="n")
        tk.Frame(win, bg=BORDER, height=1).pack(fill="x")
        body = tk.Frame(win, bg=BG, padx=24, pady=6); body.pack(fill="both", expand=True)
        title = lambda tx: tk.Label(body, text=tx, font=FONTS["uib"], bg=BG, fg=TEXT).pack(anchor="w", pady=(14,6))
        def card():
            f = tk.Frame(body, bg=BG, highlightthickness=1, highlightbackground=BORDER, width=420); f.pack(fill="x"); return f
        def kv(c, k, v, status=None, ok=True, first=False):
            if not first: tk.Frame(c, bg=BORDER, height=1).pack(fill="x")
            r = tk.Frame(c, bg=BG); r.pack(fill="x", padx=14, pady=9)
            tk.Label(r, text=k, font=FONTS["ui"], bg=BG, fg="#52525B").pack(side="left")
            if status: tk.Label(r, text=("✓ " if ok else "⚠ ") + status, font=FONTS["small"], bg=BG, fg=OK if ok else WARN).pack(side="right", padx=(10,0))
            tk.Label(r, text=v, font=FONTS["mono"], bg=BG, fg=WARN if (status and not ok) else TEXT).pack(side="right")
        if s.pgb:
            title("Page Buffer"); c = card()
            kv(c, "Sheet size", f"{d['trim'][0]:.1f} × {d['trim'][1]:.1f} mm", first=True); kv(c, "Resolution", f"{d['res']} dpi")
            kv(c, "Plates", f"{d['plates']} of {d['nsep']}", "Complete" if d["plates"] >= d["nsep"] else "Missing plates", d["plates"] >= d["nsep"])
        else:
            title("Geometry & Bleed"); c = card()
            kv(c, "Trim dimensions", f"{d['trim'][0]:.2f} × {d['trim'][1]:.2f} mm", first=True)
            kv(c, "Smallest bleed margin", f"{d['gap']:.2f} mm", "Pass" if d["gap"] >= 2.99 else "Under 3 mm", d["gap"] >= 2.99)
        if d["peak"] is not None:
            title("Ink Coverage" + (" (from the overview, 150 dpi)" if s.pgb else "")); c = card()
            kv(c, "Peak total ink (TAC)", f"{d['peak']:.1f}%", "OK" if d["peak"] <= lim else f"Over {lim:g}%", d["peak"] <= lim, first=True)
            kv(c, f"Page area over {lim:g}%", f"{d['over']:.3f}%")
            c = card(); c.pack_configure(pady=(8,0))
            for i,(n,v) in enumerate(d["cov"].items()):
                r = tk.Frame(c, bg=BG); r.pack(fill="x", padx=14, pady=(10 if i == 0 else 4, 8 if i == len(d["cov"])-1 else 4))
                tp = tk.Frame(r, bg=BG); tp.pack(fill="x")
                tk.Label(tp, text=n, font=FONTS["ui"], bg=BG, fg=TEXT).pack(side="left"); tk.Label(tp, text=f"{v:.2f}%", font=FONTS["mono"], bg=BG, fg=MUTED).pack(side="right")
                bar = tk.Canvas(r, height=6, bg=PANEL, highlightthickness=0); bar.pack(fill="x", pady=(4,0)); col = "#%02x%02x%02x" % s.plates[n]["color"]
                bar.bind("<Configure>", lambda ev, bar=bar, v=v, col=col: (bar.delete("all"), bar.create_rectangle(0, 0, ev.width*min(v,100)/100, 6, fill=col, outline=col)))
        if not s.pgb: title("Production Checks"); c = card()
        if not s.pgb: kv(c, "Thin strokes (< 0.25 pt)", str(d["thin"]), "None" if not d["thin"] else "Check", not d["thin"], first=True)
        if not s.pgb: kv(c, "Fonts", f"{d['unembedded']} unembedded" if d["unembedded"] else "All embedded", None if d["unembedded"] else "OK", not d["unembedded"])
        if not s.pgb and d["unembedded"]: c.winfo_children()[-1].winfo_children()[-1].config(fg=WARN)
        if not s.pgb: kv(c, "Low-res images (< 300 ppi)", f"{d['low']} of {d['images']}", "None" if not d["low"] else "Check", not d["low"])
        if not s.pgb: kv(c, "RGB images", str(d["rgb"]), "None" if not d["rgb"] else "Check", not d["rgb"])
        tk.Frame(win, bg=BORDER, height=1).pack(fill="x", pady=(14,0))
        ft = tk.Frame(win, bg=PANEL); ft.pack(fill="x")
        Btn(ft, "Done", win.destroy, kind="dark", padx=18).pack(side="right", padx=24, pady=12); s.present(win)

    # ---------- export ----------
    def export(s):
        if not s.plates: return
        win = s.modal("Export"); body = tk.Frame(win, bg=BG, padx=24, pady=18); body.pack()
        tk.Label(body, text="Export", font=FONTS["h"], bg=BG, fg=TEXT).pack(anchor="w")
        tk.Label(body, text="Choose what to save", font=FONTS["small"], bg=BG, fg=MUTED).pack(anchor="w", pady=(0,10))
        cards = {}
        def paint():
            for k,(f, labels, dot) in cards.items():
                on = s.exp.get() == k; col = "#EFF6FF" if on else BG
                f.config(bg=col, highlightbackground=ACCENT if on else BORDER); dot.config(text="●" if on else "○", fg=ACCENT if on else "#A1A1AA")
                for l in labels: l.config(bg=col)
        def pick(k): s.exp.set(k); paint()
        for key, label, desc, ext in EXPORTS:
            f = tk.Frame(body, bg=BG, highlightthickness=1, highlightbackground=BORDER, cursor="hand2", padx=12, pady=8); f.pack(fill="x", pady=3)
            dot = tk.Label(f, text="○", font=FONTS["ui"], bg=BG); dot.pack(side="left", padx=(0,10))
            col = tk.Frame(f, bg=BG); col.pack(side="left", fill="x")
            a = tk.Label(col, text=label, font=FONTS["uib"], bg=BG, fg=TEXT, anchor="w"); a.pack(anchor="w")
            b = tk.Label(col, text=desc, font=FONTS["small"], bg=BG, fg=MUTED, anchor="w"); b.pack(anchor="w")
            cards[key] = (f, [dot, col, a, b], dot)
            for w in (f, dot, col, a, b): w.bind("<Button-1>", lambda ev, k=key: pick(k))
        paint()
        bt = tk.Frame(body, bg=BG); bt.pack(fill="x", pady=(14,0))
        Btn(bt, "Export", lambda: (win.destroy(), s.do_export(s.exp.get())), kind="primary", padx=18).pack(side="right")
        Btn(bt, "Cancel", win.destroy).pack(side="right", padx=(0,8)); s.present(win)
    def export_pgb_tiffs(s, stem):  # full 2400 dpi 1-bit TIFF per visible plate, written in the background
        paths = {i["color"]: i["path"] for i in s.pgb["infos"]}
        safe = lambda n: re.sub(r"[^\w\- ]", "_", n)
        futs = {n: s.submit(pgb_tiff_job, paths[n], stem + "_" + safe(n) + ".tif") for n,p in s.plates.items() if p["on"].get()}
        def poll():
            done = sum(f.done() for f in futs.values())
            if done < len(futs):
                s.status.config(text=f"Writing full-resolution TIFFs… {done}/{len(futs)}"); return s.root.after(500, poll)
            bad = [f.exception() for f in futs.values() if f.exception()]
            if bad: messagebox.showerror("Export", str(bad[0]))
            s.status.config(text=f"Saved {len(futs) - len(bad)} TIFF files next to {stem}")
        poll()
    def do_export(s, kind):
        key, label, desc, ext = next(x for x in EXPORTS if x[0] == kind); plates = kind.startswith("plates")
        if s.pgb and kind in ("pdf", "ps"): return messagebox.showerror("Export", "This export is only available for PDF files.")
        base = re.sub(r"[^\w\- .+]", "_", s.pgb["job"]) if s.pgb else os.path.splitext(os.path.basename(s.cur))[0] or "export"
        path = filedialog.asksaveasfilename(defaultextension=ext, initialfile=base if plates else base + ext, filetypes=[(label, "*" + ext)],
                                            title="Base file name for the plate files" if plates else "Export")
        if not path: return
        dpi = s.dpi.get()
        if s.pgb and kind == "plates_tif": return s.export_pgb_tiffs(os.path.splitext(path)[0])
        if kind == "pdf":
            if not s.doc: return messagebox.showerror("Export", "No PDF is open.")
            if s.cur and os.path.abspath(path) == os.path.abspath(s.cur): return messagebox.showerror("Export", "Choose a different file name than the original.")
            s.doc.save(path)
        elif kind == "ps": s.save_ps(path)
        elif plates:
            stem = os.path.splitext(path)[0]
            for n,p in s.plates.items():
                if p["on"].get():
                    nm = re.sub(r"[^\w\- ]", "_", n); im = Image.fromarray(p["data"])
                    if kind == "plates_png": im.save(f"{stem}_{nm}.png", dpi=(dpi,dpi))
                    else: im.save(f"{stem}_{nm}.tif", dpi=(dpi,dpi), compression="tiff_lzw")
        else:
            W,H = s.size(); out = Image.new("RGB", (W,H), "white")
            for y in range(0, H, 1024): out.paste(s.render(0, y, W, min(1024, H-y), 1, False), (0, y))
            out.save(path, dpi=(dpi,dpi), quality=95, subsampling=0) if kind == "jpg" else out.save(path, dpi=(dpi,dpi))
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
    import multiprocessing; multiprocessing.freeze_support()   # needed so the PGB decoder processes work in the built app
    root = tk.Tk(); App(root); root.mainloop()
