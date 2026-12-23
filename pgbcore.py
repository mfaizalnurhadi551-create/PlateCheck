"""PGB reading and the heavy lifting for Harlequin page buffers (/Compressed 7, 1-bit).
Kept in its own small module so the worker processes only import what they need (numpy, zlib, ctypes)."""
import ctypes, hashlib, os, re, struct, sys, time, zlib
import numpy as np

CFG = os.path.expanduser("~/.platecheck.json")   # the cache folder lives next to the settings file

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
                    if hasattr(lib, "pgb_inkcount"):
                        lib.pgb_inkcount.argtypes = [V, I, I, I]; lib.pgb_inkcount.restype = ctypes.c_uint64
                    if hasattr(lib, "pgb_compose"):
                        lib.pgb_compose.argtypes = [V, V, V, V, I, I, I, I, I, V, ctypes.c_float, I, V]; lib.pgb_compose.restype = None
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

def low_priority():
    """Initializer for background workers: they must never slow down the work you are waiting for."""
    try:
        if sys.platform == "win32": ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x00004000)   # BELOW_NORMAL
        else: os.nice(10)
    except Exception: pass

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

def pgb_ov_path(path, s=16):
    """Where the finished overview of this plate is cached (same file pgb_preview_job writes)."""
    st = os.stat(path); base = hashlib.sha1(f"v2|{os.path.abspath(path)}|{st.st_size}|{st.st_mtime_ns}".encode()).hexdigest()
    return os.path.join(pgb_cache_dir(), f"{base}_{s}.npy")

def pgb_ink_path(path):
    """Where the exact ink pixel count of a plate is remembered."""
    return pgb_ov_path(path, 16)[:-len("_16.npy")] + "_ink.json"

def count_ink(a, w):
    """Exact number of ink pixels among the first w pixels of every line of a band (pixel-order bytes)."""
    lib = pgb_lib(); ln, bl = a.shape
    if lib is not None and hasattr(lib, "pgb_inkcount"): return int(lib.pgb_inkcount(a.ctypes.data, ln, bl, w))
    n = 0
    for q in range(0, ln, 256): n += int(np.unpackbits(a[q:q+256, :(w + 7)//8], axis=1)[:, :w].sum(dtype=np.int64))
    return n

def pgb_ink_job(path):
    """Count every ink pixel of a plate (decodes all bands, about a second): exact, from the RIP's own bits."""
    f = PGBFile(pgb_info(path)); i = f.i; total = 0
    for b in range(i["nb"]):
        if f.lines(b) > 0: total += count_ink(f.band(b), i["W"])
    return total

def pgb_band_job(path, b):
    """Decode ONE band of one plate and return its part of the 16x overview: (band, first_group, rows, partial_groups).
    rows: finished overview lines (uint8, 255 = no ink) for the 16-line groups that lie fully inside this band;
    partial_groups: [(group, lines_counted, sums)] for the groups that continue into a neighbouring band."""
    i = pgb_info(path); f = PGBFile(i); ln = f.lines(b); w = i["W"] // 16; h16 = i["H"] // 16; bl = i["bl"]
    if ln <= 0: return b, 0, np.zeros((0, w), np.uint8), [], 0
    a = f.band(b); g0 = b * i["bh"]; lib = pgb_lib(); groups = []; r = 0; ink = count_ink(a, i["W"])
    if lib is not None and bl % 8 == 0 and bl >= 2 * w:
        acc = np.zeros(bl // 2 + 8, np.uint32)
        while r < ln:
            take = min(16 - (g0 + r) % 16, ln - r); acc[:] = 0
            lib.pgb_rowsum16(a.ctypes.data + r * bl, take, bl, w, acc.ctypes.data)
            groups.append(((g0 + r) // 16, take, acc[:w].astype(np.uint16))); r += take
    else:   # without the compiled helpers
        cols = np.empty((ln, w), np.uint16)
        for q in range(0, ln, 256):
            bits = np.unpackbits(a[q:q+256], axis=1); cols[q:q+256] = bits[:, :w*16].reshape(len(bits), w, 16).sum(2, dtype=np.uint16)
        while r < ln:
            take = min(16 - (g0 + r) % 16, ln - r); groups.append(((g0 + r) // 16, take, cols[r:r+take].sum(0, dtype=np.uint16))); r += take
    full = [(g, np.uint8(np.round(255 - acc.astype(np.float32) * (255.0 / 256)))) for g, n, acc in groups if n == 16 and g < h16]
    part = [(g, n, acc) for g, n, acc in groups if n < 16]
    return b, (full[0][0] if full else 0), (np.stack([x[1] for x in full]) if full else np.zeros((0, w), np.uint8)), part, ink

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

