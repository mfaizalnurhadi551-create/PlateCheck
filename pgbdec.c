/* pgbdec: fast decoder helpers for Harlequin PGB page buffers (/Compressed 7, 1-bit).
 * Build:  gcc -O2 -shared -fPIC -o libpgbdec.so pgbdec.c      (Windows: pgbdec.dll, macOS: libpgbdec.dylib)
 * PlateCheck loads it with ctypes and falls back to plain Python when it is missing. */
#include <stdint.h>
#include <string.h>

#ifdef _WIN32
#define EXPORT __declspec(dllexport)
#else
#define EXPORT __attribute__((visibility("default")))
#endif

/* Expand one compressed band into out (zero-initialised, capacity cap >= size). The result is still XOR-delta coded.
 * Returns 0 on success, negative on a malformed band. */
EXPORT int pgb_unpack(const uint8_t *x, int64_t xn, uint8_t *out, int64_t size, int64_t cap)
{
    if (xn == 0) return 0;
    if (x[0] != 7) return -1;
    int64_t p = 1, n = 0;
    while (p < xn) {
        uint8_t o = x[p++];
        int64_t k;
        if (o == 0xff) break;                                   /* end of band */
        if (o == 0xfb || o == 0xfc) {                           /* run of 00 */
            if (o == 0xfb) { if (p + 1 > xn) return -5; k = x[p]; p += 1; }
            else           { if (p + 2 > xn) return -5; k = x[p] | ((int64_t)x[p + 1] << 8); p += 2; }
            n += k;
        } else if (o == 0xfd || o == 0xfe) {                    /* run of FF */
            if (o == 0xfd) { if (p + 1 > xn) return -5; k = x[p]; p += 1; }
            else           { if (p + 2 > xn) return -5; k = x[p] | ((int64_t)x[p + 1] << 8); p += 2; }
            if (n + k > cap) return -3;
            memset(out + n, 0xff, (size_t)k); n += k;
        } else if (o > 0xc8) {                                  /* plain literals */
            k = o - 0xc8;
            if (p + k > xn || n + k > cap) return -3;
            memcpy(out + n, x + p, (size_t)k); n += k; p += k;
        } else if (o == 0xc8) {
            return -2;                                          /* never seen: format unknown */
        } else if (o < 0x72) {                                  /* (3..40) x 00, then 1..3 literals */
            int fam = o / 38, z = o % 38;
            n += z + 3; k = fam + 1;
            if (p + k > xn || n + k > cap) return -3;
            memcpy(out + n, x + p, (size_t)k); n += k; p += k;
        } else if (o < 0x98) {                                  /* (3..40) x FF, then 1 literal */
            k = o - 0x72 + 3;
            if (p + 1 > xn || n + k + 1 > cap) return -3;
            memset(out + n, 0xff, (size_t)k); n += k; out[n] = x[p]; n++; p++;
        } else {                                                /* bitmask group: 1..48 bytes */
            int length = o - 0x97;
            if (n + length > cap) return -3;
            for (int s = 0; s < length; s += 8) {
                if (p >= xn) return -5;
                uint8_t mask = x[p++];
                int cnt = length - s < 8 ? length - s : 8;
                for (int i = 0; i < cnt; i++)
                    if ((mask >> i) & 1) { if (p >= xn) return -5; out[n + s + i] = x[p++]; }
            }
            n += length;
        }
        if (n > cap) return -3;
    }
    return n == size ? 0 : -4;
}

/* In place: XOR every line with the one above (delta decoding); then, if swap != 0, reverse the bytes inside every
 * 8-byte word so the bytes are in pixel order (PackingUnit 64, HighByteFirst false). bl must be a multiple of 8 for swap. */
EXPORT void pgb_finish(uint8_t *a, int ln, int bl, int swap)
{
    for (int y = 1; y < ln; y++) {
        uint8_t *cur = a + (int64_t)y * bl, *prev = cur - bl;
        int i = 0;
        for (; i + 8 <= bl; i += 8) {
            uint64_t c, p; memcpy(&c, cur + i, 8); memcpy(&p, prev + i, 8); c ^= p; memcpy(cur + i, &c, 8);
        }
        for (; i < bl; i++) cur[i] ^= prev[i];
    }
    if (swap && bl % 8 == 0) {
        for (int64_t i = 0; i < (int64_t)ln * bl; i += 8) {
            uint8_t t[8]; memcpy(t, a + i, 8);
            a[i] = t[7]; a[i+1] = t[6]; a[i+2] = t[5]; a[i+3] = t[4]; a[i+4] = t[3]; a[i+5] = t[2]; a[i+6] = t[1]; a[i+7] = t[0];
        }
    }
}

/* Add the dot counts of nrows lines into acc: acc[g] += number of ink pixels in pixels 16g..16g+15 (two bytes).
 * acc needs at least bl/2 entries. Four 16-pixel groups are counted per 64-bit word (little-endian machines). */
EXPORT void pgb_rowsum16(const uint8_t *pix, int nrows, int bl, int w, uint32_t *acc)
{
    (void)w;
    int words = bl / 8;
    for (int r = 0; r < nrows; r++) {
        const uint8_t *row = pix + (int64_t)r * bl;
        uint32_t *a = acc;
        for (int i = 0; i < words; i++, a += 4) {
            uint64_t v; memcpy(&v, row + (int64_t)i * 8, 8);
            v = v - ((v >> 1) & 0x5555555555555555ULL);
            v = (v & 0x3333333333333333ULL) + ((v >> 2) & 0x3333333333333333ULL);
            v = (v + (v >> 4)) & 0x0F0F0F0F0F0F0F0FULL;
            v = (v + (v >> 8)) & 0x00FF00FF00FF00FFULL;      /* per 16-bit lane: ink pixels in 16 pixels */
            a[0] += (uint32_t)(v & 0xFFFF); a[1] += (uint32_t)((v >> 16) & 0xFFFF);
            a[2] += (uint32_t)((v >> 32) & 0xFFFF); a[3] += (uint32_t)(v >> 48);
        }
    }
}

/* Compose rows [y0, y1) of the view from already resampled plates (uint8 images of w x h, 255 = no ink).
 * roles: 0..3 = process C, M, Y, K (mixed with the Neugebauer table neug[16][3]); 4 = spot colour (colors[3*i..], 0..255).
 * Per-plate transparency opac[i] (0..1), global opacity gop, optional greyscale. Called from several threads on different row ranges. */
EXPORT void pgb_compose(const uint8_t * const *planes, const int *roles, const float *opac, const float *colors,
                        int n, int w, int h, int y0, int y1, const float *neug, float gop, int grey, uint8_t *out)
{
    (void)h;
    for (int y = y0; y < y1; y++) {
        for (int x = 0; x < w; x++) {
            int64_t idx = (int64_t)y * w + x;
            float c = 0, m = 0, yy = 0, k = 0, f0 = 1, f1 = 1, f2 = 1;
            for (int i = 0; i < n; i++) {
                uint8_t a = planes[i][idx];
                if (a == 255) continue;
                float ink = (255 - a) * (1.0f / 255.0f) * opac[i];
                int r = roles[i];
                if (r == 0) c = ink; else if (r == 1) m = ink; else if (r == 2) yy = ink; else if (r == 3) k = ink;
                else { const float *col = colors + 3 * i; f0 *= 1 - ink * (1 - col[0] / 255); f1 *= 1 - ink * (1 - col[1] / 255); f2 *= 1 - ink * (1 - col[2] / 255); }
            }
            float R, G, B;
            if (c == 0 && m == 0 && yy == 0 && k == 0) { R = G = B = 255; }
            else {
                float wc[2] = {1 - c, c}, wm[2] = {1 - m, m}, wy[2] = {1 - yy, yy}, wk[2] = {1 - k, k};
                R = G = B = 0;
                for (int ci = 0; ci < 2; ci++) for (int mi = 0; mi < 2; mi++) for (int yi = 0; yi < 2; yi++) for (int ki = 0; ki < 2; ki++) {
                    float wt = wc[ci] * wm[mi] * wy[yi] * wk[ki]; const float *P = neug + 3 * (((ci * 2 + mi) * 2 + yi) * 2 + ki);
                    R += wt * P[0]; G += wt * P[1]; B += wt * P[2];
                }
            }
            R *= f0; G *= f1; B *= f2;
            if (grey) { float g = 0.299f * R + 0.587f * G + 0.114f * B; R = G = B = g; }
            R = 255 - (255 - R) * gop; G = 255 - (255 - G) * gop; B = 255 - (255 - B) * gop;
            R = R < 0 ? 0 : R > 255 ? 255 : R; G = G < 0 ? 0 : G > 255 ? 255 : G; B = B < 0 ? 0 : B > 255 ? 255 : B;
            out[3 * idx] = (uint8_t)R; out[3 * idx + 1] = (uint8_t)G; out[3 * idx + 2] = (uint8_t)B;
        }
    }
}

/* Number of ink pixels in ln lines of a band (bytes in pixel order, leftmost pixel = highest bit); only the first w pixels of
 * every line count, so the padding bits at the end of a line are ignored. */
EXPORT uint64_t pgb_inkcount(const uint8_t *pix, int ln, int bl, int w)
{
    static uint8_t pop[256]; static int init = 0;
    if (!init) { for (int v = 0; v < 256; v++) { int c = 0; for (int b = 0; b < 8; b++) c += (v >> b) & 1; pop[v] = (uint8_t)c; } init = 1; }
    int full = w / 8, rem = w % 8; uint64_t total = 0;
    for (int r = 0; r < ln; r++) {
        const uint8_t *row = pix + (int64_t)r * bl; int i = 0;
        for (; i + 8 <= full; i += 8) { uint64_t v; memcpy(&v, row + i, 8); total += (uint64_t)__builtin_popcountll(v); }
        for (; i < full; i++) total += pop[row[i]];
        if (rem) total += pop[row[full] & (uint8_t)(0xFF << (8 - rem))];
    }
    return total;
}
