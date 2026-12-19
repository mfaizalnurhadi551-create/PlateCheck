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
