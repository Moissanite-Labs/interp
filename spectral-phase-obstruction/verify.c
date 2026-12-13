/*
 * Independent ISO C11 exact verifier and kernel benchmark for the
 * spectral phase-obstruction certificate (prior art: arXiv:2609.00788).
 *
 * Build (strict ISO C11, zero external libraries):
 *   gcc -std=c11 -O3 -Wall -Wextra -Werror -pedantic verify.c -o verify_c
 *   gcc -std=c11 -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer \
 *       -Wall -Wextra -Werror -pedantic verify.c -o verify_c_san
 */

#include <ctype.h>
#include <inttypes.h>
#include <limits.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define EXPECTED_SCHEMA    "spectral-phase-obstruction-v1"
#define EXPECTED_REFERENCE "arXiv:2609.00788"
#define EXPECTED_TOOLCHAIN "leanprover/lean4:v4.36.0"

static const char *const LEAN_TRACKED_FILES[9] = {
    "lean-toolchain",
    "lakefile.toml",
    "lake-manifest.json",
    "SpectralPhaseObstruction.lean",
    "SpectralPhaseObstruction/IntArith.lean",
    "SpectralPhaseObstruction/HaarBox2D.lean",
    "SpectralPhaseObstruction/SpectralPhase.lean",
    "SpectralPhaseObstruction/LipschitzControl.lean",
    "VerifyAxioms.lean"
};

static const char *const LEAN_CORE_MODULES[4] = {
    "SpectralPhaseObstruction/IntArith.lean",
    "SpectralPhaseObstruction/HaarBox2D.lean",
    "SpectralPhaseObstruction/SpectralPhase.lean",
    "SpectralPhaseObstruction/LipschitzControl.lean"
};

static const char *const EXPECTED_PATCH_NAMES[6] = {
    "nyquist_checkerboard",
    "lh_vertical_stripes",
    "hl_horizontal_stripes",
    "ocr_piecewise_constant_stroke",
    "ocr_plus_nyquist_superposition",
    "mixed_natural_patch"
};

/* Scaled 8th roots of unity: 2 * exp(-i * 2*pi*k / 8) in Z[sqrt(2)][i]. */
static const int64_t TWIDDLE8_X2[8][4] = {
    {  2,  0,  0,  0 },
    {  0,  1,  0, -1 },
    {  0,  0, -2,  0 },
    {  0, -1,  0, -1 },
    { -2,  0,  0,  0 },
    {  0, -1,  0,  1 },
    {  0,  0,  2,  0 },
    {  0,  1,  0,  1 }
};

static void fail_msg(const char *msg) {
    fprintf(stderr, "VERIFICATION_FAILED: %s\n", msg);
    exit(1);
}

static void check_cond(bool cond, const char *msg) {
    if (!cond) {
        fail_msg(msg);
    }
}

/* ========================================================================= */
/* Portable ISO C11 Unsigned 128-bit & Overflow-Checked Exact Arithmetic     */
/* ========================================================================= */

typedef struct {
    uint64_t hi;
    uint64_t lo;
} U128;

static U128 u128_mul64(uint64_t a, uint64_t b) {
    uint64_t a_lo = a & 0xFFFFFFFFULL;
    uint64_t a_hi = a >> 32;
    uint64_t b_lo = b & 0xFFFFFFFFULL;
    uint64_t b_hi = b >> 32;

    uint64_t p0 = a_lo * b_lo;
    uint64_t p1 = a_lo * b_hi;
    uint64_t p2 = a_hi * b_lo;
    uint64_t p3 = a_hi * b_hi;

    uint64_t mid = (p0 >> 32) + (p1 & 0xFFFFFFFFULL) + (p2 & 0xFFFFFFFFULL);
    U128 r;
    r.lo = (p0 & 0xFFFFFFFFULL) | (mid << 32);
    r.hi = p3 + (p1 >> 32) + (p2 >> 32) + (mid >> 32);
    return r;
}

static int u128_cmp(U128 a, U128 b) {
    if (a.hi < b.hi) return -1;
    if (a.hi > b.hi) return 1;
    if (a.lo < b.lo) return -1;
    if (a.lo > b.lo) return 1;
    return 0;
}

static uint64_t i64_abs_u64(int64_t x) {
    if (x >= 0) return (uint64_t)x;
    return (uint64_t)(-(x + 1)) + 1ULL;
}

static uint64_t u64_gcd(uint64_t a, uint64_t b) {
    while (b != 0) {
        uint64_t t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static int64_t i64_add_chk(int64_t a, int64_t b) {
    if ((b > 0 && a > INT64_MAX - b) || (b < 0 && a < INT64_MIN - b)) {
        fail_msg("int64 addition overflow");
    }
    return a + b;
}

static int64_t i64_sub_chk(int64_t a, int64_t b) {
    if ((b < 0 && a > INT64_MAX + b) || (b > 0 && a < INT64_MIN + b)) {
        fail_msg("int64 subtraction overflow");
    }
    return a - b;
}

static int64_t i64_mul_chk(int64_t a, int64_t b) {
    if (a == 0 || b == 0) return 0;
    uint64_t ua = i64_abs_u64(a);
    uint64_t ub = i64_abs_u64(b);
    U128 p = u128_mul64(ua, ub);
    bool neg = (a < 0) != (b < 0);
    if (p.hi != 0) fail_msg("int64 multiplication overflow");
    if (!neg) {
        if (p.lo > (uint64_t)INT64_MAX) fail_msg("int64 multiplication overflow");
        return (int64_t)p.lo;
    } else {
        uint64_t lim = (uint64_t)INT64_MAX + 1ULL;
        if (p.lo > lim) fail_msg("int64 multiplication overflow");
        if (p.lo == lim) return INT64_MIN;
        return -(int64_t)p.lo;
    }
}

static int64_t i64_isqrt(int64_t n) {
    check_cond(n >= 0, "isqrt of negative integer");
    uint64_t x = (uint64_t)n;
    uint64_t lo = 0, hi = 3037000499ULL;
    if (x < hi) hi = x;
    while (lo <= hi) {
        uint64_t mid = lo + ((hi - lo) >> 1);
        uint64_t sq = mid * mid;
        if (sq == x) return (int64_t)mid;
        if (sq < x) {
            lo = mid + 1;
        } else {
            if (mid == 0) break;
            hi = mid - 1;
        }
    }
    return (int64_t)hi;
}

typedef struct {
    int64_t num;
    int64_t den; /* always > 0, gcd(|num|, den) == 1 */
} Frac;

static Frac frac_make(int64_t num, int64_t den) {
    check_cond(den != 0, "zero denominator");
    if (den < 0) {
        check_cond(num != INT64_MIN && den != INT64_MIN, "fraction negation overflow");
        num = -num;
        den = -den;
    }
    uint64_t g = u64_gcd(i64_abs_u64(num), (uint64_t)den);
    Frac f;
    f.num = num / (int64_t)g;
    f.den = den / (int64_t)g;
    return f;
}

static bool frac_eq(Frac a, Frac b) {
    return a.num == b.num && a.den == b.den;
}

static int frac_cmp(Frac a, Frac b) {
    if (a.num < 0 && b.num >= 0) return -1;
    if (a.num >= 0 && b.num < 0) return 1;
    U128 lhs = u128_mul64(i64_abs_u64(a.num), (uint64_t)b.den);
    U128 rhs = u128_mul64(i64_abs_u64(b.num), (uint64_t)a.den);
    int c = u128_cmp(lhs, rhs);
    return (a.num < 0) ? -c : c;
}

static Frac frac_add(Frac a, Frac b) {
    uint64_t g = u64_gcd((uint64_t)a.den, (uint64_t)b.den);
    int64_t ad = a.den / (int64_t)g;
    int64_t bd = b.den / (int64_t)g;
    int64_t num = i64_add_chk(i64_mul_chk(a.num, bd), i64_mul_chk(b.num, ad));
    int64_t den = i64_mul_chk(ad, b.den);
    return frac_make(num, den);
}

static Frac frac_mul(Frac a, Frac b) {
    uint64_t g1 = u64_gcd(i64_abs_u64(a.num), (uint64_t)b.den);
    uint64_t g2 = u64_gcd(i64_abs_u64(b.num), (uint64_t)a.den);
    int64_t n1 = a.num / (int64_t)g1;
    int64_t d2 = b.den / (int64_t)g1;
    int64_t n2 = b.num / (int64_t)g2;
    int64_t d1 = a.den / (int64_t)g2;
    return frac_make(i64_mul_chk(n1, n2), i64_mul_chk(d1, d2));
}

/* ========================================================================= */
/* Independent FIPS 180-4 SHA-256                                            */
/* ========================================================================= */

static const uint32_t SHA256_K[64] = {
    0x428a2f98U, 0x71374491U, 0xb5c0fbcfU, 0xe9b5dba5U,
    0x3956c25bU, 0x59f111f1U, 0x923f82a4U, 0xab1c5ed5U,
    0xd807aa98U, 0x12835b01U, 0x243185beU, 0x550c7dc3U,
    0x72be5d74U, 0x80deb1feU, 0x9bdc06a7U, 0xc19bf174U,
    0xe49b69c1U, 0xefbe4786U, 0x0fc19dc6U, 0x240ca1ccU,
    0x2de92c6fU, 0x4a7484aaU, 0x5cb0a9dcU, 0x76f988daU,
    0x983e5152U, 0xa831c66dU, 0xb00327c8U, 0xbf597fc7U,
    0xc6e00bf3U, 0xd5a79147U, 0x06ca6351U, 0x14292967U,
    0x27b70a85U, 0x2e1b2138U, 0x4d2c6dfcU, 0x53380d13U,
    0x650a7354U, 0x766a0abbU, 0x81c2c92eU, 0x92722c85U,
    0xa2bfe8a1U, 0xa81a664bU, 0xc24b8b70U, 0xc76c51a3U,
    0xd192e819U, 0xd6990624U, 0xf40e3585U, 0x106aa070U,
    0x19a4c116U, 0x1e376c08U, 0x2748774cU, 0x34b0bcb5U,
    0x391c0cb3U, 0x4ed8aa4aU, 0x5b9cca4fU, 0x682e6ff3U,
    0x748f82eeU, 0x78a5636fU, 0x84c87814U, 0x8cc70208U,
    0x90befffaU, 0xa4506cebU, 0xbef9a3f7U, 0xc67178f2U
};

static uint32_t rotr32(uint32_t x, unsigned n) {
    return (x >> n) | (x << (32U - n));
}

static void sha256_block(uint32_t state[8], const uint8_t blk[64]) {
    uint32_t w[64];
    for (int i = 0; i < 16; ++i) {
        w[i] = ((uint32_t)blk[i * 4] << 24) |
               ((uint32_t)blk[i * 4 + 1] << 16) |
               ((uint32_t)blk[i * 4 + 2] << 8) |
               (uint32_t)blk[i * 4 + 3];
    }
    for (int i = 16; i < 64; ++i) {
        uint32_t s0 = rotr32(w[i - 15], 7) ^ rotr32(w[i - 15], 18) ^ (w[i - 15] >> 3);
        uint32_t s1 = rotr32(w[i - 2], 17) ^ rotr32(w[i - 2], 19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }
    uint32_t a = state[0], b = state[1], c = state[2], d = state[3];
    uint32_t e = state[4], f = state[5], g = state[6], h = state[7];
    for (int i = 0; i < 64; ++i) {
        uint32_t S1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t t1 = h + S1 + ch + SHA256_K[i] + w[i];
        uint32_t S0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t t2 = S0 + maj;
        h = g; g = f; f = e; e = d + t1;
        d = c; c = b; b = a; a = t1 + t2;
    }
    state[0] += a; state[1] += b; state[2] += c; state[3] += d;
    state[4] += e; state[5] += f; state[6] += g; state[7] += h;
}

static void sha256_hex(const uint8_t *data, size_t len, char out_hex[65]) {
    uint32_t st[8] = {
        0x6a09e667U, 0xbb67ae85U, 0x3c6ef372U, 0xa54ff53aU,
        0x510e527fU, 0x9b05688cU, 0x1f83d9abU, 0x5be0cd19U
    };
    size_t pos = 0;
    while (len - pos >= 64) {
        sha256_block(st, data + pos);
        pos += 64;
    }
    uint8_t tail[128];
    memset(tail, 0, sizeof(tail));
    size_t rem = len - pos;
    if (rem > 0) memcpy(tail, data + pos, rem);
    tail[rem] = 0x80U;
    size_t total_blks = (rem < 56) ? 64 : 128;
    uint64_t bit_len = (uint64_t)len * 8ULL;
    for (int i = 0; i < 8; ++i) {
        tail[total_blks - 1 - (size_t)i] = (uint8_t)(bit_len >> (i * 8));
    }
    sha256_block(st, tail);
    if (total_blks == 128) sha256_block(st, tail + 64);

    static const char HEX[] = "0123456789abcdef";
    for (int i = 0; i < 8; ++i) {
        for (int j = 7; j >= 0; --j) {
            out_hex[i * 8 + (7 - j)] = HEX[(st[i] >> (j * 4)) & 0xFU];
        }
    }
    out_hex[64] = '\0';
}

static uint8_t *read_entire_file(const char *path, size_t *out_len) {
    FILE *fp = fopen(path, "rb");
    if (!fp) {
        fprintf(stderr, "VERIFICATION_FAILED: cannot open file: %s\n", path);
        exit(1);
    }
    if (fseek(fp, 0, SEEK_END) != 0) fail_msg("fseek failed");
    long sz = ftell(fp);
    if (sz < 0) fail_msg("ftell failed");
    if (fseek(fp, 0, SEEK_SET) != 0) fail_msg("fseek rewind failed");
    size_t n = (size_t)sz;
    uint8_t *buf = (uint8_t *)malloc(n + 1);
    if (!buf) fail_msg("out of memory");
    if (n > 0 && fread(buf, 1, n, fp) != n) fail_msg("fread failed");
    buf[n] = '\0';
    fclose(fp);
    *out_len = n;
    return buf;
}

/* ========================================================================= */
/* Strict Recursive-Descent JSON Parser (0 floats, 0 duplicate keys)         */
/* ========================================================================= */

typedef enum {
    J_NULL,
    J_BOOL,
    J_INT,
    J_STR,
    J_ARR,
    J_OBJ
} JType;

typedef struct JVal JVal;

typedef struct {
    char *key;
    JVal *val;
} JMember;

struct JVal {
    JType type;
    union {
        bool b;
        int64_t i;
        char *s;
        struct { JVal **items; size_t len; } arr;
        struct { JMember *members; size_t len; } obj;
    } u;
};

typedef struct {
    const char *src;
    size_t len;
    size_t pos;
    int depth;
} JParser;

static void j_free(JVal *v) {
    if (!v) return;
    if (v->type == J_STR) {
        free(v->u.s);
    } else if (v->type == J_ARR) {
        for (size_t i = 0; i < v->u.arr.len; ++i) j_free(v->u.arr.items[i]);
        free(v->u.arr.items);
    } else if (v->type == J_OBJ) {
        for (size_t i = 0; i < v->u.obj.len; ++i) {
            free(v->u.obj.members[i].key);
            j_free(v->u.obj.members[i].val);
        }
        free(v->u.obj.members);
    }
    free(v);
}

static void jp_skip_ws(JParser *p) {
    while (p->pos < p->len) {
        char c = p->src[p->pos];
        if (c == ' ' || c == '\t' || c == '\n' || c == '\r') {
            p->pos++;
        } else {
            break;
        }
    }
}

static char *jp_parse_string_raw(JParser *p) {
    check_cond(p->pos < p->len && p->src[p->pos] == '"', "JSON expected '\"'");
    p->pos++;
    size_t cap = 64, out_len = 0;
    char *buf = (char *)malloc(cap);
    if (!buf) fail_msg("out of memory");
    while (p->pos < p->len) {
        unsigned char c = (unsigned char)p->src[p->pos++];
        if (c == '"') {
            buf[out_len] = '\0';
            return buf;
        }
        check_cond(c >= 0x20U, "unescaped control character in JSON string");
        char out_c = (char)c;
        if (c == '\\') {
            check_cond(p->pos < p->len, "unterminated JSON escape");
            char esc = p->src[p->pos++];
            switch (esc) {
                case '"':  out_c = '"'; break;
                case '\\': out_c = '\\'; break;
                case '/':  out_c = '/'; break;
                case 'b':  out_c = '\b'; break;
                case 'f':  out_c = '\f'; break;
                case 'n':  out_c = '\n'; break;
                case 'r':  out_c = '\r'; break;
                case 't':  out_c = '\t'; break;
                default: fail_msg("unsupported JSON escape sequence");
            }
        }
        if (out_len + 2 >= cap) {
            cap *= 2;
            char *nb = (char *)realloc(buf, cap);
            if (!nb) fail_msg("out of memory");
            buf = nb;
        }
        buf[out_len++] = out_c;
    }
    fail_msg("unterminated JSON string");
    return NULL;
}

static JVal *jp_parse_val(JParser *p);

static JVal *jp_parse_array(JParser *p) {
    p->pos++; /* '[' */
    jp_skip_ws(p);
    JVal *v = (JVal *)calloc(1, sizeof(JVal));
    if (!v) fail_msg("out of memory");
    v->type = J_ARR;
    if (p->pos < p->len && p->src[p->pos] == ']') {
        p->pos++;
        return v;
    }
    size_t cap = 8;
    v->u.arr.items = (JVal **)malloc(cap * sizeof(JVal *));
    if (!v->u.arr.items) fail_msg("out of memory");
    for (;;) {
        jp_skip_ws(p);
        JVal *item = jp_parse_val(p);
        if (v->u.arr.len == cap) {
            cap *= 2;
            JVal **ni = (JVal **)realloc(v->u.arr.items, cap * sizeof(JVal *));
            if (!ni) fail_msg("out of memory");
            v->u.arr.items = ni;
        }
        v->u.arr.items[v->u.arr.len++] = item;
        jp_skip_ws(p);
        check_cond(p->pos < p->len, "unterminated JSON array");
        if (p->src[p->pos] == ',') {
            p->pos++;
        } else if (p->src[p->pos] == ']') {
            p->pos++;
            return v;
        } else {
            fail_msg("expected ',' or ']' in JSON array");
        }
    }
}

static JVal *jp_parse_object(JParser *p) {
    p->pos++; /* '{' */
    jp_skip_ws(p);
    JVal *v = (JVal *)calloc(1, sizeof(JVal));
    if (!v) fail_msg("out of memory");
    v->type = J_OBJ;
    if (p->pos < p->len && p->src[p->pos] == '}') {
        p->pos++;
        return v;
    }
    size_t cap = 8;
    v->u.obj.members = (JMember *)malloc(cap * sizeof(JMember));
    if (!v->u.obj.members) fail_msg("out of memory");
    for (;;) {
        jp_skip_ws(p);
        char *key = jp_parse_string_raw(p);
        for (size_t i = 0; i < v->u.obj.len; ++i) {
            if (strcmp(v->u.obj.members[i].key, key) == 0) {
                fail_msg("duplicate JSON key");
            }
        }
        jp_skip_ws(p);
        check_cond(p->pos < p->len && p->src[p->pos] == ':', "expected ':' in JSON object");
        p->pos++;
        jp_skip_ws(p);
        JVal *val = jp_parse_val(p);
        if (v->u.obj.len == cap) {
            cap *= 2;
            JMember *nm = (JMember *)realloc(v->u.obj.members, cap * sizeof(JMember));
            if (!nm) fail_msg("out of memory");
            v->u.obj.members = nm;
        }
        v->u.obj.members[v->u.obj.len].key = key;
        v->u.obj.members[v->u.obj.len].val = val;
        v->u.obj.len++;
        jp_skip_ws(p);
        check_cond(p->pos < p->len, "unterminated JSON object");
        if (p->src[p->pos] == ',') {
            p->pos++;
        } else if (p->src[p->pos] == '}') {
            p->pos++;
            return v;
        } else {
            fail_msg("expected ',' or '}' in JSON object");
        }
    }
}

static JVal *jp_parse_int(JParser *p) {
    bool neg = false;
    if (p->src[p->pos] == '-') {
        neg = true;
        p->pos++;
    }
    check_cond(p->pos < p->len && isdigit((unsigned char)p->src[p->pos]), "invalid JSON number");
    if (p->src[p->pos] == '0' && p->pos + 1 < p->len && isdigit((unsigned char)p->src[p->pos + 1])) {
        fail_msg("leading zero in JSON integer");
    }
    uint64_t acc = 0;
    uint64_t lim = neg ? ((uint64_t)INT64_MAX + 1ULL) : (uint64_t)INT64_MAX;
    while (p->pos < p->len && isdigit((unsigned char)p->src[p->pos])) {
        uint64_t d = (uint64_t)(p->src[p->pos++] - '0');
        check_cond(acc <= (lim - d) / 10ULL, "JSON integer overflow");
        acc = acc * 10ULL + d;
    }
    if (p->pos < p->len && (p->src[p->pos] == '.' || p->src[p->pos] == 'e' || p->src[p->pos] == 'E')) {
        fail_msg("floating-point literal forbidden in exact certificate");
    }
    JVal *v = (JVal *)calloc(1, sizeof(JVal));
    if (!v) fail_msg("out of memory");
    v->type = J_INT;
    if (!neg) {
        v->u.i = (int64_t)acc;
    } else if (acc == (uint64_t)INT64_MAX + 1ULL) {
        v->u.i = INT64_MIN;
    } else {
        v->u.i = -(int64_t)acc;
    }
    return v;
}

static JVal *jp_parse_val(JParser *p) {
    jp_skip_ws(p);
    check_cond(p->pos < p->len, "unexpected end of JSON");
    check_cond(p->depth < 64, "JSON nesting too deep");
    p->depth++;
    char c = p->src[p->pos];
    JVal *res = NULL;
    if (c == '{') {
        res = jp_parse_object(p);
    } else if (c == '[') {
        res = jp_parse_array(p);
    } else if (c == '"') {
        res = (JVal *)calloc(1, sizeof(JVal));
        if (!res) fail_msg("out of memory");
        res->type = J_STR;
        res->u.s = jp_parse_string_raw(p);
    } else if (c == '-' || isdigit((unsigned char)c)) {
        res = jp_parse_int(p);
    } else if (p->pos + 4 <= p->len && memcmp(p->src + p->pos, "true", 4) == 0) {
        p->pos += 4;
        res = (JVal *)calloc(1, sizeof(JVal));
        if (!res) fail_msg("out of memory");
        res->type = J_BOOL;
        res->u.b = true;
    } else if (p->pos + 5 <= p->len && memcmp(p->src + p->pos, "false", 5) == 0) {
        p->pos += 5;
        res = (JVal *)calloc(1, sizeof(JVal));
        if (!res) fail_msg("out of memory");
        res->type = J_BOOL;
        res->u.b = false;
    } else if (p->pos + 4 <= p->len && memcmp(p->src + p->pos, "null", 4) == 0) {
        p->pos += 4;
        res = (JVal *)calloc(1, sizeof(JVal));
        if (!res) fail_msg("out of memory");
        res->type = J_NULL;
    } else {
        fail_msg("invalid JSON token");
    }
    p->depth--;
    return res;
}

static JVal *parse_strict_json(const char *src, size_t len) {
    JParser p;
    p.src = src;
    p.len = len;
    p.pos = 0;
    p.depth = 0;
    JVal *root = jp_parse_val(&p);
    jp_skip_ws(&p);
    check_cond(p.pos == p.len, "trailing tokens after JSON document");
    return root;
}

/* JSON accessor helpers with strict key-count enforcement */
static const JVal *obj_req(const JVal *obj, const char *key) {
    check_cond(obj && obj->type == J_OBJ, "expected JSON object");
    for (size_t i = 0; i < obj->u.obj.len; ++i) {
        if (strcmp(obj->u.obj.members[i].key, key) == 0) {
            return obj->u.obj.members[i].val;
        }
    }
    fprintf(stderr, "VERIFICATION_FAILED: missing key '%s'\n", key);
    exit(1);
}

static void obj_check_nkeys(const JVal *obj, size_t n) {
    check_cond(obj && obj->type == J_OBJ && obj->u.obj.len == n, "unexpected JSON object key count");
}

static const JVal *arr_check(const JVal *arr, size_t n) {
    check_cond(arr && arr->type == J_ARR && arr->u.arr.len == n, "unexpected JSON array length");
    return arr;
}

static int64_t req_int(const JVal *v) {
    check_cond(v && v->type == J_INT, "expected strict JSON integer");
    return v->u.i;
}

static const char *req_str(const JVal *v) {
    check_cond(v && v->type == J_STR, "expected JSON string");
    return v->u.s;
}

static Frac req_frac(const JVal *v) {
    obj_check_nkeys(v, 2);
    int64_t num = req_int(obj_req(v, "num"));
    int64_t den = req_int(obj_req(v, "den"));
    check_cond(den > 0, "fraction denominator must be positive");
    check_cond(u64_gcd(i64_abs_u64(num), (uint64_t)den) == 1ULL, "fraction not in lowest terms");
    Frac f;
    f.num = num;
    f.den = den;
    return f;
}

/* ========================================================================= */
/* Lean Source & Pure-Init Axiom-Manifest Audit                              */
/* ========================================================================= */

static bool is_ident_char(char c) {
    return isalnum((unsigned char)c) || c == '_' || c == '\'' || c == '.';
}

static bool is_word_char(char c) {
    return isalnum((unsigned char)c) || c == '_';
}

static char *strip_lean_comments(const char *src, size_t len) {
    char *out = (char *)malloc(len + 1);
    if (!out) fail_msg("out of memory");
    size_t i = 0, w = 0;
    int depth = 0;
    while (i < len) {
        if (depth == 0 && i + 1 < len && src[i] == '-' && src[i + 1] == '-') {
            while (i < len && src[i] != '\n') i++;
        } else if (i + 1 < len && src[i] == '/' && src[i + 1] == '-') {
            depth++;
            i += 2;
        } else if (depth > 0 && i + 1 < len && src[i] == '-' && src[i + 1] == '/') {
            depth--;
            i += 2;
        } else if (depth == 0) {
            out[w++] = src[i++];
        } else {
            if (src[i] == '\n') out[w++] = '\n';
            i++;
        }
    }
    out[w] = '\0';
    return out;
}

static bool contains_word(const char *text, const char *word) {
    size_t wlen = strlen(word);
    const char *p = text;
    while ((p = strstr(p, word)) != NULL) {
        bool left_ok = (p == text) || !is_word_char(p[-1]);
        bool right_ok = !is_word_char(p[wlen]);
        if (left_ok && right_ok) return true;
        p += wlen;
    }
    return false;
}

static bool contains_two_word_phrase(const char *text, const char *w1, const char *w2) {
    size_t l1 = strlen(w1), l2 = strlen(w2);
    const char *p = text;
    while ((p = strstr(p, w1)) != NULL) {
        bool left_ok = (p == text) || !is_word_char(p[-1]);
        const char *q = p + l1;
        if (left_ok && (*q == ' ' || *q == '\t')) {
            while (*q == ' ' || *q == '\t') q++;
            if (strncmp(q, w2, l2) == 0 && !is_word_char(q[l2])) {
                return true;
            }
        }
        p += l1;
    }
    return false;
}

static bool contains_line_prefix_word(const char *text, const char *word) {
    size_t wlen = strlen(word);
    const char *line = text;
    while (*line) {
        const char *p = line;
        while (*p == ' ' || *p == '\t') p++;
        if (strncmp(p, word, wlen) == 0 && !is_word_char(p[wlen])) {
            return true;
        }
        const char *nl = strchr(line, '\n');
        if (!nl) break;
        line = nl + 1;
    }
    return false;
}

static void check_lean_forbidden(const char *clean) {
    check_cond(!contains_word(clean, "sorry"), "forbidden Lean token: sorry");
    check_cond(!contains_word(clean, "admit"), "forbidden Lean token: admit");
    check_cond(!contains_line_prefix_word(clean, "axiom"), "forbidden Lean declaration: axiom");
    check_cond(!contains_word(clean, "native_decide"), "forbidden Lean token: native_decide");
    check_cond(!contains_word(clean, "unsafe"), "forbidden Lean token: unsafe");
    check_cond(!contains_word(clean, "implemented_by"), "forbidden Lean token: implemented_by");
    check_cond(!contains_two_word_phrase(clean, "partial", "def"), "forbidden Lean construct: partial def");
    check_cond(!contains_two_word_phrase(clean, "import", "Mathlib"), "forbidden import: Mathlib");
    check_cond(!contains_two_word_phrase(clean, "import", "Std"), "forbidden import: Std");
    check_cond(!contains_two_word_phrase(clean, "import", "Batteries"), "forbidden import: Batteries");
}

typedef struct {
    char **items;
    size_t len;
    size_t cap;
} StrList;

static void strlist_push(StrList *sl, const char *s) {
    if (sl->len == sl->cap) {
        sl->cap = sl->cap ? sl->cap * 2 : 64;
        char **ni = (char **)realloc(sl->items, sl->cap * sizeof(char *));
        if (!ni) fail_msg("out of memory");
        sl->items = ni;
    }
    size_t n = strlen(s);
    char *copy = (char *)malloc(n + 1);
    if (!copy) fail_msg("out of memory");
    memcpy(copy, s, n + 1);
    sl->items[sl->len++] = copy;
}

static bool strlist_contains(const StrList *sl, const char *s) {
    for (size_t i = 0; i < sl->len; ++i) {
        if (strcmp(sl->items[i], s) == 0) return true;
    }
    return false;
}

static void strlist_free(StrList *sl) {
    for (size_t i = 0; i < sl->len; ++i) free(sl->items[i]);
    free(sl->items);
    sl->items = NULL;
    sl->len = sl->cap = 0;
}

static size_t extract_lean_theorems(const char *clean, StrList *out_all) {
    char ns_stack[16][128];
    size_t ns_depth = 0;
    size_t count = 0;
    const char *line = clean;
    while (*line) {
        const char *nl = strchr(line, '\n');
        size_t llen = nl ? (size_t)(nl - line) : strlen(line);
        const char *p = line;
        const char *end = line + llen;
        while (p < end && (*p == ' ' || *p == '\t' || *p == '\r')) p++;
        if ((size_t)(end - p) > 10 && strncmp(p, "namespace", 9) == 0 && (p[9] == ' ' || p[9] == '\t')) {
            p += 9;
            while (p < end && (*p == ' ' || *p == '\t')) p++;
            size_t k = 0;
            check_cond(ns_depth < 16, "Lean namespace stack overflow");
            while (p < end && is_ident_char(*p) && k + 1 < 128) ns_stack[ns_depth][k++] = *p++;
            ns_stack[ns_depth][k] = '\0';
            if (k > 0) ns_depth++;
        } else if ((size_t)(end - p) > 4 && strncmp(p, "end", 3) == 0 && (p[3] == ' ' || p[3] == '\t')) {
            if (ns_depth > 0) ns_depth--;
        } else if ((size_t)(end - p) > 8 && strncmp(p, "theorem", 7) == 0 && (p[7] == ' ' || p[7] == '\t')) {
            p += 7;
            while (p < end && (*p == ' ' || *p == '\t')) p++;
            char tname[128];
            size_t k = 0;
            while (p < end && (isalnum((unsigned char)*p) || *p == '_' || *p == '\'') && k + 1 < 128) {
                tname[k++] = *p++;
            }
            tname[k] = '\0';
            if (k > 0) {
                char full[512];
                full[0] = '\0';
                for (size_t d = 0; d < ns_depth; ++d) {
                    strncat(full, ns_stack[d], sizeof(full) - strlen(full) - 1);
                    strncat(full, ".", sizeof(full) - strlen(full) - 1);
                }
                strncat(full, tname, sizeof(full) - strlen(full) - 1);
                strlist_push(out_all, full);
                count++;
            }
        }
        if (!nl) break;
        line = nl + 1;
    }
    return count;
}

static int64_t verify_lean_sources(const JVal *meta, const char *lean_dir) {
    check_cond(strcmp(req_str(obj_req(meta, "lean_toolchain")), EXPECTED_TOOLCHAIN) == 0,
               "unexpected lean_toolchain");
    check_cond(req_int(obj_req(meta, "total_axioms")) == 0, "total_axioms must be 0");

    const JVal *lean_sha = obj_req(meta, "lean_sha256");
    obj_check_nkeys(lean_sha, 9);

    char path_buf[1024];
    for (int i = 0; i < 9; ++i) {
        int n = snprintf(path_buf, sizeof(path_buf), "%s/%s", lean_dir, LEAN_TRACKED_FILES[i]);
        check_cond(n > 0 && (size_t)n < sizeof(path_buf), "Lean path too long");
        size_t flen = 0;
        uint8_t *fdata = read_entire_file(path_buf, &flen);
        char actual[65];
        sha256_hex(fdata, flen, actual);
        const char *expected = req_str(obj_req(lean_sha, LEAN_TRACKED_FILES[i]));
        check_cond(strcmp(actual, expected) == 0, "Lean file SHA-256 mismatch");
        free(fdata);
    }

    /* lean-toolchain exact contents */
    snprintf(path_buf, sizeof(path_buf), "%s/lean-toolchain", lean_dir);
    size_t tc_len = 0;
    uint8_t *tc_raw = read_entire_file(path_buf, &tc_len);
    while (tc_len > 0 && isspace((unsigned char)tc_raw[tc_len - 1])) tc_raw[--tc_len] = '\0';
    check_cond(strcmp((const char *)tc_raw, EXPECTED_TOOLCHAIN) == 0, "lean-toolchain content mismatch");
    free(tc_raw);

    /* lake-manifest.json must have packages: [] */
    snprintf(path_buf, sizeof(path_buf), "%s/lake-manifest.json", lean_dir);
    size_t mf_len = 0;
    uint8_t *mf_raw = read_entire_file(path_buf, &mf_len);
    JVal *mf = parse_strict_json((const char *)mf_raw, mf_len);
    const JVal *pkgs = obj_req(mf, "packages");
    arr_check(pkgs, 0);
    j_free(mf);
    free(mf_raw);

    /* Core modules: forbidden tokens + theorem extraction */
    const JVal *mod_counts = obj_req(meta, "module_theorem_counts");
    obj_check_nkeys(mod_counts, 4);

    StrList all_theorems = { NULL, 0, 0 };
    for (int i = 0; i < 4; ++i) {
        snprintf(path_buf, sizeof(path_buf), "%s/%s", lean_dir, LEAN_CORE_MODULES[i]);
        size_t mlen = 0;
        uint8_t *mraw = read_entire_file(path_buf, &mlen);
        char *clean = strip_lean_comments((const char *)mraw, mlen);
        check_lean_forbidden(clean);
        size_t got_cnt = extract_lean_theorems(clean, &all_theorems);
        int64_t exp_cnt = req_int(obj_req(mod_counts, LEAN_CORE_MODULES[i]));
        check_cond(exp_cnt > 0 && (size_t)exp_cnt == got_cnt, "module theorem count mismatch");
        free(clean);
        free(mraw);
    }

    int64_t total_exp = req_int(obj_req(meta, "total_lean_theorems"));
    check_cond((size_t)total_exp == all_theorems.len, "total_lean_theorems mismatch");

    /* VerifyAxioms.lean must print axioms for every extracted theorem */
    snprintf(path_buf, sizeof(path_buf), "%s/VerifyAxioms.lean", lean_dir);
    size_t va_len = 0;
    uint8_t *va_raw = read_entire_file(path_buf, &va_len);
    char *va_clean = strip_lean_comments((const char *)va_raw, va_len);
    check_lean_forbidden(va_clean);

    StrList printed = { NULL, 0, 0 };
    const char *line = va_clean;
    while (*line) {
        const char *nl = strchr(line, '\n');
        size_t llen = nl ? (size_t)(nl - line) : strlen(line);
        const char *p = line;
        const char *end = line + llen;
        while (p < end && (*p == ' ' || *p == '\t' || *p == '\r')) p++;
        if ((size_t)(end - p) > 6 && strncmp(p, "#print", 6) == 0 && (p[6] == ' ' || p[6] == '\t')) {
            p += 6;
            while (p < end && (*p == ' ' || *p == '\t')) p++;
            if ((size_t)(end - p) > 6 && strncmp(p, "axioms", 6) == 0 && (p[6] == ' ' || p[6] == '\t')) {
                p += 6;
                while (p < end && (*p == ' ' || *p == '\t')) p++;
                char name[512];
                size_t k = 0;
                while (p < end && is_ident_char(*p) && k + 1 < sizeof(name)) name[k++] = *p++;
                name[k] = '\0';
                if (k > 0 && !strlist_contains(&printed, name)) {
                    strlist_push(&printed, name);
                }
            }
        }
        if (!nl) break;
        line = nl + 1;
    }

    check_cond(printed.len == all_theorems.len, "VerifyAxioms.lean #print axioms count mismatch");
    for (size_t i = 0; i < all_theorems.len; ++i) {
        check_cond(strlist_contains(&printed, all_theorems.items[i]),
                   "VerifyAxioms.lean missing theorem");
    }

    int64_t total_out = (int64_t)all_theorems.len;
    strlist_free(&printed);
    strlist_free(&all_theorems);
    free(va_clean);
    free(va_raw);
    return total_out;
}

/* ========================================================================= */
/* Section 1: Exact 2D Haar / Walsh-Hadamard & 2x2 Box-Pooling               */
/* ========================================================================= */

typedef struct {
    int64_t energy;
    int64_t ll_energy;
    int64_t lh_energy;
    int64_t hl_energy;
    int64_t hh_energy;
    int64_t box_proj4_energy;
    int64_t box_resid4_energy;
    int64_t proj4_grid[8][8];
} HaarStats;

static HaarStats haar_analyze_8x8(int64_t grid[8][8]) {
    HaarStats st;
    memset(&st, 0, sizeof(st));
    int64_t proj_dot_resid = 0;

    for (int bi = 0; bi < 8; bi += 2) {
        for (int bj = 0; bj < 8; bj += 2) {
            int64_t x00 = grid[bi][bj];
            int64_t x01 = grid[bi][bj + 1];
            int64_t x10 = grid[bi + 1][bj];
            int64_t x11 = grid[bi + 1][bj + 1];

            int64_t be = i64_add_chk(
                i64_add_chk(i64_mul_chk(x00, x00), i64_mul_chk(x01, x01)),
                i64_add_chk(i64_mul_chk(x10, x10), i64_mul_chk(x11, x11)));

            int64_t ll = i64_add_chk(i64_add_chk(x00, x01), i64_add_chk(x10, x11));
            int64_t lh = i64_sub_chk(i64_add_chk(x00, x01), i64_add_chk(x10, x11));
            int64_t hl = i64_sub_chk(i64_add_chk(x00, x10), i64_add_chk(x01, x11));
            int64_t hh = i64_sub_chk(i64_add_chk(x00, x11), i64_add_chk(x01, x10));

            int64_t ll2 = i64_mul_chk(ll, ll);
            int64_t lh2 = i64_mul_chk(lh, lh);
            int64_t hl2 = i64_mul_chk(hl, hl);
            int64_t hh2 = i64_mul_chk(hh, hh);

            check_cond(i64_mul_chk(4, be) == i64_add_chk(i64_add_chk(ll2, lh2), i64_add_chk(hl2, hh2)),
                       "block Parseval mismatch");

            /* Exact inverse reconstruction invHaar4(haar(b)) == 4 * b */
            check_cond(i64_add_chk(i64_add_chk(ll, lh), i64_add_chk(hl, hh)) == i64_mul_chk(4, x00), "invHaar00");
            check_cond(i64_sub_chk(i64_add_chk(ll, lh), i64_add_chk(hl, hh)) == i64_mul_chk(4, x01), "invHaar01");
            check_cond(i64_add_chk(i64_sub_chk(ll, lh), i64_sub_chk(hl, hh)) == i64_mul_chk(4, x10), "invHaar10");
            check_cond(i64_sub_chk(i64_sub_chk(ll, lh), i64_sub_chk(hl, hh)) == i64_mul_chk(4, x11), "invHaar11");

            int64_t p00 = ll, p01 = ll, p10 = ll, p11 = ll;
            int64_t d00 = i64_sub_chk(i64_mul_chk(4, x00), ll);
            int64_t d01 = i64_sub_chk(i64_mul_chk(4, x01), ll);
            int64_t d10 = i64_sub_chk(i64_mul_chk(4, x10), ll);
            int64_t d11 = i64_sub_chk(i64_mul_chk(4, x11), ll);

            /* Idempotence and exact LH/HL/HH annihilation */
            check_cond((p00 + p01) + (p10 + p11) == i64_mul_chk(4, ll), "boxProj4 idempotence");
            check_cond((p00 + p01) - (p10 + p11) == 0, "boxProj4 LH nonzero");
            check_cond((p00 + p10) - (p01 + p11) == 0, "boxProj4 HL nonzero");
            check_cond((p00 + p11) - (p01 + p10) == 0, "boxProj4 HH nonzero");

            int64_t pe = i64_mul_chk(4, ll2);
            int64_t re = i64_add_chk(
                i64_add_chk(i64_mul_chk(d00, d00), i64_mul_chk(d01, d01)),
                i64_add_chk(i64_mul_chk(d10, d10), i64_mul_chk(d11, d11)));
            int64_t dot = i64_add_chk(
                i64_add_chk(i64_mul_chk(p00, d00), i64_mul_chk(p01, d01)),
                i64_add_chk(i64_mul_chk(p10, d10), i64_mul_chk(p11, d11)));

            check_cond(dot == 0, "boxProj4 and boxResid4 not orthogonal");
            check_cond(i64_mul_chk(16, be) == i64_add_chk(pe, re), "block Pythagorean mismatch");
            check_cond(re == i64_mul_chk(4, i64_add_chk(i64_add_chk(lh2, hl2), hh2)),
                       "boxResid4 high-freq mismatch");

            st.proj4_grid[bi][bj] = p00;
            st.proj4_grid[bi][bj + 1] = p01;
            st.proj4_grid[bi + 1][bj] = p10;
            st.proj4_grid[bi + 1][bj + 1] = p11;

            st.energy = i64_add_chk(st.energy, be);
            st.ll_energy = i64_add_chk(st.ll_energy, ll2);
            st.lh_energy = i64_add_chk(st.lh_energy, lh2);
            st.hl_energy = i64_add_chk(st.hl_energy, hl2);
            st.hh_energy = i64_add_chk(st.hh_energy, hh2);
            st.box_proj4_energy = i64_add_chk(st.box_proj4_energy, pe);
            st.box_resid4_energy = i64_add_chk(st.box_resid4_energy, re);
            proj_dot_resid = i64_add_chk(proj_dot_resid, dot);
        }
    }

    check_cond(i64_mul_chk(4, st.energy) ==
               i64_add_chk(i64_add_chk(st.ll_energy, st.lh_energy),
                           i64_add_chk(st.hl_energy, st.hh_energy)),
               "grid Parseval mismatch");
    check_cond(i64_mul_chk(16, st.energy) == i64_add_chk(st.box_proj4_energy, st.box_resid4_energy),
               "grid Pythagorean mismatch");
    check_cond(proj_dot_resid == 0, "grid orthogonality mismatch");
    return st;
}

static int verify_haar_section(const JVal *patches) {
    arr_check(patches, 6);
    int64_t grids[6][8][8];
    int64_t projs[6][8][8];

    for (int idx = 0; idx < 6; ++idx) {
        const JVal *d = patches->u.arr.items[idx];
        obj_check_nkeys(d, 11);
        const char *name = req_str(obj_req(d, "name"));
        check_cond(strcmp(name, EXPECTED_PATCH_NAMES[idx]) == 0, "unexpected Haar patch name");
        const JVal *rg = arr_check(obj_req(d, "grid"), 8);
        for (int r = 0; r < 8; ++r) {
            const JVal *row = arr_check(rg->u.arr.items[r], 8);
            for (int c = 0; c < 8; ++c) {
                grids[idx][r][c] = req_int(row->u.arr.items[c]);
            }
        }
        HaarStats st = haar_analyze_8x8(grids[idx]);
        check_cond(req_int(obj_req(d, "energy")) == st.energy, "haar energy mismatch");
        check_cond(req_int(obj_req(d, "ll_energy")) == st.ll_energy, "haar ll_energy mismatch");
        check_cond(req_int(obj_req(d, "lh_energy")) == st.lh_energy, "haar lh_energy mismatch");
        check_cond(req_int(obj_req(d, "hl_energy")) == st.hl_energy, "haar hl_energy mismatch");
        check_cond(req_int(obj_req(d, "hh_energy")) == st.hh_energy, "haar hh_energy mismatch");
        check_cond(req_int(obj_req(d, "box_proj4_energy")) == st.box_proj4_energy, "haar proj4 mismatch");
        check_cond(req_int(obj_req(d, "box_resid4_energy")) == st.box_resid4_energy, "haar resid4 mismatch");

        Frac surv = req_frac(obj_req(d, "survival_ratio"));
        Frac att = req_frac(obj_req(d, "attenuation_ratio"));
        Frac exp_surv = (st.energy > 0) ? frac_make(st.box_proj4_energy, i64_mul_chk(16, st.energy))
                                        : frac_make(1, 1);
        Frac exp_att = (st.energy > 0) ? frac_make(st.box_resid4_energy, i64_mul_chk(16, st.energy))
                                       : frac_make(0, 1);
        check_cond(frac_eq(surv, exp_surv), "haar survival_ratio mismatch");
        check_cond(frac_eq(att, exp_att), "haar attenuation_ratio mismatch");
        check_cond(frac_eq(frac_add(surv, att), frac_make(1, 1)), "survival + attenuation != 1");

        if (idx == 0) {
            check_cond(st.energy > 0 && st.box_proj4_energy == 0 && st.hh_energy == 4 * st.energy &&
                       frac_eq(att, frac_make(1, 1)), "nyquist check failed");
        } else if (idx == 1) {
            check_cond(st.energy > 0 && st.box_proj4_energy == 0 && st.lh_energy == 4 * st.energy,
                       "LH check failed");
        } else if (idx == 2) {
            check_cond(st.energy > 0 && st.box_proj4_energy == 0 && st.hl_energy == 4 * st.energy,
                       "HL check failed");
        } else if (idx == 3) {
            check_cond(st.energy > 0 && st.box_resid4_energy == 0 &&
                       frac_eq(surv, frac_make(1, 1)) && frac_eq(att, frac_make(0, 1)),
                       "OCR stroke check failed");
        } else if (idx == 5) {
            check_cond(st.ll_energy > 0 && st.lh_energy > 0 && st.hl_energy > 0 && st.hh_energy > 0,
                       "mixed patch subbands check failed");
            check_cond(frac_cmp(frac_make(0, 1), surv) < 0 && frac_cmp(surv, frac_make(1, 1)) < 0,
                       "mixed patch survival range failed");
        }
        memcpy(projs[idx], st.proj4_grid, sizeof(projs[idx]));
    }

    /* Superposition recovery: idx 4 == idx 3 + idx 0, and box2x2(idx 4) == box2x2(idx 3) */
    for (int r = 0; r < 8; ++r) {
        for (int c = 0; c < 8; ++c) {
            check_cond(grids[4][r][c] == i64_add_chk(grids[3][r][c], grids[0][r][c]),
                       "superposition grid != OCR + Nyquist");
            check_cond(projs[4][r][c] == projs[3][r][c],
                       "box2x2 failed to recover OCR from OCR + Nyquist");
        }
    }
    return 6;
}

/* ========================================================================= */
/* Section 2: Exact Rational Pythagorean Spectral Phase Obstruction          */
/* ========================================================================= */

static int verify_spectral_phase_section(const JVal *d) {
    obj_check_nkeys(d, 8);
    const JVal *raw_spec = arr_check(obj_req(d, "base_spectrum"), 6);
    const JVal *raw_w = arr_check(obj_req(d, "radial_weights"), 6);

    int64_t spec[6][2], weights[6], powers[6];
    int64_t tot_p = 0, w_tot_p = 0;
    for (int k = 0; k < 6; ++k) {
        const JVal *b = arr_check(raw_spec->u.arr.items[k], 2);
        spec[k][0] = req_int(b->u.arr.items[0]);
        spec[k][1] = req_int(b->u.arr.items[1]);
        weights[k] = req_int(raw_w->u.arr.items[k]);
        check_cond(weights[k] > 0, "radial weight must be positive");
        powers[k] = i64_add_chk(i64_mul_chk(spec[k][0], spec[k][0]),
                                i64_mul_chk(spec[k][1], spec[k][1]));
        check_cond(powers[k] > 0, "base spectrum bin must be nonzero");
        tot_p = i64_add_chk(tot_p, powers[k]);
        w_tot_p = i64_add_chk(w_tot_p, i64_mul_chk(weights[k], powers[k]));
    }
    check_cond(req_int(obj_req(d, "total_power")) == tot_p, "total_power mismatch");
    check_cond(req_int(obj_req(d, "weighted_radial_power")) == w_tot_p, "weighted_radial_power mismatch");

    const JVal *urots = arr_check(obj_req(d, "uniform_rotations"), 5);
    bool saw_90 = false;
    for (int idx = 0; idx < 5; ++idx) {
        const JVal *rd = urots->u.arr.items[idx];
        obj_check_nkeys(rd, 9);
        int64_t p = req_int(obj_req(rd, "p"));
        int64_t q = req_int(obj_req(rd, "q"));
        int64_t D = req_int(obj_req(rd, "D"));
        int64_t C = req_int(obj_req(rd, "C"));
        int64_t S = req_int(obj_req(rd, "S"));
        check_cond(p != 0 && q != 0, "p and q must be nonzero");
        check_cond(D == i64_add_chk(i64_mul_chk(q, q), i64_mul_chk(p, p)), "D mismatch");
        check_cond(C == i64_sub_chk(i64_mul_chk(q, q), i64_mul_chk(p, p)), "C mismatch");
        check_cond(S == i64_mul_chk(2, i64_mul_chk(p, q)), "S mismatch");
        check_cond(i64_add_chk(i64_mul_chk(C, C), i64_mul_chk(S, S)) == i64_mul_chk(D, D),
                   "Pythagorean circle failed");

        const JVal *rbins = arr_check(obj_req(rd, "rotated_bins"), 6);
        const JVal *dbins = arr_check(obj_req(rd, "bin_chordal_dist_sq"), 6);
        int64_t w_rot_p = 0, tot_dist = 0;
        int64_t D2 = i64_mul_chk(D, D);

        for (int k = 0; k < 6; ++k) {
            const JVal *rb = arr_check(rbins->u.arr.items[k], 2);
            int64_t yr = req_int(rb->u.arr.items[0]);
            int64_t yi = req_int(rb->u.arr.items[1]);
            int64_t xr = spec[k][0], xi = spec[k][1];
            check_cond(yr == i64_sub_chk(i64_mul_chk(C, xr), i64_mul_chk(S, xi)), "yr mismatch");
            check_cond(yi == i64_add_chk(i64_mul_chk(S, xr), i64_mul_chk(C, xi)), "yi mismatch");

            int64_t ypwr = i64_add_chk(i64_mul_chk(yr, yr), i64_mul_chk(yi, yi));
            check_cond(ypwr == i64_mul_chk(D2, powers[k]), "per-bin power invariance failed");
            w_rot_p = i64_add_chk(w_rot_p, i64_mul_chk(weights[k], ypwr));

            int64_t dr = i64_sub_chk(yr, i64_mul_chk(D, xr));
            int64_t di = i64_sub_chk(yi, i64_mul_chk(D, xi));
            int64_t dist = i64_add_chk(i64_mul_chk(dr, dr), i64_mul_chk(di, di));
            check_cond(req_int(dbins->u.arr.items[k]) == dist, "bin_chordal_dist_sq mismatch");
            check_cond(dist == i64_mul_chk(i64_mul_chk(4, i64_mul_chk(p, p)), i64_mul_chk(D, powers[k])),
                       "chordal algebraic formula mismatch");
            check_cond(dist == i64_mul_chk(i64_mul_chk(2, D), i64_mul_chk(i64_sub_chk(D, C), powers[k])),
                       "chordal cosine formula mismatch");
            check_cond(dist > 0 && dist <= i64_mul_chk(4, i64_mul_chk(D2, powers[k])),
                       "chordal range violated");
            tot_dist = i64_add_chk(tot_dist, dist);
            if (p == q) {
                check_cond(i64_add_chk(i64_mul_chk(yr, xr), i64_mul_chk(yi, xi)) == 0,
                           "90-deg orthogonality failed");
                check_cond(dist == i64_mul_chk(2, i64_mul_chk(D2, powers[k])),
                           "90-deg chordal != 2*|X|^2");
                saw_90 = true;
            }
        }
        check_cond(w_rot_p == i64_mul_chk(D2, w_tot_p), "weighted radial power failed");
        check_cond(req_int(obj_req(rd, "total_chordal_dist_sq")) == tot_dist, "total_chordal mismatch");
        Frac drat = req_frac(obj_req(rd, "divergence_ratio"));
        check_cond(frac_eq(drat, frac_make(tot_dist, i64_mul_chk(D2, tot_p))), "divergence_ratio mismatch");
        check_cond(frac_eq(drat, frac_make(i64_mul_chk(4, i64_mul_chk(p, p)), D)),
                   "divergence_ratio closed-form mismatch");
    }
    check_cond(saw_90, "missing 90-deg orthogonality witness");

    /* Exact theta = pi phase inversion */
    const JVal *pinv = obj_req(d, "phase_invert");
    obj_check_nkeys(pinv, 4);
    const JVal *inv_rb = arr_check(obj_req(pinv, "rotated_bins"), 6);
    const JVal *inv_db = arr_check(obj_req(pinv, "bin_chordal_dist_sq"), 6);
    int64_t inv_w = 0, inv_tot = 0;
    for (int k = 0; k < 6; ++k) {
        const JVal *rb = arr_check(inv_rb->u.arr.items[k], 2);
        int64_t yr = req_int(rb->u.arr.items[0]);
        int64_t yi = req_int(rb->u.arr.items[1]);
        check_cond(yr == -spec[k][0] && yi == -spec[k][1], "phase_invert bin != -x");
        int64_t yp = i64_add_chk(i64_mul_chk(yr, yr), i64_mul_chk(yi, yi));
        check_cond(yp == powers[k], "phase_invert power changed");
        inv_w = i64_add_chk(inv_w, i64_mul_chk(weights[k], yp));
        int64_t dr = i64_sub_chk(yr, spec[k][0]);
        int64_t di = i64_sub_chk(yi, spec[k][1]);
        int64_t dist = i64_add_chk(i64_mul_chk(dr, dr), i64_mul_chk(di, di));
        check_cond(req_int(inv_db->u.arr.items[k]) == dist && dist == i64_mul_chk(4, powers[k]),
                   "phase_invert chordal != 4*|X|^2");
        inv_tot = i64_add_chk(inv_tot, dist);
    }
    check_cond(inv_w == w_tot_p, "phase_invert weighted radial power changed");
    check_cond(req_int(obj_req(pinv, "total_chordal_dist_sq")) == inv_tot &&
               inv_tot == i64_mul_chk(4, tot_p), "phase_invert total_chordal mismatch");
    check_cond(frac_eq(req_frac(obj_req(pinv, "divergence_ratio")), frac_make(4, 1)),
               "phase_invert divergence_ratio != 4");

    /* Heterogeneous per-bin rotations */
    const JVal *hlist = arr_check(obj_req(d, "heterogeneous_rotations"), 6);
    int64_t h_rot_sum = 0, h_orig_sum = 0;
    for (int k = 0; k < 6; ++k) {
        const JVal *hd = hlist->u.arr.items[k];
        obj_check_nkeys(hd, 7);
        int64_t p = req_int(obj_req(hd, "p"));
        int64_t q = req_int(obj_req(hd, "q"));
        int64_t w = req_int(obj_req(hd, "weight"));
        const JVal *xl = arr_check(obj_req(hd, "x"), 2);
        const JVal *yl = arr_check(obj_req(hd, "y"), 2);
        int64_t xr = req_int(xl->u.arr.items[0]), xi = req_int(xl->u.arr.items[1]);
        int64_t yr = req_int(yl->u.arr.items[0]), yi = req_int(yl->u.arr.items[1]);
        check_cond(xr == spec[k][0] && xi == spec[k][1] && w == weights[k], "hetero bin mismatch");
        int64_t D = i64_add_chk(i64_mul_chk(q, q), i64_mul_chk(p, p));
        int64_t C = i64_sub_chk(i64_mul_chk(q, q), i64_mul_chk(p, p));
        int64_t S = i64_mul_chk(2, i64_mul_chk(p, q));
        check_cond(req_int(obj_req(hd, "D")) == D, "hetero D mismatch");
        check_cond(yr == i64_sub_chk(i64_mul_chk(C, xr), i64_mul_chk(S, xi)) &&
                   yi == i64_add_chk(i64_mul_chk(S, xr), i64_mul_chk(C, xi)), "hetero y mismatch");
        int64_t yp = i64_add_chk(i64_mul_chk(yr, yr), i64_mul_chk(yi, yi));
        int64_t D2 = i64_mul_chk(D, D);
        check_cond(yp == i64_mul_chk(D2, powers[k]), "hetero power invariance failed");
        int64_t dr = i64_sub_chk(yr, i64_mul_chk(D, xr));
        int64_t di = i64_sub_chk(yi, i64_mul_chk(D, xi));
        int64_t dist = i64_add_chk(i64_mul_chk(dr, dr), i64_mul_chk(di, di));
        check_cond(req_int(obj_req(hd, "chordal_dist_sq")) == dist &&
                   dist == i64_mul_chk(i64_mul_chk(4, i64_mul_chk(p, p)), i64_mul_chk(D, powers[k])),
                   "hetero chordal mismatch");
        h_rot_sum = i64_add_chk(h_rot_sum, i64_mul_chk(w, yp));
        h_orig_sum = i64_add_chk(h_orig_sum, i64_mul_chk(w, i64_mul_chk(D2, powers[k])));
    }
    check_cond(h_rot_sum == h_orig_sum, "heterogeneous radial power sum mismatch");

    /* Rotation composition closure */
    const JVal *comp = obj_req(d, "rotation_composition");
    obj_check_nkeys(comp, 9);
    int64_t p1 = req_int(obj_req(comp, "p1")), q1 = req_int(obj_req(comp, "q1"));
    int64_t p2 = req_int(obj_req(comp, "p2")), q2 = req_int(obj_req(comp, "q2"));
    int64_t p3 = req_int(obj_req(comp, "p3")), q3 = req_int(obj_req(comp, "q3"));
    check_cond(p3 == i64_add_chk(i64_mul_chk(p1, q2), i64_mul_chk(q1, p2)) &&
               q3 == i64_sub_chk(i64_mul_chk(q1, q2), i64_mul_chk(p1, p2)),
               "tangent addition law mismatch");
    const JVal *cx = arr_check(obj_req(comp, "x"), 2);
    const JVal *cyc = arr_check(obj_req(comp, "y_composed"), 2);
    const JVal *cyd = arr_check(obj_req(comp, "y_direct"), 2);
    int64_t xr = req_int(cx->u.arr.items[0]), xi = req_int(cx->u.arr.items[1]);
    int64_t yc0 = req_int(cyc->u.arr.items[0]), yc1 = req_int(cyc->u.arr.items[1]);
    int64_t yd0 = req_int(cyd->u.arr.items[0]), yd1 = req_int(cyd->u.arr.items[1]);

    int64_t c1 = q1 * q1 - p1 * p1, s1 = 2 * p1 * q1;
    int64_t c2 = q2 * q2 - p2 * p2, s2 = 2 * p2 * q2;
    int64_t c3 = q3 * q3 - p3 * p3, s3 = 2 * p3 * q3;
    int64_t y1r = c1 * xr - s1 * xi, y1i = s1 * xr + c1 * xi;
    int64_t y2r = c2 * y1r - s2 * y1i, y2i = s2 * y1r + c2 * y1i;
    int64_t ydr = c3 * xr - s3 * xi, ydi = s3 * xr + c3 * xi;
    check_cond(yc0 == y2r && yc1 == y2i && yd0 == ydr && yd1 == ydi && yc0 == yd0 && yc1 == yd1,
               "rotation composition mismatch");
    return 13;
}

/* ========================================================================= */
/* Section 3: Low-Pass Survival & Exact 64-Bin 2D DFT over Z[sqrt(2)][i]     */
/* ========================================================================= */

static void make_quad_8x8(int64_t a, int64_t b, int64_t out[8][8]) {
    int64_t row[8] = { a, a, b, b, -a, -a, -b, -b };
    for (int r = 0; r < 8; ++r) {
        for (int c = 0; c < 8; ++c) out[r][c] = row[c];
    }
}

static void qz2_mul(const int64_t a[4], const int64_t b[4], int64_t out[4]) {
    int64_t ar0 = a[0], ar1 = a[1], ai0 = a[2], ai1 = a[3];
    int64_t br0 = b[0], br1 = b[1], bi0 = b[2], bi1 = b[3];
    out[0] = (ar0 * br0 + 2 * ar1 * br1) - (ai0 * bi0 + 2 * ai1 * bi1);
    out[1] = (ar0 * br1 + ar1 * br0) - (ai0 * bi1 + ai1 * bi0);
    out[2] = (ar0 * bi0 + 2 * ar1 * bi1) + (ai0 * br0 + 2 * ai1 * br1);
    out[3] = (ar0 * bi1 + ar1 * bi0) + (ai0 * br1 + ai1 * br0);
}

static void dft2d_8x8_power_zsqrt2(int64_t grid[8][8], int64_t powers[8][8][2], int64_t tot[2]) {
    int64_t row_dft[8][8][4];
    for (int r = 0; r < 8; ++r) {
        for (int v = 0; v < 8; ++v) {
            int64_t s0 = 0, s1 = 0, t0 = 0, t1 = 0;
            for (int c = 0; c < 8; ++c) {
                int64_t val = grid[r][c];
                if (val != 0) {
                    const int64_t *w = TWIDDLE8_X2[(v * c) & 7];
                    s0 += val * w[0];
                    s1 += val * w[1];
                    t0 += val * w[2];
                    t1 += val * w[3];
                }
            }
            row_dft[r][v][0] = s0; row_dft[r][v][1] = s1;
            row_dft[r][v][2] = t0; row_dft[r][v][3] = t1;
        }
    }
    tot[0] = 0;
    tot[1] = 0;
    for (int u = 0; u < 8; ++u) {
        for (int v = 0; v < 8; ++v) {
            int64_t s[4] = { 0, 0, 0, 0 };
            for (int r = 0; r < 8; ++r) {
                int64_t prod[4];
                qz2_mul(row_dft[r][v], TWIDDLE8_X2[(u * r) & 7], prod);
                for (int m = 0; m < 4; ++m) s[m] += prod[m];
            }
            int64_t p0 = i64_add_chk(
                i64_add_chk(i64_mul_chk(s[0], s[0]), i64_mul_chk(2, i64_mul_chk(s[1], s[1]))),
                i64_add_chk(i64_mul_chk(s[2], s[2]), i64_mul_chk(2, i64_mul_chk(s[3], s[3]))));
            int64_t p1 = i64_add_chk(
                i64_mul_chk(2, i64_mul_chk(s[0], s[1])),
                i64_mul_chk(2, i64_mul_chk(s[2], s[3])));
            powers[u][v][0] = p0;
            powers[u][v][1] = p1;
            tot[0] = i64_add_chk(tot[0], p0);
            tot[1] = i64_add_chk(tot[1], p1);
        }
    }
}

static int verify_lowpass_survival_section(const JVal *d) {
    obj_check_nkeys(d, 7);
    const JVal *ab = arr_check(obj_req(d, "ab"), 2);
    int64_t a = req_int(ab->u.arr.items[0]);
    int64_t b = req_int(ab->u.arr.items[1]);
    int64_t ab2 = i64_add_chk(i64_mul_chk(a, a), i64_mul_chk(b, b));
    check_cond(ab2 > 0, "lowpass_survival (a, b) must be nonzero");

    int64_t base_grid[8][8];
    make_quad_8x8(a, b, base_grid);
    HaarStats base_h = haar_analyze_8x8(base_grid);
    check_cond(req_int(obj_req(d, "base_energy")) == base_h.energy && base_h.energy == 32 * ab2,
               "lowpass base_energy mismatch");
    int64_t base_hf = base_h.lh_energy + base_h.hl_energy + base_h.hh_energy;
    check_cond(req_int(obj_req(d, "base_high_freq_energy")) == 0 && base_hf == 0,
               "lowpass base high-freq energy nonzero");

    int64_t base_dft_p[8][8][2], base_dft_tot[2];
    dft2d_8x8_power_zsqrt2(base_grid, base_dft_p, base_dft_tot);
    check_cond(base_dft_tot[0] == i64_mul_chk(1024, base_h.energy) && base_dft_tot[1] == 0,
               "base 64-bin 2D DFT Parseval mismatch");

    const JVal *raw_bp = arr_check(obj_req(d, "base_dft64_powers"), 8);
    for (int u = 0; u < 8; ++u) {
        const JVal *row = arr_check(raw_bp->u.arr.items[u], 8);
        for (int v = 0; v < 8; ++v) {
            const JVal *pair = arr_check(row->u.arr.items[v], 2);
            check_cond(req_int(pair->u.arr.items[0]) == base_dft_p[u][v][0] &&
                       req_int(pair->u.arr.items[1]) == base_dft_p[u][v][1],
                       "base_dft64_powers mismatch");
        }
    }
    const JVal *raw_btot = arr_check(obj_req(d, "base_dft64_total_power"), 2);
    check_cond(req_int(raw_btot->u.arr.items[0]) == base_dft_tot[0] &&
               req_int(raw_btot->u.arr.items[1]) == base_dft_tot[1],
               "base_dft64_total_power mismatch");

    const JVal *rots = arr_check(obj_req(d, "rotations"), 5);
    for (int idx = 0; idx < 5; ++idx) {
        const JVal *rd = rots->u.arr.items[idx];
        obj_check_nkeys(rd, 9);
        int64_t p = req_int(obj_req(rd, "p"));
        int64_t q = req_int(obj_req(rd, "q"));
        int64_t D = i64_add_chk(i64_mul_chk(q, q), i64_mul_chk(p, p));
        int64_t C = i64_sub_chk(i64_mul_chk(q, q), i64_mul_chk(p, p));
        int64_t S = i64_mul_chk(2, i64_mul_chk(p, q));
        check_cond(req_int(obj_req(rd, "D")) == D && p != 0, "surv D mismatch");
        const JVal *yab = arr_check(obj_req(rd, "y_ab"), 2);
        int64_t ya = req_int(yab->u.arr.items[0]), yb = req_int(yab->u.arr.items[1]);
        check_cond(ya == i64_sub_chk(i64_mul_chk(C, a), i64_mul_chk(S, b)) &&
                   yb == i64_add_chk(i64_mul_chk(S, a), i64_mul_chk(C, b)),
                   "surv y_ab mismatch");

        int64_t y_grid[8][8], delta_grid[8][8];
        make_quad_8x8(ya, yb, y_grid);
        for (int r = 0; r < 8; ++r) {
            for (int c = 0; c < 8; ++c) {
                delta_grid[r][c] = i64_sub_chk(y_grid[r][c], i64_mul_chk(D, base_grid[r][c]));
            }
        }
        HaarStats dx = haar_analyze_8x8(delta_grid);
        int64_t dx_hf = dx.lh_energy + dx.hl_energy + dx.hh_energy;
        int64_t exp_de = i64_mul_chk(i64_mul_chk(128, i64_mul_chk(p, p)), i64_mul_chk(D, ab2));
        check_cond(req_int(obj_req(rd, "delta_energy")) == dx.energy && dx.energy == exp_de,
                   "surv delta_energy mismatch");
        check_cond(req_int(obj_req(rd, "delta_high_freq_energy")) == 0 && dx_hf == 0,
                   "surv delta_hf nonzero");
        check_cond(req_int(obj_req(rd, "delta_box_proj4_energy")) == dx.box_proj4_energy &&
                   dx.box_proj4_energy == i64_mul_chk(16, exp_de),
                   "surv box2x2 failed 100% pass");
        check_cond(req_int(obj_req(rd, "delta_box_resid4_energy")) == 0 && dx.box_resid4_energy == 0,
                   "surv box2x2 residual nonzero");

        int64_t y_dft_p[8][8][2], y_dft_tot[2];
        dft2d_8x8_power_zsqrt2(y_grid, y_dft_p, y_dft_tot);
        int64_t D2 = i64_mul_chk(D, D);
        for (int u = 0; u < 8; ++u) {
            for (int v = 0; v < 8; ++v) {
                check_cond(y_dft_p[u][v][0] == i64_mul_chk(D2, base_dft_p[u][v][0]) &&
                           y_dft_p[u][v][1] == i64_mul_chk(D2, base_dft_p[u][v][1]),
                           "surv 64-bin 2D DFT bin power not invariant");
            }
        }
        const JVal *ytot = arr_check(obj_req(rd, "dft64_total_power"), 2);
        check_cond(req_int(ytot->u.arr.items[0]) == y_dft_tot[0] &&
                   req_int(ytot->u.arr.items[1]) == y_dft_tot[1],
                   "surv dft64_total_power mismatch");
    }

    const JVal *pinv = obj_req(d, "phase_invert");
    obj_check_nkeys(pinv, 6);
    const JVal *pyab = arr_check(obj_req(pinv, "y_ab"), 2);
    check_cond(req_int(pyab->u.arr.items[0]) == -a && req_int(pyab->u.arr.items[1]) == -b,
               "surv phase_invert y_ab mismatch");
    int64_t inv_grid[8][8], inv_delta[8][8];
    make_quad_8x8(-a, -b, inv_grid);
    for (int r = 0; r < 8; ++r) {
        for (int c = 0; c < 8; ++c) inv_delta[r][c] = inv_grid[r][c] - base_grid[r][c];
    }
    HaarStats ih = haar_analyze_8x8(inv_delta);
    int64_t ih_hf = ih.lh_energy + ih.hl_energy + ih.hh_energy;
    check_cond(req_int(obj_req(pinv, "delta_energy")) == ih.energy && ih.energy == 4 * base_h.energy,
               "surv pinv delta_energy mismatch");
    check_cond(req_int(obj_req(pinv, "delta_high_freq_energy")) == 0 && ih_hf == 0,
               "surv pinv hf nonzero");
    check_cond(req_int(obj_req(pinv, "delta_box_proj4_energy")) == ih.box_proj4_energy &&
               ih.box_proj4_energy == i64_mul_chk(16, ih.energy),
               "surv pinv proj4 mismatch");
    check_cond(req_int(obj_req(pinv, "delta_box_resid4_energy")) == 0 && ih.box_resid4_energy == 0,
               "surv pinv resid4 nonzero");
    int64_t inv_dft_p[8][8][2], inv_dft_tot[2];
    dft2d_8x8_power_zsqrt2(inv_grid, inv_dft_p, inv_dft_tot);
    for (int u = 0; u < 8; ++u) {
        for (int v = 0; v < 8; ++v) {
            check_cond(inv_dft_p[u][v][0] == base_dft_p[u][v][0] &&
                       inv_dft_p[u][v][1] == base_dft_p[u][v][1],
                       "surv pinv 64-bin DFT changed");
        }
    }
    const JVal *itot = arr_check(obj_req(pinv, "dft64_total_power"), 2);
    check_cond(req_int(itot->u.arr.items[0]) == inv_dft_tot[0] &&
               req_int(itot->u.arr.items[1]) == inv_dft_tot[1],
               "surv pinv dft64_total_power mismatch");
    return 6;
}

/* ========================================================================= */
/* Section 4: Exact Lipschitz Control-Plane & Rank-1 Blowup                  */
/* ========================================================================= */

static int verify_lipschitz_section(const JVal *d) {
    obj_check_nkeys(d, 9);
    const JVal *raw_a = arr_check(obj_req(d, "a_int"), 4);
    int64_t a_int[4][4];
    int64_t frob_num = 0;
    for (int i = 0; i < 4; ++i) {
        const JVal *row = arr_check(raw_a->u.arr.items[i], 4);
        for (int j = 0; j < 4; ++j) {
            a_int[i][j] = req_int(row->u.arr.items[j]);
            frob_num = i64_add_chk(frob_num, i64_mul_chk(a_int[i][j], a_int[i][j]));
        }
    }
    int64_t a_den = req_int(obj_req(d, "a_den"));
    check_cond(a_den > 0, "a_den must be positive");
    Frac frob_sq = frac_make(frob_num, i64_mul_chk(a_den, a_den));
    check_cond(frac_eq(req_frac(obj_req(d, "a_frob_sq")), frob_sq), "a_frob_sq mismatch");
    Frac L = req_frac(obj_req(d, "L"));
    Frac gamma = req_frac(obj_req(d, "gamma"));
    int64_t R = req_int(obj_req(d, "R"));
    check_cond(L.num > 0 && gamma.num > 0 && R > 0, "L, gamma, R must be positive");
    check_cond(frac_cmp(frob_sq, frac_mul(L, L)) <= 0, "Frobenius norm exceeds L");

    const JVal *steps = arr_check(obj_req(d, "steps"), 4);
    Frac prev_out[4];
    Frac h0_nsq = frac_make(0, 1);
    Frac mult_factor = frac_add(frac_make(1, 1), frac_mul(gamma, L));
    Frac mult_sq = frac_mul(mult_factor, mult_factor);
    Frac env_sq = frac_make(1, 1);
    Frac R2 = frac_make(i64_mul_chk(R, R), 1);

    for (int idx = 0; idx < 4; ++idx) {
        const JVal *sd = steps->u.arr.items[idx];
        obj_check_nkeys(sd, 8);
        check_cond(req_int(obj_req(sd, "step")) == idx, "step index mismatch");
        const JVal *jh = arr_check(obj_req(sd, "h_in"), 4);
        const JVal *ju = arr_check(obj_req(sd, "u_raw"), 4);
        const JVal *jv = arr_check(obj_req(sd, "v_proj"), 4);
        const JVal *jo = arr_check(obj_req(sd, "h_out"), 4);

        Frac h_in[4], u_raw[4], v_proj[4], h_out[4];
        for (int i = 0; i < 4; ++i) {
            h_in[i] = req_frac(jh->u.arr.items[i]);
            u_raw[i] = req_frac(ju->u.arr.items[i]);
            v_proj[i] = req_frac(jv->u.arr.items[i]);
            h_out[i] = req_frac(jo->u.arr.items[i]);
            if (idx > 0) check_cond(frac_eq(h_in[i], prev_out[i]), "trajectory discontinuity");
        }

        for (int i = 0; i < 4; ++i) {
            Frac acc = frac_make(0, 1);
            for (int j = 0; j < 4; ++j) {
                acc = frac_add(acc, frac_mul(frac_make(a_int[i][j], a_den), h_in[j]));
            }
            check_cond(frac_eq(u_raw[i], acc), "u_raw != A * h_in");
        }

        Frac h_nsq = frac_make(0, 1), u_nsq = frac_make(0, 1);
        Frac v_nsq = frac_make(0, 1), o_nsq = frac_make(0, 1);
        for (int i = 0; i < 4; ++i) {
            h_nsq = frac_add(h_nsq, frac_mul(h_in[i], h_in[i]));
            u_nsq = frac_add(u_nsq, frac_mul(u_raw[i], u_raw[i]));
            v_nsq = frac_add(v_nsq, frac_mul(v_proj[i], v_proj[i]));
            o_nsq = frac_add(o_nsq, frac_mul(h_out[i], h_out[i]));
        }
        if (idx == 0) h0_nsq = h_nsq;

        check_cond(frac_eq(req_frac(obj_req(sd, "h_in_norm_sq")), h_nsq), "h_in_norm_sq mismatch");
        check_cond(frac_eq(req_frac(obj_req(sd, "v_proj_norm_sq")), v_nsq), "v_proj_norm_sq mismatch");
        check_cond(frac_eq(req_frac(obj_req(sd, "h_out_norm_sq")), o_nsq), "h_out_norm_sq mismatch");

        check_cond(frac_cmp(u_nsq, frac_mul(frob_sq, h_nsq)) <= 0, "Frobenius bound violated");
        check_cond(frac_cmp(v_nsq, u_nsq) <= 0, "radial contraction violated");
        check_cond(frac_cmp(v_nsq, R2) <= 0, "radial cap violated");
        if (frac_cmp(u_nsq, R2) <= 0) {
            for (int i = 0; i < 4; ++i) check_cond(frac_eq(v_proj[i], u_raw[i]), "interior projection != id");
        }
        for (int i = 0; i < 4; ++i) {
            check_cond(frac_eq(h_out[i], frac_add(h_in[i], frac_mul(gamma, v_proj[i]))),
                       "h_out != h_in + gamma * v_proj");
        }

        /* ||h_out||^2 <= (1 + gamma*L)^2 ||h_in||^2 via exact U128 cross-check */
        Frac rhs_step = frac_mul(mult_sq, h_nsq);
        check_cond(frac_cmp(o_nsq, rhs_step) <= 0, "multiplicative non-explosion violated");
        env_sq = frac_mul(env_sq, mult_sq);
        check_cond(frac_cmp(o_nsq, frac_mul(env_sq, h0_nsq)) <= 0, "multi-step envelope violated");

        for (int i = 0; i < 4; ++i) prev_out[i] = h_out[i];
    }

    /* Boundary-clamped radial projection step */
    const JVal *bc = obj_req(d, "boundary_clamp");
    obj_check_nkeys(bc, 8);
    const JVal *jh = arr_check(obj_req(bc, "h_in"), 4);
    const JVal *ju = arr_check(obj_req(bc, "u_raw"), 4);
    const JVal *jv = arr_check(obj_req(bc, "v_proj"), 4);
    const JVal *jo = arr_check(obj_req(bc, "h_out"), 4);
    int64_t alpha = req_int(obj_req(bc, "alpha"));
    int64_t beta = req_int(obj_req(bc, "beta"));
    int64_t bc_r = req_int(obj_req(bc, "R"));
    Frac bc_g = req_frac(obj_req(bc, "gamma"));
    check_cond(0 < alpha && alpha < beta && bc_r == R && bc_g.num > 0, "bc parameters invalid");

    int64_t bh[4], bu[4], bv[4], bo[4];
    int64_t uns = 0, vns = 0, hns = 0, ons = 0;
    for (int i = 0; i < 4; ++i) {
        bh[i] = req_int(jh->u.arr.items[i]);
        bu[i] = req_int(ju->u.arr.items[i]);
        bv[i] = req_int(jv->u.arr.items[i]);
        bo[i] = req_int(jo->u.arr.items[i]);
        check_cond(i64_mul_chk(beta, bv[i]) == i64_mul_chk(alpha, bu[i]), "bc scaling mismatch");
        check_cond(frac_eq(frac_make(bo[i], 1), frac_add(frac_make(bh[i], 1), frac_mul(bc_g, frac_make(bv[i], 1)))),
                   "bc h_out mismatch");
        hns = i64_add_chk(hns, i64_mul_chk(bh[i], bh[i]));
        uns = i64_add_chk(uns, i64_mul_chk(bu[i], bu[i]));
        vns = i64_add_chk(vns, i64_mul_chk(bv[i], bv[i]));
        ons = i64_add_chk(ons, i64_mul_chk(bo[i], bo[i]));
    }
    check_cond(uns > i64_mul_chk(bc_r, bc_r), "bc u_raw must exceed R");
    check_cond(vns <= i64_mul_chk(bc_r, bc_r) && vns < uns, "bc contraction/cap violated");
    int64_t h_norm = i64_isqrt(hns);
    check_cond(i64_mul_chk(h_norm, h_norm) == hns, "bc h_in norm must be exact integer");
    Frac add_cap = frac_add(frac_make(h_norm, 1), frac_mul(bc_g, frac_make(bc_r, 1)));
    check_cond(frac_cmp(frac_make(ons, 1), frac_mul(add_cap, add_cap)) <= 0, "bc additive cap violated");

    /* Rank-1 blowup vs constant radial cap */
    const JVal *r1 = obj_req(d, "rank1_blowup");
    obj_check_nkeys(r1, 4);
    int64_t r1_g = req_int(obj_req(r1, "g"));
    int64_t r1_dg = req_int(obj_req(r1, "d_g"));
    int64_t r1_r = req_int(obj_req(r1, "R"));
    check_cond(r1_g > 0 && r1_dg > 0 && r1_r > 0, "rank1 params must be positive");
    const JVal *cases = arr_check(obj_req(r1, "cases"), 4);
    int64_t cap_num = i64_add_chk(r1_dg, i64_mul_chk(r1_g, r1_r));
    Frac exp_capped = frac_make(i64_mul_chk(cap_num, cap_num), i64_mul_chk(r1_dg, r1_dg));
    Frac prev_uncapped = frac_make(0, 1);
    for (int idx = 0; idx < 4; ++idx) {
        const JVal *cd = cases->u.arr.items[idx];
        obj_check_nkeys(cd, 3);
        int64_t k = req_int(obj_req(cd, "k"));
        check_cond(k > r1_r, "rank1 k must exceed R");
        Frac unc = req_frac(obj_req(cd, "uncapped_norm_sq"));
        Frac cap = req_frac(obj_req(cd, "capped_norm_sq"));
        int64_t unum = i64_add_chk(r1_dg, i64_mul_chk(r1_g, k));
        Frac exp_unc = frac_make(i64_mul_chk(unum, unum), i64_mul_chk(r1_dg, r1_dg));
        check_cond(frac_eq(unc, exp_unc), "rank1 uncapped mismatch");
        check_cond(frac_eq(cap, exp_capped), "rank1 capped mismatch");
        check_cond(frac_cmp(unc, prev_uncapped) > 0 && frac_cmp(unc, cap) > 0,
                   "rank1 blowup monotonicity failed");
        prev_uncapped = unc;
    }
    return 9;
}

/* ========================================================================= */
/* High-Speed Exact Integer Kernel Benchmark (--bench N)                     */
/* ========================================================================= */

static int run_benchmark(uint64_t iters) {
    /* 8x8 mixed patch (64 pixels) + 8x8 Nyquist carrier + 6-bin Pythagorean phase rotation */
    int32_t patch[64];
    for (int i = 0; i < 8; ++i) {
        for (int j = 0; j < 8; ++j) {
            patch[i * 8 + j] = ((3 * i + 5 * j + 7) % 19) - 9 + (((i + j) & 1) ? -15 : 15);
        }
    }
    const int32_t spec_re[6] = { 3, 5, -7, 11, -2, 13 };
    const int32_t spec_im[6] = { 4, -12, 24, 0, -9, 6 };

    struct timespec t0, t1;
    check_cond(timespec_get(&t0, TIME_UTC) == TIME_UTC, "timespec_get failed");

    uint64_t acc_checksum = 0x9e3779b97f4a7c15ULL;
    for (uint64_t it = 0; it < iters; ++it) {
        int32_t bias = (int32_t)((it ^ (acc_checksum >> 3)) & 15ULL);
        int64_t e_tot = 0, e_ll = 0, e_hf = 0;

        /* 16 exact 2x2 Haar blocks (64 pixels) */
        for (int bi = 0; bi < 8; bi += 2) {
            const int32_t *r0 = patch + bi * 8;
            const int32_t *r1 = patch + (bi + 1) * 8;
            for (int bj = 0; bj < 8; bj += 2) {
                int32_t x00 = r0[bj] + bias;
                int32_t x01 = r0[bj + 1] - bias;
                int32_t x10 = r1[bj] - bias;
                int32_t x11 = r1[bj + 1] + bias;

                int32_t a = x00 + x01;
                int32_t b = x10 + x11;
                int32_t c = x00 - x01;
                int32_t d = x10 - x11;

                int32_t ll = a + b;
                int32_t lh = a - b;
                int32_t hl = c + d;
                int32_t hh = c - d;

                e_tot += (int64_t)x00 * x00 + (int64_t)x01 * x01 +
                         (int64_t)x10 * x10 + (int64_t)x11 * x11;
                e_ll += (int64_t)ll * ll;
                e_hf += (int64_t)lh * lh + (int64_t)hl * hl + (int64_t)hh * hh;
            }
        }
        /* Exact Parseval invariant on every pass */
        if (4 * e_tot != e_ll + e_hf) fail_msg("benchmark Parseval invariant failed");

        /* Exact rational Pythagorean phase rotation + chordal divergence (p=1..4, q=3) */
        int64_t p = (int64_t)(((it ^ acc_checksum) & 3ULL) + 1ULL);
        int64_t q = 3;
        int64_t D = q * q + p * p;
        int64_t C = q * q - p * p;
        int64_t S = 2 * p * q;
        int64_t chord_sum = 0;
        for (int k = 0; k < 6; ++k) {
            int64_t xr = spec_re[k] + (bias & 3), xi = spec_im[k] - (bias & 3);
            int64_t yr = C * xr - S * xi;
            int64_t yi = S * xr + C * xi;
            int64_t dr = yr - D * xr;
            int64_t di = yi - D * xi;
            chord_sum += dr * dr + di * di;
        }
        acc_checksum = acc_checksum * 1315423911ULL + (uint64_t)(e_ll + e_hf + chord_sum);
    }

    check_cond(timespec_get(&t1, TIME_UTC) == TIME_UTC, "timespec_get failed");
    double elapsed = (double)(t1.tv_sec - t0.tv_sec) +
                     (double)(t1.tv_nsec - t0.tv_nsec) * 1e-9;
    if (elapsed <= 0.0) elapsed = 1e-9;
    double passes_per_s = (double)iters / elapsed;
    double mpixels_per_s = (passes_per_s * 64.0) / 1e6;

    printf("BENCH_C11 iters=%" PRIu64 " elapsed_s=%.6f passes_per_s=%.0f mpixels_per_s=%.2f checksum=%" PRIu64 "\n",
           iters, elapsed, passes_per_s, mpixels_per_s, acc_checksum);
    return 0;
}

/* ========================================================================= */
/* CLI Entrypoint                                                            */
/* ========================================================================= */

static void dirname_of(const char *path, char *out, size_t out_sz) {
    const char *slash = strrchr(path, '/');
    if (!slash) {
        snprintf(out, out_sz, ".");
    } else if (slash == path) {
        snprintf(out, out_sz, "/");
    } else {
        size_t n = (size_t)(slash - path);
        if (n >= out_sz) fail_msg("path too long");
        memcpy(out, path, n);
        out[n] = '\0';
    }
}

int main(int argc, char **argv) {
    const char *cert_path = NULL;
    const char *lean_dir = NULL;
    uint64_t bench_iters = 0;

    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--cert") == 0 && i + 1 < argc) {
            cert_path = argv[++i];
        } else if (strcmp(argv[i], "--lean-dir") == 0 && i + 1 < argc) {
            lean_dir = argv[++i];
        } else if (strcmp(argv[i], "--bench") == 0 && i + 1 < argc) {
            char *endp = NULL;
            unsigned long long v = strtoull(argv[++i], &endp, 10);
            check_cond(endp && *endp == '\0' && v > 0, "invalid --bench iteration count");
            bench_iters = (uint64_t)v;
        } else {
            fprintf(stderr, "Usage: %s [--cert PATH] [--lean-dir PATH] [--bench ITERS]\n", argv[0]);
            return 2;
        }
    }

    if (bench_iters > 0) {
        return run_benchmark(bench_iters);
    }

    char default_cert[1024];
    char default_lean[1024];
    if (!cert_path) {
        snprintf(default_cert, sizeof(default_cert), "certificate.json");
        cert_path = default_cert;
    }
    if (!lean_dir) {
        char base[900];
        dirname_of(cert_path, base, sizeof(base));
        snprintf(default_lean, sizeof(default_lean), "%s/lean", base);
        lean_dir = default_lean;
    }

    size_t clen = 0;
    uint8_t *craw = read_entire_file(cert_path, &clen);
    JVal *root = parse_strict_json((const char *)craw, clen);
    obj_check_nkeys(root, 5);

    const JVal *meta = obj_req(root, "meta");
    obj_check_nkeys(meta, 7);
    check_cond(strcmp(req_str(obj_req(meta, "schema")), EXPECTED_SCHEMA) == 0, "schema mismatch");
    check_cond(strcmp(req_str(obj_req(meta, "prior_art")), EXPECTED_REFERENCE) == 0, "prior_art mismatch");

    int64_t n_theorems = verify_lean_sources(meta, lean_dir);
    int n_patches = verify_haar_section(obj_req(root, "haar_2d_patches"));
    int n_phase = verify_spectral_phase_section(obj_req(root, "spectral_phase"));
    int n_surv = verify_lowpass_survival_section(obj_req(root, "lowpass_survival"));
    int n_lip = verify_lipschitz_section(obj_req(root, "lipschitz_control"));

    printf("VERIFIED schema=%s prior_art=%s lean_theorems=%" PRId64 " axioms=0 haar_patches=%d phase_witnesses=%d survival_witnesses=%d lipschitz_checks=%d\n",
           EXPECTED_SCHEMA, EXPECTED_REFERENCE, n_theorems, n_patches, n_phase, n_surv, n_lip);

    j_free(root);
    free(craw);
    return 0;
}
