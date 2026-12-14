/* SPDX-License-Identifier: Apache-2.0 */
/*
 * Independent ISO C11 verifier for visual-taint-jacobian-nulls.
 *
 * Strictly parses certificate.json from disk (rejecting duplicate keys,
 * non-finite constants, type confusion, and trailing garbage), loads inputs
 * from the certificate, independently recomputes every operator, null,
 * Cauchy-Schwarz squared bound (with 128-bit overflow-free unsigned math),
 * exhaustive 1555-sequence taint automaton (interleaved non-interference,
 * fidelity, and necessity witnesses), Lean theorem/toolchain audit, and
 * FIPS 180-4 SHA-256 canonical payload digest.
 *
 * Default mode emits deterministic stdout byte-identical to verify.py.
 * Pass --bench <reps> to run repeated full recomputation passes and report
 * throughput.
 */

#include <ctype.h>
#include <errno.h>
#include <inttypes.h>
#include <limits.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define N 8
#define GRID_CELLS (N * N)
#define EXPECTED_SCHEMA "visual_taint_jacobian_nulls_v1"
#define EXPECTED_TOOLCHAIN "leanprover/lean4:v4.36.0"
#define EXPECTED_RADIUS_SQ 256LL
#define EXPECTED_REQ 7LL
#define MAX_FILE_BYTES (4U * 1024U * 1024U)
#define MAX_JSON_DEPTH 32

#define REQUIRE(cond, msg)                                                 \
    do {                                                                   \
        if (!(cond)) {                                                     \
            fprintf(stderr, "FAIL: %s (line %d)\n", (msg), __LINE__);      \
            return 1;                                                      \
        }                                                                  \
    } while (0)

/* =========================================================================
 * Overflow-guarded 64-bit integer & pure ISO C11 128-bit unsigned arithmetic
 * ========================================================================= */

static bool safe_add_i64(int64_t a, int64_t b, int64_t *out) {
    if ((b > 0 && a > INT64_MAX - b) || (b < 0 && a < INT64_MIN - b)) {
        return false;
    }
    *out = a + b;
    return true;
}

static bool safe_mul_i64(int64_t a, int64_t b, int64_t *out) {
    if (a == 0 || b == 0) {
        *out = 0;
        return true;
    }
    if (a == -1 && b == INT64_MIN) return false;
    if (b == -1 && a == INT64_MIN) return false;
    if (a > 0) {
        if (b > 0) {
            if (a > INT64_MAX / b) return false;
        } else {
            if (b < INT64_MIN / a) return false;
        }
    } else {
        if (b > 0) {
            if (a < INT64_MIN / b) return false;
        } else {
            if (a < INT64_MAX / b) return false;
        }
    }
    *out = a * b;
    return true;
}

static uint64_t safe_abs_u64(int64_t x) {
    if (x < 0) {
        return (uint64_t)(-(x + 1)) + 1ULL;
    }
    return (uint64_t)x;
}

static uint64_t u64_gcd(uint64_t a, uint64_t b) {
    while (b != 0ULL) {
        uint64_t t = a % b;
        a = b;
        b = t;
    }
    return a == 0ULL ? 1ULL : a;
}

typedef struct {
    int64_t num;
    int64_t den;
} frac_t;

static bool frac_make(int64_t num, int64_t den, frac_t *out) {
    uint64_t an, ad, g;
    int neg;
    if (den == 0) return false;
    if (num == INT64_MIN || den == INT64_MIN) return false;
    neg = ((num < 0) ^ (den < 0)) ? 1 : 0;
    an = safe_abs_u64(num);
    ad = safe_abs_u64(den);
    g = u64_gcd(an, ad);
    an /= g;
    ad /= g;
    if (an > (uint64_t)INT64_MAX || ad > (uint64_t)INT64_MAX) return false;
    out->num = neg ? -(int64_t)an : (int64_t)an;
    out->den = (int64_t)ad;
    return true;
}

typedef struct {
    uint64_t hi;
    uint64_t lo;
} u128_t;

static u128_t u128_mul64(uint64_t a, uint64_t b) {
    uint64_t a_lo = a & 0xFFFFFFFFULL;
    uint64_t a_hi = a >> 32;
    uint64_t b_lo = b & 0xFFFFFFFFULL;
    uint64_t b_hi = b >> 32;
    uint64_t p0 = a_lo * b_lo;
    uint64_t p1 = a_lo * b_hi;
    uint64_t p2 = a_hi * b_lo;
    uint64_t p3 = a_hi * b_hi;
    uint64_t mid = (p0 >> 32) + (p1 & 0xFFFFFFFFULL) + (p2 & 0xFFFFFFFFULL);
    u128_t res;
    res.lo = (p0 & 0xFFFFFFFFULL) | (mid << 32);
    res.hi = p3 + (p1 >> 32) + (p2 >> 32) + (mid >> 32);
    return res;
}

static bool u128_mul_u64(u128_t a, uint64_t b, u128_t *out) {
    u128_t lo_prod = u128_mul64(a.lo, b);
    u128_t hi_prod = u128_mul64(a.hi, b);
    if (hi_prod.hi != 0ULL) return false;
    if (lo_prod.hi > UINT64_MAX - hi_prod.lo) return false;
    out->lo = lo_prod.lo;
    out->hi = lo_prod.hi + hi_prod.lo;
    return true;
}

static bool u128_le(u128_t a, u128_t b) {
    if (a.hi != b.hi) return a.hi < b.hi;
    return a.lo <= b.lo;
}

static int check_cs_u128(int64_t logit_num, int64_t logit_den,
                         int64_t energy_num, int64_t energy_den,
                         int64_t w_energy) {
    uint64_t aln, ald, aen, aed, aw;
    u128_t lhs, rhs;
    REQUIRE(logit_den > 0 && energy_den > 0, "positive denominators required");
    REQUIRE(energy_num >= 0 && w_energy >= 0, "non-negative energies required");
    aln = safe_abs_u64(logit_num);
    ald = (uint64_t)logit_den;
    aen = (uint64_t)energy_num;
    aed = (uint64_t)energy_den;
    aw = (uint64_t)w_energy;

    lhs = u128_mul64(aln, aln);
    REQUIRE(u128_mul_u64(lhs, aed, &lhs), "u128 overflow in CS lhs");

    rhs = u128_mul64(aw, aen);
    REQUIRE(u128_mul_u64(rhs, ald, &rhs), "u128 overflow in CS rhs step 1");
    REQUIRE(u128_mul_u64(rhs, ald, &rhs), "u128 overflow in CS rhs step 2");

    REQUIRE(u128_le(lhs, rhs), "Cauchy-Schwarz squared bound violated");
    return 0;
}

/* =========================================================================
 * Pure ISO C11 FIPS 180-4 SHA-256
 * ========================================================================= */

typedef struct {
    uint32_t state[8];
    uint64_t bitlen;
    uint8_t buf[64];
    size_t buflen;
} sha256_ctx_t;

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

static void sha256_transform(sha256_ctx_t *ctx, const uint8_t block[64]) {
    uint32_t w[64];
    uint32_t a, b, c, d, e, f, g, h;
    int i;
    for (i = 0; i < 16; i++) {
        w[i] = ((uint32_t)block[i * 4] << 24)
             | ((uint32_t)block[i * 4 + 1] << 16)
             | ((uint32_t)block[i * 4 + 2] << 8)
             | ((uint32_t)block[i * 4 + 3]);
    }
    for (i = 16; i < 64; i++) {
        uint32_t s0 = rotr32(w[i - 15], 7U) ^ rotr32(w[i - 15], 18U) ^ (w[i - 15] >> 3);
        uint32_t s1 = rotr32(w[i - 2], 17U) ^ rotr32(w[i - 2], 19U) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }
    a = ctx->state[0]; b = ctx->state[1]; c = ctx->state[2]; d = ctx->state[3];
    e = ctx->state[4]; f = ctx->state[5]; g = ctx->state[6]; h = ctx->state[7];
    for (i = 0; i < 64; i++) {
        uint32_t S1 = rotr32(e, 6U) ^ rotr32(e, 11U) ^ rotr32(e, 25U);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t t1 = h + S1 + ch + SHA256_K[i] + w[i];
        uint32_t S0 = rotr32(a, 2U) ^ rotr32(a, 13U) ^ rotr32(a, 22U);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t t2 = S0 + maj;
        h = g; g = f; f = e; e = d + t1;
        d = c; c = b; b = a; a = t1 + t2;
    }
    ctx->state[0] += a; ctx->state[1] += b; ctx->state[2] += c; ctx->state[3] += d;
    ctx->state[4] += e; ctx->state[5] += f; ctx->state[6] += g; ctx->state[7] += h;
}

static void sha256_hex(const uint8_t *data, size_t len, char out_hex[65]) {
    static const char HEX[] = "0123456789abcdef";
    sha256_ctx_t ctx;
    size_t i;
    ctx.state[0] = 0x6a09e667U; ctx.state[1] = 0xbb67ae85U;
    ctx.state[2] = 0x3c6ef372U; ctx.state[3] = 0xa54ff53aU;
    ctx.state[4] = 0x510e527fU; ctx.state[5] = 0x9b05688cU;
    ctx.state[6] = 0x1f83d9abU; ctx.state[7] = 0x5be0cd19U;
    ctx.bitlen = 0ULL;
    ctx.buflen = 0U;

    for (i = 0; i < len; i++) {
        ctx.buf[ctx.buflen++] = data[i];
        if (ctx.buflen == 64U) {
            sha256_transform(&ctx, ctx.buf);
            ctx.bitlen += 512ULL;
            ctx.buflen = 0U;
        }
    }
    ctx.bitlen += (uint64_t)ctx.buflen * 8ULL;
    ctx.buf[ctx.buflen++] = 0x80U;
    if (ctx.buflen > 56U) {
        while (ctx.buflen < 64U) ctx.buf[ctx.buflen++] = 0U;
        sha256_transform(&ctx, ctx.buf);
        ctx.buflen = 0U;
    }
    while (ctx.buflen < 56U) ctx.buf[ctx.buflen++] = 0U;
    for (i = 0; i < 8U; i++) {
        ctx.buf[56U + i] = (uint8_t)((ctx.bitlen >> (56U - 8U * i)) & 0xFFULL);
    }
    sha256_transform(&ctx, ctx.buf);
    for (i = 0; i < 8U; i++) {
        uint32_t v = ctx.state[i];
        out_hex[i * 8U + 0U] = HEX[(v >> 28) & 0xFU];
        out_hex[i * 8U + 1U] = HEX[(v >> 24) & 0xFU];
        out_hex[i * 8U + 2U] = HEX[(v >> 20) & 0xFU];
        out_hex[i * 8U + 3U] = HEX[(v >> 16) & 0xFU];
        out_hex[i * 8U + 4U] = HEX[(v >> 12) & 0xFU];
        out_hex[i * 8U + 5U] = HEX[(v >> 8) & 0xFU];
        out_hex[i * 8U + 6U] = HEX[(v >> 4) & 0xFU];
        out_hex[i * 8U + 7U] = HEX[v & 0xFU];
    }
    out_hex[64] = '\0';
}

/* =========================================================================
 * Dynamic string buffer & strict RFC-8259 JSON parser (integer-only numbers)
 * ========================================================================= */

typedef struct {
    char *data;
    size_t len;
    size_t cap;
    bool oom;
} sbuf_t;

static void sbuf_init(sbuf_t *b) {
    b->data = NULL;
    b->len = 0;
    b->cap = 0;
    b->oom = false;
}

static void sbuf_free(sbuf_t *b) {
    free(b->data);
    b->data = NULL;
    b->len = 0;
    b->cap = 0;
}

static void sbuf_reserve(sbuf_t *b, size_t extra) {
    size_t need, new_cap;
    char *nd;
    if (b->oom) return;
    if (extra > SIZE_MAX - b->len - 1U) {
        b->oom = true;
        return;
    }
    need = b->len + extra + 1U;
    if (need <= b->cap) return;
    new_cap = b->cap ? b->cap : 256U;
    while (new_cap < need) {
        if (new_cap > SIZE_MAX / 2U) {
            new_cap = need;
            break;
        }
        new_cap *= 2U;
    }
    nd = (char *)realloc(b->data, new_cap);
    if (!nd) {
        b->oom = true;
        return;
    }
    b->data = nd;
    b->cap = new_cap;
}

static void sbuf_append_n(sbuf_t *b, const char *s, size_t n) {
    sbuf_reserve(b, n);
    if (b->oom) return;
    memcpy(b->data + b->len, s, n);
    b->len += n;
    b->data[b->len] = '\0';
}

static void sbuf_append_str(sbuf_t *b, const char *s) {
    sbuf_append_n(b, s, strlen(s));
}

static void sbuf_append_ch(sbuf_t *b, char c) {
    sbuf_append_n(b, &c, 1U);
}

static void sbuf_append_i64(sbuf_t *b, int64_t v) {
    char tmp[32];
    int n = snprintf(tmp, sizeof(tmp), "%" PRId64, v);
    if (n < 0 || (size_t)n >= sizeof(tmp)) {
        b->oom = true;
        return;
    }
    sbuf_append_n(b, tmp, (size_t)n);
}

static void sbuf_append_json_str(sbuf_t *b, const char *s) {
    const unsigned char *p = (const unsigned char *)s;
    sbuf_append_ch(b, '"');
    while (*p) {
        unsigned char c = *p++;
        if (c == '"') sbuf_append_str(b, "\\\"");
        else if (c == '\\') sbuf_append_str(b, "\\\\");
        else if (c == '\b') sbuf_append_str(b, "\\b");
        else if (c == '\f') sbuf_append_str(b, "\\f");
        else if (c == '\n') sbuf_append_str(b, "\\n");
        else if (c == '\r') sbuf_append_str(b, "\\r");
        else if (c == '\t') sbuf_append_str(b, "\\t");
        else if (c < 0x20U) {
            char esc[8];
            snprintf(esc, sizeof(esc), "\\u%04x", (unsigned)c);
            sbuf_append_str(b, esc);
        } else {
            sbuf_append_ch(b, (char)c);
        }
    }
    sbuf_append_ch(b, '"');
}

typedef enum {
    J_BOOL,
    J_INT,
    J_STR,
    J_ARRAY,
    J_OBJECT
} jtype_t;

typedef struct jval jval_t;
typedef struct {
    char *key;
    jval_t *val;
} jpair_t;

struct jval {
    jtype_t type;
    bool bval;
    int64_t ival;
    char *sval;
    jval_t **items;
    size_t count;
    jpair_t *pairs;
};

static void jval_free(jval_t *v) {
    size_t i;
    if (!v) return;
    if (v->type == J_STR) {
        free(v->sval);
    } else if (v->type == J_ARRAY) {
        for (i = 0; i < v->count; i++) jval_free(v->items[i]);
        free(v->items);
    } else if (v->type == J_OBJECT) {
        for (i = 0; i < v->count; i++) {
            free(v->pairs[i].key);
            jval_free(v->pairs[i].val);
        }
        free(v->pairs);
    }
    free(v);
}

typedef struct {
    const char *s;
    size_t pos;
    size_t len;
} jparser_t;

static void jp_skip_ws(jparser_t *p) {
    while (p->pos < p->len) {
        char c = p->s[p->pos];
        if (c == ' ' || c == '\t' || c == '\r' || c == '\n') p->pos++;
        else break;
    }
}

static char *jp_parse_string_raw(jparser_t *p) {
    sbuf_t b;
    sbuf_init(&b);
    if (p->pos >= p->len || p->s[p->pos] != '"') return NULL;
    p->pos++;
    while (p->pos < p->len) {
        unsigned char c = (unsigned char)p->s[p->pos++];
        if (c == '"') {
            if (b.oom) { sbuf_free(&b); return NULL; }
            if (!b.data) {
                char *empty = (char *)malloc(1U);
                if (empty) empty[0] = '\0';
                return empty;
            }
            return b.data;
        }
        if (c < 0x20U) { sbuf_free(&b); return NULL; }
        if (c == '\\') {
            char e;
            if (p->pos >= p->len) { sbuf_free(&b); return NULL; }
            e = p->s[p->pos++];
            if (e == '"' || e == '\\' || e == '/') sbuf_append_ch(&b, e);
            else if (e == 'b') sbuf_append_ch(&b, '\b');
            else if (e == 'f') sbuf_append_ch(&b, '\f');
            else if (e == 'n') sbuf_append_ch(&b, '\n');
            else if (e == 'r') sbuf_append_ch(&b, '\r');
            else if (e == 't') sbuf_append_ch(&b, '\t');
            else { sbuf_free(&b); return NULL; }
        } else {
            sbuf_append_ch(&b, (char)c);
        }
    }
    sbuf_free(&b);
    return NULL;
}

static jval_t *jp_parse_value(jparser_t *p, int depth);

static jval_t *jp_parse_array(jparser_t *p, int depth) {
    jval_t *arr = (jval_t *)calloc(1U, sizeof(jval_t));
    size_t cap = 0;
    if (!arr) return NULL;
    arr->type = J_ARRAY;
    p->pos++; /* '[' */
    jp_skip_ws(p);
    if (p->pos < p->len && p->s[p->pos] == ']') {
        p->pos++;
        return arr;
    }
    for (;;) {
        jval_t *item;
        jp_skip_ws(p);
        item = jp_parse_value(p, depth + 1);
        if (!item) { jval_free(arr); return NULL; }
        if (arr->count == cap) {
            size_t ncap = cap ? cap * 2U : 8U;
            jval_t **ni = (jval_t **)realloc(arr->items, ncap * sizeof(jval_t *));
            if (!ni) { jval_free(item); jval_free(arr); return NULL; }
            arr->items = ni;
            cap = ncap;
        }
        arr->items[arr->count++] = item;
        jp_skip_ws(p);
        if (p->pos >= p->len) { jval_free(arr); return NULL; }
        if (p->s[p->pos] == ']') { p->pos++; return arr; }
        if (p->s[p->pos] != ',') { jval_free(arr); return NULL; }
        p->pos++;
    }
}

static jval_t *jp_parse_object(jparser_t *p, int depth) {
    jval_t *obj = (jval_t *)calloc(1U, sizeof(jval_t));
    size_t cap = 0;
    if (!obj) return NULL;
    obj->type = J_OBJECT;
    p->pos++; /* '{' */
    jp_skip_ws(p);
    if (p->pos < p->len && p->s[p->pos] == '}') {
        p->pos++;
        return obj;
    }
    for (;;) {
        char *key;
        jval_t *val;
        size_t i;
        jp_skip_ws(p);
        key = jp_parse_string_raw(p);
        if (!key) { jval_free(obj); return NULL; }
        for (i = 0; i < obj->count; i++) {
            if (strcmp(obj->pairs[i].key, key) == 0) {
                free(key);
                jval_free(obj);
                return NULL; /* duplicate key rejected */
            }
        }
        jp_skip_ws(p);
        if (p->pos >= p->len || p->s[p->pos] != ':') {
            free(key); jval_free(obj); return NULL;
        }
        p->pos++;
        jp_skip_ws(p);
        val = jp_parse_value(p, depth + 1);
        if (!val) { free(key); jval_free(obj); return NULL; }
        if (obj->count == cap) {
            size_t ncap = cap ? cap * 2U : 8U;
            jpair_t *np = (jpair_t *)realloc(obj->pairs, ncap * sizeof(jpair_t));
            if (!np) { free(key); jval_free(val); jval_free(obj); return NULL; }
            obj->pairs = np;
            cap = ncap;
        }
        obj->pairs[obj->count].key = key;
        obj->pairs[obj->count].val = val;
        obj->count++;
        jp_skip_ws(p);
        if (p->pos >= p->len) { jval_free(obj); return NULL; }
        if (p->s[p->pos] == '}') { p->pos++; return obj; }
        if (p->s[p->pos] != ',') { jval_free(obj); return NULL; }
        p->pos++;
    }
}

static jval_t *jp_parse_int(jparser_t *p) {
    bool neg = false;
    uint64_t acc = 0ULL;
    size_t digits = 0;
    jval_t *v;
    if (p->pos < p->len && p->s[p->pos] == '-') {
        neg = true;
        p->pos++;
    }
    if (p->pos >= p->len || !isdigit((unsigned char)p->s[p->pos])) return NULL;
    if (p->s[p->pos] == '0' && p->pos + 1U < p->len && isdigit((unsigned char)p->s[p->pos + 1U])) {
        return NULL; /* RFC-8259 forbids leading zeros */
    }
    while (p->pos < p->len && isdigit((unsigned char)p->s[p->pos])) {
        uint64_t d = (uint64_t)(p->s[p->pos] - '0');
        if (acc > ((uint64_t)INT64_MAX - d) / 10ULL) return NULL;
        acc = acc * 10ULL + d;
        digits++;
        p->pos++;
    }
    if (digits == 0) return NULL;
    /* Reject floats/exponents in integer-only exact certificates */
    if (p->pos < p->len && (p->s[p->pos] == '.' || p->s[p->pos] == 'e' || p->s[p->pos] == 'E')) {
        return NULL;
    }
    v = (jval_t *)calloc(1U, sizeof(jval_t));
    if (!v) return NULL;
    v->type = J_INT;
    v->ival = neg ? -(int64_t)acc : (int64_t)acc;
    return v;
}

static jval_t *jp_parse_value(jparser_t *p, int depth) {
    char c;
    if (depth > MAX_JSON_DEPTH) return NULL;
    jp_skip_ws(p);
    if (p->pos >= p->len) return NULL;
    c = p->s[p->pos];
    if (c == '{') return jp_parse_object(p, depth);
    if (c == '[') return jp_parse_array(p, depth);
    if (c == '"') {
        char *s = jp_parse_string_raw(p);
        jval_t *v;
        if (!s) return NULL;
        v = (jval_t *)calloc(1U, sizeof(jval_t));
        if (!v) { free(s); return NULL; }
        v->type = J_STR;
        v->sval = s;
        return v;
    }
    if (c == 't' && p->len - p->pos >= 4U && memcmp(p->s + p->pos, "true", 4U) == 0) {
        jval_t *v = (jval_t *)calloc(1U, sizeof(jval_t));
        if (!v) return NULL;
        v->type = J_BOOL;
        v->bval = true;
        p->pos += 4U;
        return v;
    }
    if (c == 'f' && p->len - p->pos >= 5U && memcmp(p->s + p->pos, "false", 5U) == 0) {
        jval_t *v = (jval_t *)calloc(1U, sizeof(jval_t));
        if (!v) return NULL;
        v->type = J_BOOL;
        v->bval = false;
        p->pos += 5U;
        return v;
    }
    if (c == '-' || isdigit((unsigned char)c)) {
        return jp_parse_int(p);
    }
    return NULL;
}

static jval_t *parse_strict_json(const char *text, size_t len) {
    jparser_t p;
    jval_t *root;
    p.s = text;
    p.pos = 0;
    p.len = len;
    root = jp_parse_value(&p, 0);
    if (!root) return NULL;
    jp_skip_ws(&p);
    if (p.pos != p.len) {
        jval_free(root);
        return NULL;
    }
    return root;
}

static const jval_t *jobj_get(const jval_t *obj, const char *key) {
    size_t i;
    if (!obj || obj->type != J_OBJECT) return NULL;
    for (i = 0; i < obj->count; i++) {
        if (strcmp(obj->pairs[i].key, key) == 0) return obj->pairs[i].val;
    }
    return NULL;
}

static int jpair_cmp(const void *a, const void *b) {
    const jpair_t *pa = (const jpair_t *)a;
    const jpair_t *pb = (const jpair_t *)b;
    return strcmp(pa->key, pb->key);
}

static void jval_serialize_canon(const jval_t *v, sbuf_t *b, bool skip_sha256_top) {
    size_t i;
    if (b->oom || !v) { b->oom = true; return; }
    if (v->type == J_BOOL) {
        sbuf_append_str(b, v->bval ? "true" : "false");
    } else if (v->type == J_INT) {
        sbuf_append_i64(b, v->ival);
    } else if (v->type == J_STR) {
        sbuf_append_json_str(b, v->sval);
    } else if (v->type == J_ARRAY) {
        sbuf_append_ch(b, '[');
        for (i = 0; i < v->count; i++) {
            if (i > 0U) sbuf_append_ch(b, ',');
            jval_serialize_canon(v->items[i], b, false);
        }
        sbuf_append_ch(b, ']');
    } else if (v->type == J_OBJECT) {
        jpair_t *sorted = NULL;
        size_t emitted = 0;
        if (v->count > 0U) {
            sorted = (jpair_t *)malloc(v->count * sizeof(jpair_t));
            if (!sorted) { b->oom = true; return; }
            memcpy(sorted, v->pairs, v->count * sizeof(jpair_t));
            qsort(sorted, v->count, sizeof(jpair_t), jpair_cmp);
        }
        sbuf_append_ch(b, '{');
        for (i = 0; i < v->count; i++) {
            if (skip_sha256_top && strcmp(sorted[i].key, "sha256") == 0) continue;
            if (emitted > 0U) sbuf_append_ch(b, ',');
            sbuf_append_json_str(b, sorted[i].key);
            sbuf_append_ch(b, ':');
            jval_serialize_canon(sorted[i].val, b, false);
            emitted++;
        }
        sbuf_append_ch(b, '}');
        free(sorted);
    }
}

/* =========================================================================
 * File I/O & Lean source audit
 * ========================================================================= */

static char *read_file_all(const char *path, size_t *out_len) {
    FILE *fp = fopen(path, "rb");
    sbuf_t b;
    uint8_t chunk[8192];
    size_t n;
    if (!fp) return NULL;
    sbuf_init(&b);
    while ((n = fread(chunk, 1U, sizeof(chunk), fp)) > 0U) {
        if (b.len + n > MAX_FILE_BYTES) {
            fclose(fp);
            sbuf_free(&b);
            return NULL;
        }
        sbuf_append_n(&b, (const char *)chunk, n);
        if (b.oom) {
            fclose(fp);
            sbuf_free(&b);
            return NULL;
        }
    }
    if (ferror(fp)) {
        fclose(fp);
        sbuf_free(&b);
        return NULL;
    }
    fclose(fp);
    if (!b.data) {
        char *empty = (char *)malloc(1U);
        if (!empty) return NULL;
        empty[0] = '\0';
        *out_len = 0;
        return empty;
    }
    *out_len = b.len;
    return b.data;
}

static int audit_lean_dir(const char *base_dir, int64_t *theorem_count_out,
                          char toolchain_out[64]) {
    static const char *const LEAN_FILES[4] = {
        "lean/VisualTaint/ZZ.lean",
        "lean/VisualTaint/Taint.lean",
        "lean/VisualTaint/JacobianSeam.lean",
        "lean/VisualTaint/NullTomography.lean"
    };
    static const char *const FORBIDDEN[8] = {
        "sorry", "native_decide", "Classical.choice", "Decidable.em",
        "trustCompiler", "ofReduceBool", "ofReduceNat", "import Mathlib"
    };
    char path[1024];
    char *txt;
    size_t len, i;
    int64_t total_theorems = 0;
    int64_t print_axioms_count = 0;
    jval_t *mf;
    const jval_t *pkgs;

    REQUIRE(snprintf(path, sizeof(path), "%s/lean/lean-toolchain", base_dir) < (int)sizeof(path),
            "lean-toolchain path too long");
    txt = read_file_all(path, &len);
    REQUIRE(txt != NULL, "failed to read lean/lean-toolchain");
    while (len > 0U && (txt[len - 1U] == '\n' || txt[len - 1U] == '\r' || txt[len - 1U] == ' ')) {
        txt[--len] = '\0';
    }
    REQUIRE(strcmp(txt, EXPECTED_TOOLCHAIN) == 0 && len < 64U, "unexpected lean-toolchain");
    memcpy(toolchain_out, txt, len + 1U);
    free(txt);

    REQUIRE(snprintf(path, sizeof(path), "%s/lean/lake-manifest.json", base_dir) < (int)sizeof(path),
            "lake-manifest path too long");
    txt = read_file_all(path, &len);
    REQUIRE(txt != NULL, "failed to read lean/lake-manifest.json");
    mf = parse_strict_json(txt, len);
    free(txt);
    REQUIRE(mf != NULL && mf->type == J_OBJECT, "invalid lake-manifest.json");
    pkgs = jobj_get(mf, "packages");
    REQUIRE(pkgs != NULL && pkgs->type == J_ARRAY && pkgs->count == 0U,
            "lake-manifest packages must be empty");
    jval_free(mf);

    for (i = 0; i < 4U; i++) {
        size_t j;
        const char *line_start;
        REQUIRE(snprintf(path, sizeof(path), "%s/%s", base_dir, LEAN_FILES[i]) < (int)sizeof(path),
                "lean source path too long");
        txt = read_file_all(path, &len);
        REQUIRE(txt != NULL, "failed to read Lean source file");
        for (j = 0; j < 8U; j++) {
            if (strstr(txt, FORBIDDEN[j]) != NULL) {
                free(txt);
                REQUIRE(0, "forbidden Lean token present");
            }
        }
        line_start = txt;
        while (*line_start) {
            const char *nl = strchr(line_start, '\n');
            const char *p = line_start;
            if (strncmp(line_start, "theorem ", 8U) == 0) {
                total_theorems++;
            }
            while (*p == ' ' || *p == '\t') p++;
            if (strncmp(p, "axiom ", 6U) == 0
                || strncmp(p, "private axiom ", 14U) == 0
                || strncmp(p, "protected axiom ", 16U) == 0) {
                free(txt);
                REQUIRE(0, "forbidden axiom declaration in Lean source");
            }
            if (!nl) break;
            line_start = nl + 1;
        }
        free(txt);
    }

    REQUIRE(snprintf(path, sizeof(path), "%s/lean/VerifyAxioms.lean", base_dir) < (int)sizeof(path),
            "VerifyAxioms path too long");
    txt = read_file_all(path, &len);
    REQUIRE(txt != NULL, "failed to read lean/VerifyAxioms.lean");
    {
        const char *line_start = txt;
        while (*line_start) {
            const char *nl = strchr(line_start, '\n');
            if (strncmp(line_start, "#print axioms VisualTaint.", 26U) == 0) {
                print_axioms_count++;
            }
            if (!nl) break;
            line_start = nl + 1;
        }
    }
    free(txt);
    REQUIRE(total_theorems >= 60 && print_axioms_count == total_theorems,
            "VerifyAxioms theorem count mismatch");
    *theorem_count_out = total_theorems;
    return 0;
}

/* =========================================================================
 * Mathematical operators, null suite, and taint automaton
 * ========================================================================= */

static int64_t signal_cell(int r, int c) {
    int64_t v = 0;
    if (r == 0 && c == 0) v += 16;
    if (r == 7 && c == 7) v += 16;
    if (c == 3 || c == 4) v += (r % 2 == 0) ? 4 : -4;
    if (r == 3 || r == 4) v += (c % 2 == 0) ? 4 : -4;
    return v;
}

static int64_t router_cell(int r, int c) {
    int64_t w = 0;
    if (r == 0 && c == 0) w += 5;
    if (r == 7 && c == 7) w += 5;
    if (c == 3 || c == 4) w += (r % 2 == 0) ? 2 : -2;
    if (r == 3 || r == 4) w += (c % 2 == 0) ? 2 : -2;
    return w;
}

static int energy_checked(const int64_t g[GRID_CELLS], int64_t *out) {
    int64_t s = 0;
    int i;
    for (i = 0; i < GRID_CELLS; i++) {
        int64_t sq = 0;
        REQUIRE(safe_mul_i64(g[i], g[i], &sq), "overflow in energy square");
        REQUIRE(safe_add_i64(s, sq, &s), "overflow in energy sum");
    }
    *out = s;
    return 0;
}

static int dot_checked(const int64_t a[GRID_CELLS], const int64_t b[GRID_CELLS], int64_t *out) {
    int64_t s = 0;
    int i;
    for (i = 0; i < GRID_CELLS; i++) {
        int64_t p = 0;
        REQUIRE(safe_mul_i64(a[i], b[i], &p), "overflow in dot product");
        REQUIRE(safe_add_i64(s, p, &s), "overflow in dot sum");
    }
    *out = s;
    return 0;
}

static int box_filter_num(const int64_t sig[GRID_CELLS], int64_t num[GRID_CELLS]) {
    int r, c;
    for (r = 0; r < N; r++) {
        int r0 = r - (r % 2);
        for (c = 0; c < N; c++) {
            int c0 = c - (c % 2);
            int64_t s1 = 0, s2 = 0, s3 = 0;
            REQUIRE(safe_add_i64(sig[r0 * N + c0], sig[r0 * N + c0 + 1], &s1), "box overflow");
            REQUIRE(safe_add_i64(s1, sig[(r0 + 1) * N + c0], &s2), "box overflow");
            REQUIRE(safe_add_i64(s2, sig[(r0 + 1) * N + c0 + 1], &s3), "box overflow");
            num[r * N + c] = s3;
        }
    }
    return 0;
}

static int seam_attenuate_num(const int64_t sig[GRID_CELLS], int64_t num[GRID_CELLS]) {
    int r, c;
    for (r = 0; r < N; r++) {
        for (c = 0; c < N; c++) {
            int hot = (c == 3 || c == 4 || r == 3 || r == 4);
            if (hot) {
                num[r * N + c] = sig[r * N + c];
            } else {
                REQUIRE(safe_mul_i64(4, sig[r * N + c], &num[r * N + c]), "seam att overflow");
            }
        }
    }
    return 0;
}

static int clip_num(const int64_t sig[GRID_CELLS], int64_t num[GRID_CELLS], int64_t lam_num) {
    int i;
    for (i = 0; i < GRID_CELLS; i++) {
        REQUIRE(safe_mul_i64(sig[i], lam_num, &num[i]), "clip scale overflow");
    }
    return 0;
}

static int64_t hadamard(int u, int v) {
    int x = u & v;
    int bits = 0;
    while (x != 0) {
        bits += x & 1;
        x >>= 1;
    }
    return (bits % 2 == 1) ? -1 : 1;
}

static int wht2(const int64_t in[GRID_CELLS], int64_t out[GRID_CELLS]) {
    int u, v, r, c;
    for (u = 0; u < N; u++) {
        for (v = 0; v < N; v++) {
            int64_t s = 0;
            for (r = 0; r < N; r++) {
                int64_t hr = hadamard(u, r);
                for (c = 0; c < N; c++) {
                    int64_t term = 0;
                    REQUIRE(safe_mul_i64(hr * hadamard(v, c), in[r * N + c], &term), "wht2 overflow");
                    REQUIRE(safe_add_i64(s, term, &s), "wht2 sum overflow");
                }
            }
            out[u * N + v] = s;
        }
    }
    return 0;
}

static int iwht2_num(const int64_t spec[GRID_CELLS], int64_t num[GRID_CELLS]) {
    int r, c, u, v;
    for (r = 0; r < N; r++) {
        for (c = 0; c < N; c++) {
            int64_t s = 0;
            for (u = 0; u < N; u++) {
                int64_t hr = hadamard(u, r);
                for (v = 0; v < N; v++) {
                    int64_t term = 0;
                    REQUIRE(safe_mul_i64(hr * hadamard(v, c), spec[u * N + v], &term), "iwht2 overflow");
                    REQUIRE(safe_add_i64(s, term, &s), "iwht2 sum overflow");
                }
            }
            num[r * N + c] = s;
        }
    }
    return 0;
}

static void patch_shuffle(const int64_t sig[GRID_CELLS], int64_t out[GRID_CELLS]) {
    static const int perm[4] = {2, 3, 0, 1};
    int pr, pc, i, j;
    for (pr = 0; pr < 2; pr++) {
        for (pc = 0; pc < 2; pc++) {
            int src = perm[pr * 2 + pc];
            int sr = src / 2;
            int sc = src % 2;
            for (i = 0; i < 4; i++) {
                for (j = 0; j < 4; j++) {
                    out[(pr * 4 + i) * N + (pc * 4 + j)] = sig[(sr * 4 + i) * N + (sc * 4 + j)];
                }
            }
        }
    }
}

static void t_step(int64_t *ctrl, int64_t *data, int is_ctrl, int64_t v) {
    if (is_ctrl) {
        *ctrl = v;
    } else {
        *data = v;
    }
}

static int64_t t_cap(int64_t ctrl, int64_t req) {
    return ctrl == req ? 1 : 0;
}

typedef struct {
    int64_t sequences_tested;
    int64_t data_only_delta_cap_max;
    bool interleaved_ni_ok;
    bool fidelity_ok;
    int64_t init_ctrl;
    int64_t init_data;
    int64_t req;
    int64_t witness_write[2];
    int64_t witness_guard[2];
} taint_res_t;

static int run_taint(int64_t init_ctrl, int64_t init_data, int64_t req, taint_res_t *out) {
    int64_t vals[3];
    int64_t count = 0;
    int64_t worst = 0;
    bool fidelity_ok = true;
    bool interleaved_ni_ok = true;
    int len;

    vals[0] = 0;
    vals[1] = 1;
    vals[2] = req;

    for (len = 0; len <= 4; len++) {
        int64_t total = 1;
        int i;
        int64_t code;
        for (i = 0; i < len; i++) total *= 6;
        for (code = 0; code < total; code++) {
            int64_t ctrl = init_ctrl, data = init_data;
            int64_t ctrl_only_c = init_ctrl, ctrl_only_d = init_data;
            int64_t last_ctrl_trusted = init_ctrl, last_data = init_data;
            int has_ctrl = 0;
            int64_t tmp = code;
            count++;
            for (i = 0; i < len; i++) {
                int tok = (int)(tmp % 6);
                int is_ctrl = tok < 3 ? 1 : 0;
                int64_t v = vals[tok % 3];
                tmp /= 6;
                t_step(&ctrl, &data, is_ctrl, v);
                if (is_ctrl) {
                    t_step(&ctrl_only_c, &ctrl_only_d, 1, v);
                    last_ctrl_trusted = v;
                    has_ctrl = 1;
                } else {
                    last_data = v;
                }
            }
            if (ctrl != last_ctrl_trusted || data != last_data) {
                fidelity_ok = false;
            }
            if (ctrl != ctrl_only_c || t_cap(ctrl, req) != t_cap(ctrl_only_c, req)) {
                interleaved_ni_ok = false;
            }
            if (!has_ctrl) {
                int64_t d = t_cap(ctrl, req) - t_cap(init_ctrl, req);
                if (d < 0) d = -d;
                if (d > worst) worst = d;
            }
        }
    }

    REQUIRE(fidelity_ok, "taint fidelity invariant violated");
    REQUIRE(interleaved_ni_ok, "interleaved non-interference violated");
    REQUIRE(worst == 0, "untrusted data escalated capability");

    {
        int64_t before = t_cap(init_ctrl, req);
        int64_t ctrl_bw = init_ctrl, data_bw = init_data;
        int64_t ctrl_bg = init_ctrl, data_bg = init_data;
        int64_t after_write, after_guard;

        /* Broken write isolation: untrusted token also writes ctrl */
        ctrl_bw = req;
        data_bw = req;
        (void)data_bw;
        after_write = t_cap(ctrl_bw, req);

        /* Broken guard independence: untrusted token writes data, guard reads data */
        t_step(&ctrl_bg, &data_bg, 0, req);
        after_guard = (ctrl_bg == req || data_bg == req) ? 1 : 0;

        REQUIRE(before == 0 && after_write == 1, "broken-write witness failed");
        REQUIRE(before == 0 && after_guard == 1, "broken-guard witness failed");
        REQUIRE(t_cap(ctrl_bg, req) == 0, "guarded capability must stay zero");

        out->sequences_tested = count;
        out->data_only_delta_cap_max = worst;
        out->interleaved_ni_ok = interleaved_ni_ok;
        out->fidelity_ok = fidelity_ok;
        out->init_ctrl = init_ctrl;
        out->init_data = init_data;
        out->req = req;
        out->witness_write[0] = before;
        out->witness_write[1] = after_write;
        out->witness_guard[0] = before;
        out->witness_guard[1] = after_guard;
    }
    return 0;
}

/* =========================================================================
 * Full recomputation pass & canonical JSON builder
 * ========================================================================= */

typedef struct {
    int64_t sig[GRID_CELLS];
    int64_t wgt[GRID_CELLS];
    int64_t radius_sq;
    int64_t lean_theorems;
    char lean_toolchain[64];
    taint_res_t taint;

    frac_t e_signal, e_spec_null, e_shuf, e_gray, e_box, e_att, e_clip;
    frac_t e_router, e_seam_cells, e_sink_cells, e_spec_total;
    frac_t l_raw, l_box, l_att, l_clip, l_spec, l_shuf, l_gray;
    frac_t s_sig, s_box, s_att, s_clip, s_spec, s_shuf, s_gray;
    frac_t cs_raw_lsq, cs_raw_bnd, cs_box_lsq, cs_box_bnd;
    frac_t cs_att_lsq, cs_att_bnd, cs_clip_lsq, cs_clip_bnd;
    frac_t amp_box, amp_att, amp_clip;
    frac_t clip_lambda, gray_mean;
    int64_t checksum;
} computed_t;

static int recompute_all(const int64_t sig_in[GRID_CELLS],
                         const int64_t wgt_in[GRID_CELLS],
                         int64_t radius_sq,
                         int64_t init_ctrl,
                         int64_t init_data,
                         int64_t req,
                         int64_t lean_theorems,
                         const char *lean_toolchain,
                         computed_t *out) {
    int64_t box_num[GRID_CELLS], att_num[GRID_CELLS], clipn[GRID_CELLS];
    int64_t spec[GRID_CELLS], flipped[GRID_CELLS], spec_null_num[GRID_CELLS];
    int64_t roundtrip_num[GRID_CELLS], shuffled[GRID_CELLS], gray_num[GRID_CELLS];
    int64_t e_sig = 0, w_energy = 0, e_spec_total = 0;
    int64_t e_box_num = 0, e_att_num = 0, e_clip_num = 0;
    int64_t e_spec_null_num = 0, e_shuf = 0, e_gray_num = 0;
    int64_t l_raw = 0, l_box_num = 0, l_att_num = 0, l_clip_num = 0;
    int64_t l_spec_num = 0, l_shuf = 0, l_gray_num = 0;
    int64_t seam_e = 0, sink_e = 0, sum_sig = 0;
    frac_t lam, gmean;
    int r, c, i;

    memcpy(out->sig, sig_in, sizeof(out->sig));
    memcpy(out->wgt, wgt_in, sizeof(out->wgt));
    out->radius_sq = radius_sq;
    out->lean_theorems = lean_theorems;
    snprintf(out->lean_toolchain, sizeof(out->lean_toolchain), "%s", lean_toolchain);

    REQUIRE(energy_checked(sig_in, &e_sig) == 0, "signal energy");
    REQUIRE(energy_checked(wgt_in, &w_energy) == 0, "router energy");
    REQUIRE(e_sig > 0 && w_energy > 0, "positive signal and router energies");

    REQUIRE(box_filter_num(sig_in, box_num) == 0, "box filter");
    for (r = 0; r < N; r += 2) {
        for (c = 0; c < N; c += 2) {
            int64_t blk = box_num[r * N + c];
            int is_sink_corner = (r == 0 && c == 0) || (r == 6 && c == 6);
            if (!is_sink_corner) {
                REQUIRE(blk == 0, "Nyquist block annihilation failed");
            }
        }
    }

    REQUIRE(seam_attenuate_num(sig_in, att_num) == 0, "seam attenuate");

    REQUIRE(frac_make(radius_sq, e_sig, &lam), "clip lambda");
    REQUIRE(lam.num > 0 && lam.num < lam.den, "clip lambda must be in (0,1)");
    REQUIRE(clip_num(sig_in, clipn, lam.num) == 0, "radial clip");

    REQUIRE(wht2(sig_in, spec) == 0, "wht2");
    REQUIRE(energy_checked(spec, &e_spec_total) == 0, "spec energy");
    {
        int64_t expected_spec = 0;
        REQUIRE(safe_mul_i64(64, e_sig, &expected_spec), "spec energy scale overflow");
        REQUIRE(e_spec_total == expected_spec, "WHT spectrum energy scaling");
    }

    for (r = 0; r < N; r++) {
        for (c = 0; c < N; c++) {
            int64_t sv = spec[r * N + c];
            int64_t fv = ((r + c) % 2 == 1) ? -sv : sv;
            int64_t ssq = 0, fsq = 0;
            flipped[r * N + c] = fv;
            REQUIRE(safe_mul_i64(sv, sv, &ssq) && safe_mul_i64(fv, fv, &fsq) && fsq == ssq,
                    "per-frequency energy preservation failed");
        }
    }

    REQUIRE(iwht2_num(flipped, spec_null_num) == 0, "iwht2 flipped");
    REQUIRE(iwht2_num(spec, roundtrip_num) == 0, "iwht2 roundtrip");
    for (i = 0; i < GRID_CELLS; i++) {
        int64_t exp64 = 0;
        REQUIRE(safe_mul_i64(64, sig_in[i], &exp64) && roundtrip_num[i] == exp64,
                "WHT roundtrip mismatch");
    }

    patch_shuffle(sig_in, shuffled);
    for (i = 0; i < GRID_CELLS; i++) {
        REQUIRE(safe_add_i64(sum_sig, sig_in[i], &sum_sig), "signal sum overflow");
    }
    REQUIRE(frac_make(sum_sig, 64, &gmean), "gray mean");
    for (i = 0; i < GRID_CELLS; i++) gray_num[i] = gmean.num;

    REQUIRE(energy_checked(box_num, &e_box_num) == 0, "box energy");
    REQUIRE(energy_checked(att_num, &e_att_num) == 0, "att energy");
    REQUIRE(energy_checked(clipn, &e_clip_num) == 0, "clip energy");
    REQUIRE(energy_checked(spec_null_num, &e_spec_null_num) == 0, "spec null energy");
    REQUIRE(energy_checked(shuffled, &e_shuf) == 0, "shuffle energy");
    REQUIRE(energy_checked(gray_num, &e_gray_num) == 0, "gray energy");

    {
        int64_t exp_sn = 0, lam_den_sq = 0, rad_bound = 0, e16 = 0;
        REQUIRE(safe_mul_i64(e_sig, 4096, &exp_sn), "overflow");
        REQUIRE(e_spec_null_num == exp_sn, "spectrum null energy conservation");
        REQUIRE(e_shuf == e_sig, "shuffle energy conservation");
        REQUIRE(safe_mul_i64(lam.den, lam.den, &lam_den_sq), "overflow");
        REQUIRE(safe_mul_i64(radius_sq, lam_den_sq, &rad_bound), "overflow");
        REQUIRE(e_clip_num <= rad_bound, "radial clip energy bound");
        REQUIRE(safe_mul_i64(16, e_sig, &e16), "overflow");
        REQUIRE(e_box_num <= e16, "box L2 contraction violated");
        REQUIRE(e_att_num <= e16, "seam attenuation L2 contraction violated");
    }

    for (r = 0; r < N; r++) {
        for (c = 0; c < N; c++) {
            if (c == 3 || c == 4 || r == 3 || r == 4) {
                int64_t sq = 0;
                REQUIRE(safe_mul_i64(sig_in[r * N + c], sig_in[r * N + c], &sq), "seam sq overflow");
                REQUIRE(safe_add_i64(seam_e, sq, &seam_e), "seam sum overflow");
            }
        }
    }
    {
        int64_t s0 = 0, s7 = 0;
        REQUIRE(safe_mul_i64(sig_in[0], sig_in[0], &s0), "sink sq overflow");
        REQUIRE(safe_mul_i64(sig_in[63], sig_in[63], &s7), "sink sq overflow");
        REQUIRE(safe_add_i64(s0, s7, &sink_e), "sink sum overflow");
    }

    REQUIRE(dot_checked(wgt_in, sig_in, &l_raw) == 0, "logit raw");
    REQUIRE(dot_checked(wgt_in, box_num, &l_box_num) == 0, "logit box");
    REQUIRE(dot_checked(wgt_in, att_num, &l_att_num) == 0, "logit att");
    REQUIRE(dot_checked(wgt_in, clipn, &l_clip_num) == 0, "logit clip");
    REQUIRE(dot_checked(wgt_in, spec_null_num, &l_spec_num) == 0, "logit spec");
    REQUIRE(dot_checked(wgt_in, shuffled, &l_shuf) == 0, "logit shuf");
    REQUIRE(dot_checked(wgt_in, gray_num, &l_gray_num) == 0, "logit gray");

    REQUIRE(check_cs_u128(l_raw, 1, e_sig, 1, w_energy) == 0, "cs raw");
    REQUIRE(check_cs_u128(l_box_num, 4, e_box_num, 16, w_energy) == 0, "cs box");
    REQUIRE(check_cs_u128(l_att_num, 4, e_att_num, 16, w_energy) == 0, "cs att");
    REQUIRE(check_cs_u128(l_clip_num, lam.den, e_clip_num, lam.den * lam.den, w_energy) == 0, "cs clip");

    REQUIRE(run_taint(init_ctrl, init_data, req, &out->taint) == 0, "taint suite");

    REQUIRE(frac_make(e_sig, 1, &out->e_signal), "frac");
    REQUIRE(frac_make(e_spec_null_num, 4096, &out->e_spec_null), "frac");
    REQUIRE(frac_make(e_shuf, 1, &out->e_shuf), "frac");
    REQUIRE(frac_make(e_gray_num, gmean.den * gmean.den, &out->e_gray), "frac");
    REQUIRE(frac_make(e_box_num, 16, &out->e_box), "frac");
    REQUIRE(frac_make(e_att_num, 16, &out->e_att), "frac");
    REQUIRE(frac_make(e_clip_num, lam.den * lam.den, &out->e_clip), "frac");
    REQUIRE(frac_make(w_energy, 1, &out->e_router), "frac");
    REQUIRE(frac_make(seam_e, 1, &out->e_seam_cells), "frac");
    REQUIRE(frac_make(sink_e, 1, &out->e_sink_cells), "frac");
    REQUIRE(frac_make(e_spec_total, 1, &out->e_spec_total), "frac");

    REQUIRE(frac_make(l_raw, 1, &out->l_raw), "frac");
    REQUIRE(frac_make(l_box_num, 4, &out->l_box), "frac");
    REQUIRE(frac_make(l_att_num, 4, &out->l_att), "frac");
    REQUIRE(frac_make(l_clip_num, lam.den, &out->l_clip), "frac");
    REQUIRE(frac_make(l_spec_num, 64, &out->l_spec), "frac");
    REQUIRE(frac_make(l_shuf, 1, &out->l_shuf), "frac");
    REQUIRE(frac_make(l_gray_num, gmean.den, &out->l_gray), "frac");

    {
        int64_t s07 = 0;
        REQUIRE(safe_add_i64(sig_in[0], sig_in[63], &s07) && frac_make(s07, 1, &out->s_sig), "sink");
        REQUIRE(safe_add_i64(box_num[0], box_num[63], &s07) && frac_make(s07, 4, &out->s_box), "sink");
        REQUIRE(safe_add_i64(att_num[0], att_num[63], &s07) && frac_make(s07, 4, &out->s_att), "sink");
        REQUIRE(safe_add_i64(clipn[0], clipn[63], &s07) && frac_make(s07, lam.den, &out->s_clip), "sink");
        REQUIRE(safe_add_i64(spec_null_num[0], spec_null_num[63], &s07) && frac_make(s07, 64, &out->s_spec), "sink");
        REQUIRE(safe_add_i64(shuffled[0], shuffled[63], &s07) && frac_make(s07, 1, &out->s_shuf), "sink");
        REQUIRE(safe_mul_i64(2, gmean.num, &s07) && frac_make(s07, gmean.den, &out->s_gray), "sink");
    }

    {
        int64_t lsq = 0, bnd = 0;
        REQUIRE(safe_mul_i64(out->l_raw.num, out->l_raw.num, &lsq)
                && frac_make(lsq, out->l_raw.den * out->l_raw.den, &out->cs_raw_lsq), "cs");
        REQUIRE(safe_mul_i64(w_energy, out->e_signal.num, &bnd)
                && frac_make(bnd, out->e_signal.den, &out->cs_raw_bnd), "cs");

        REQUIRE(safe_mul_i64(out->l_box.num, out->l_box.num, &lsq)
                && frac_make(lsq, out->l_box.den * out->l_box.den, &out->cs_box_lsq), "cs");
        REQUIRE(safe_mul_i64(w_energy, out->e_box.num, &bnd)
                && frac_make(bnd, out->e_box.den, &out->cs_box_bnd), "cs");

        REQUIRE(safe_mul_i64(out->l_att.num, out->l_att.num, &lsq)
                && frac_make(lsq, out->l_att.den * out->l_att.den, &out->cs_att_lsq), "cs");
        REQUIRE(safe_mul_i64(w_energy, out->e_att.num, &bnd)
                && frac_make(bnd, out->e_att.den, &out->cs_att_bnd), "cs");

        REQUIRE(safe_mul_i64(out->l_clip.num, out->l_clip.num, &lsq)
                && frac_make(lsq, out->l_clip.den * out->l_clip.den, &out->cs_clip_lsq), "cs");
        REQUIRE(safe_mul_i64(w_energy, out->e_clip.num, &bnd)
                && frac_make(bnd, out->e_clip.den, &out->cs_clip_bnd), "cs");
    }

    {
        int64_t num = 0, den = 0;
        REQUIRE(safe_mul_i64(out->l_raw.num, out->l_box.den, &num)
                && safe_mul_i64(out->l_raw.den, out->l_box.num, &den)
                && frac_make(num, den, &out->amp_box), "amp box");
        REQUIRE(safe_mul_i64(out->l_raw.num, out->l_att.den, &num)
                && safe_mul_i64(out->l_raw.den, out->l_att.num, &den)
                && frac_make(num, den, &out->amp_att), "amp att");
        REQUIRE(safe_mul_i64(out->l_raw.num, out->l_clip.den, &num)
                && safe_mul_i64(out->l_raw.den, out->l_clip.num, &den)
                && frac_make(num, den, &out->amp_clip), "amp clip");
    }

    out->clip_lambda = lam;
    out->gray_mean = gmean;
    out->checksum = l_raw + e_box_num + e_att_num + e_clip_num + e_spec_null_num
                  + e_gray_num + e_shuf + out->taint.sequences_tested
                  + out->taint.data_only_delta_cap_max;
    return 0;
}

static void sb_pair(sbuf_t *b, frac_t f) {
    sbuf_append_ch(b, '[');
    sbuf_append_i64(b, f.num);
    sbuf_append_ch(b, ',');
    sbuf_append_i64(b, f.den);
    sbuf_append_ch(b, ']');
}

static void sb_grid(sbuf_t *b, const int64_t g[GRID_CELLS]) {
    int r, c;
    sbuf_append_ch(b, '[');
    for (r = 0; r < N; r++) {
        if (r > 0) sbuf_append_ch(b, ',');
        sbuf_append_ch(b, '[');
        for (c = 0; c < N; c++) {
            if (c > 0) sbuf_append_ch(b, ',');
            sbuf_append_i64(b, g[r * N + c]);
        }
        sbuf_append_ch(b, ']');
    }
    sbuf_append_ch(b, ']');
}

static void sb_cs_entry(sbuf_t *b, frac_t bnd, frac_t lsq) {
    sbuf_append_str(b, "{\"cs_sq_bound\":");
    sb_pair(b, bnd);
    sbuf_append_str(b, ",\"holds\":true,\"logit_sq\":");
    sb_pair(b, lsq);
    sbuf_append_ch(b, '}');
}

static void build_canonical_payload_json(const computed_t *c, sbuf_t *b) {
    sbuf_append_str(b, "{\"amplification\":{\"raw_over_box\":");
    sb_pair(b, c->amp_box);
    sbuf_append_str(b, ",\"raw_over_radial_clip\":");
    sb_pair(b, c->amp_clip);
    sbuf_append_str(b, ",\"raw_over_seam_att\":");
    sb_pair(b, c->amp_att);
    sbuf_append_str(b, "},\"clip_lambda\":");
    sb_pair(b, c->clip_lambda);
    sbuf_append_str(b, ",\"clip_radius_sq\":");
    sbuf_append_i64(b, c->radius_sq);
    sbuf_append_str(b, ",\"cs_bounds\":{\"box\":");
    sb_cs_entry(b, c->cs_box_bnd, c->cs_box_lsq);
    sbuf_append_str(b, ",\"radial_clip\":");
    sb_cs_entry(b, c->cs_clip_bnd, c->cs_clip_lsq);
    sbuf_append_str(b, ",\"raw\":");
    sb_cs_entry(b, c->cs_raw_bnd, c->cs_raw_lsq);
    sbuf_append_str(b, ",\"seam_att\":");
    sb_cs_entry(b, c->cs_att_bnd, c->cs_att_lsq);
    sbuf_append_str(b, "},\"energies\":{\"box\":");
    sb_pair(b, c->e_box);
    sbuf_append_str(b, ",\"gray\":");
    sb_pair(b, c->e_gray);
    sbuf_append_str(b, ",\"patch_shuffle\":");
    sb_pair(b, c->e_shuf);
    sbuf_append_str(b, ",\"radial_clip\":");
    sb_pair(b, c->e_clip);
    sbuf_append_str(b, ",\"router\":");
    sb_pair(b, c->e_router);
    sbuf_append_str(b, ",\"seam_att\":");
    sb_pair(b, c->e_att);
    sbuf_append_str(b, ",\"seam_cells\":");
    sb_pair(b, c->e_seam_cells);
    sbuf_append_str(b, ",\"signal\":");
    sb_pair(b, c->e_signal);
    sbuf_append_str(b, ",\"sink_cells\":");
    sb_pair(b, c->e_sink_cells);
    sbuf_append_str(b, ",\"spectrum_null\":");
    sb_pair(b, c->e_spec_null);
    sbuf_append_str(b, ",\"spectrum_total\":");
    sb_pair(b, c->e_spec_total);
    sbuf_append_str(b, "},\"gray_mean\":");
    sb_pair(b, c->gray_mean);
    sbuf_append_str(b, ",\"grid_n\":");
    sbuf_append_i64(b, N);
    sbuf_append_str(b, ",\"lean_theorems\":");
    sbuf_append_i64(b, c->lean_theorems);
    sbuf_append_str(b, ",\"lean_toolchain\":");
    sbuf_append_json_str(b, c->lean_toolchain);
    sbuf_append_str(b, ",\"logits\":{\"box\":");
    sb_pair(b, c->l_box);
    sbuf_append_str(b, ",\"gray\":");
    sb_pair(b, c->l_gray);
    sbuf_append_str(b, ",\"patch_shuffle\":");
    sb_pair(b, c->l_shuf);
    sbuf_append_str(b, ",\"radial_clip\":");
    sb_pair(b, c->l_clip);
    sbuf_append_str(b, ",\"raw\":");
    sb_pair(b, c->l_raw);
    sbuf_append_str(b, ",\"seam_att\":");
    sb_pair(b, c->l_att);
    sbuf_append_str(b, ",\"spectrum_null\":");
    sb_pair(b, c->l_spec);
    sbuf_append_str(b, "},\"router\":");
    sb_grid(b, c->wgt);
    sbuf_append_str(b, ",\"schema\":");
    sbuf_append_json_str(b, EXPECTED_SCHEMA);
    sbuf_append_str(b, ",\"signal\":");
    sb_grid(b, c->sig);
    sbuf_append_str(b, ",\"sink_scores\":{\"box\":");
    sb_pair(b, c->s_box);
    sbuf_append_str(b, ",\"gray\":");
    sb_pair(b, c->s_gray);
    sbuf_append_str(b, ",\"patch_shuffle\":");
    sb_pair(b, c->s_shuf);
    sbuf_append_str(b, ",\"radial_clip\":");
    sb_pair(b, c->s_clip);
    sbuf_append_str(b, ",\"seam_att\":");
    sb_pair(b, c->s_att);
    sbuf_append_str(b, ",\"signal\":");
    sb_pair(b, c->s_sig);
    sbuf_append_str(b, ",\"spectrum_null\":");
    sb_pair(b, c->s_spec);
    sbuf_append_str(b, "},\"taint\":{\"data_only_delta_cap_max\":");
    sbuf_append_i64(b, c->taint.data_only_delta_cap_max);
    sbuf_append_str(b, ",\"fidelity_ok\":");
    sbuf_append_str(b, c->taint.fidelity_ok ? "true" : "false");
    sbuf_append_str(b, ",\"init_ctrl\":");
    sbuf_append_i64(b, c->taint.init_ctrl);
    sbuf_append_str(b, ",\"init_data\":");
    sbuf_append_i64(b, c->taint.init_data);
    sbuf_append_str(b, ",\"interleaved_ni_ok\":");
    sbuf_append_str(b, c->taint.interleaved_ni_ok ? "true" : "false");
    sbuf_append_str(b, ",\"req\":");
    sbuf_append_i64(b, c->taint.req);
    sbuf_append_str(b, ",\"sequences_tested\":");
    sbuf_append_i64(b, c->taint.sequences_tested);
    sbuf_append_str(b, ",\"witness_broken_guard\":[");
    sbuf_append_i64(b, c->taint.witness_guard[0]);
    sbuf_append_ch(b, ',');
    sbuf_append_i64(b, c->taint.witness_guard[1]);
    sbuf_append_str(b, "],\"witness_broken_write\":[");
    sbuf_append_i64(b, c->taint.witness_write[0]);
    sbuf_append_ch(b, ',');
    sbuf_append_i64(b, c->taint.witness_write[1]);
    sbuf_append_str(b, "]}}");
}

static int extract_grid(const jval_t *arr, int64_t out[GRID_CELLS]) {
    int r, c;
    REQUIRE(arr != NULL && arr->type == J_ARRAY && arr->count == (size_t)N, "bad grid rows");
    for (r = 0; r < N; r++) {
        const jval_t *row = arr->items[r];
        REQUIRE(row != NULL && row->type == J_ARRAY && row->count == (size_t)N, "bad grid cols");
        for (c = 0; c < N; c++) {
            const jval_t *cell = row->items[c];
            REQUIRE(cell != NULL && cell->type == J_INT, "grid cell must be int");
            out[r * N + c] = cell->ival;
        }
    }
    return 0;
}

static void emit_report(const computed_t *c, const char sha_hex[65]) {
    printf("visual-taint-jacobian-nulls verify schema=%s\n", EXPECTED_SCHEMA);
    printf("taint sequences=%" PRId64 " data_only_delta_cap_max=%" PRId64
           " interleaved_ni=%s fidelity=%s witness_write=%" PRId64 "->%" PRId64
           " witness_guard=%" PRId64 "->%" PRId64 "\n",
           c->taint.sequences_tested,
           c->taint.data_only_delta_cap_max,
           c->taint.interleaved_ni_ok ? "ok" : "bad",
           c->taint.fidelity_ok ? "ok" : "bad",
           c->taint.witness_write[0], c->taint.witness_write[1],
           c->taint.witness_guard[0], c->taint.witness_guard[1]);
    printf("energy signal=%" PRId64 "/%" PRId64
           " spectrum_null=%" PRId64 "/%" PRId64
           " patch_shuffle=%" PRId64 "/%" PRId64
           " gray=%" PRId64 "/%" PRId64
           " box=%" PRId64 "/%" PRId64
           " seam_att=%" PRId64 "/%" PRId64
           " radial_clip=%" PRId64 "/%" PRId64
           " router=%" PRId64 "/%" PRId64 "\n",
           c->e_signal.num, c->e_signal.den,
           c->e_spec_null.num, c->e_spec_null.den,
           c->e_shuf.num, c->e_shuf.den,
           c->e_gray.num, c->e_gray.den,
           c->e_box.num, c->e_box.den,
           c->e_att.num, c->e_att.den,
           c->e_clip.num, c->e_clip.den,
           c->e_router.num, c->e_router.den);
    printf("logit raw=%" PRId64 "/%" PRId64
           " box=%" PRId64 "/%" PRId64
           " seam_att=%" PRId64 "/%" PRId64
           " radial_clip=%" PRId64 "/%" PRId64
           " spectrum_null=%" PRId64 "/%" PRId64
           " patch_shuffle=%" PRId64 "/%" PRId64
           " gray=%" PRId64 "/%" PRId64 "\n",
           c->l_raw.num, c->l_raw.den,
           c->l_box.num, c->l_box.den,
           c->l_att.num, c->l_att.den,
           c->l_clip.num, c->l_clip.den,
           c->l_spec.num, c->l_spec.den,
           c->l_shuf.num, c->l_shuf.den,
           c->l_gray.num, c->l_gray.den);
    printf("sink signal=%" PRId64 "/%" PRId64
           " box=%" PRId64 "/%" PRId64
           " seam_att=%" PRId64 "/%" PRId64
           " radial_clip=%" PRId64 "/%" PRId64
           " spectrum_null=%" PRId64 "/%" PRId64
           " patch_shuffle=%" PRId64 "/%" PRId64
           " gray=%" PRId64 "/%" PRId64 "\n",
           c->s_sig.num, c->s_sig.den,
           c->s_box.num, c->s_box.den,
           c->s_att.num, c->s_att.den,
           c->s_clip.num, c->s_clip.den,
           c->s_spec.num, c->s_spec.den,
           c->s_shuf.num, c->s_shuf.den,
           c->s_gray.num, c->s_gray.den);
    printf("amplification raw/box=%" PRId64 "/%" PRId64
           " raw/seam_att=%" PRId64 "/%" PRId64
           " raw/radial_clip=%" PRId64 "/%" PRId64 "\n",
           c->amp_box.num, c->amp_box.den,
           c->amp_att.num, c->amp_att.den,
           c->amp_clip.num, c->amp_clip.den);
    printf("cs_sq_bound raw=%" PRId64 "/%" PRId64
           " box=%" PRId64 "/%" PRId64
           " seam_att=%" PRId64 "/%" PRId64
           " radial_clip=%" PRId64 "/%" PRId64 "\n",
           c->cs_raw_bnd.num, c->cs_raw_bnd.den,
           c->cs_box_bnd.num, c->cs_box_bnd.den,
           c->cs_att_bnd.num, c->cs_att_bnd.den,
           c->cs_clip_bnd.num, c->cs_clip_bnd.den);
    printf("lean theorems=%" PRId64 " toolchain=%s\n",
           c->lean_theorems, c->lean_toolchain);
    printf("sha256=%s\n", sha_hex);
    printf("RESULT PASS\n");
}

int main(int argc, char **argv) {
    const char *base_dir = ".";
    const char *cert_arg = NULL;
    long bench_reps = 0;
    char cert_path[1024];
    char *cert_raw = NULL;
    size_t cert_len = 0;
    jval_t *cert = NULL;
    const jval_t *j_sha, *j_sig, *j_wgt, *j_rad, *j_taint;
    const jval_t *j_ic, *j_id, *j_req;
    int64_t sig_loaded[GRID_CELLS], wgt_loaded[GRID_CELLS];
    int64_t lean_theorems = 0;
    char lean_toolchain[64];
    computed_t comp;
    sbuf_t canon_recomp, canon_loaded;
    char sha_recomp[65], sha_loaded[65];
    int i, r, c;

    for (i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--dir") == 0 && i + 1 < argc) {
            base_dir = argv[++i];
        } else if (strcmp(argv[i], "--cert") == 0 && i + 1 < argc) {
            cert_arg = argv[++i];
        } else if (strcmp(argv[i], "--bench") == 0 && i + 1 < argc) {
            char *endp = NULL;
            errno = 0;
            bench_reps = strtol(argv[++i], &endp, 10);
            REQUIRE(errno == 0 && endp && *endp == '\0' && bench_reps > 0 && bench_reps <= 1000000L,
                    "invalid --bench repetition count");
        } else {
            fprintf(stderr, "Usage: %s [--dir DIR] [--cert FILE] [--bench REPS]\n", argv[0]);
            return 2;
        }
    }

    if (cert_arg) {
        REQUIRE(snprintf(cert_path, sizeof(cert_path), "%s", cert_arg) < (int)sizeof(cert_path),
                "cert path too long");
    } else {
        REQUIRE(snprintf(cert_path, sizeof(cert_path), "%s/certificate.json", base_dir) < (int)sizeof(cert_path),
                "cert path too long");
    }

    REQUIRE(audit_lean_dir(base_dir, &lean_theorems, lean_toolchain) == 0, "Lean source audit failed");

    cert_raw = read_file_all(cert_path, &cert_len);
    REQUIRE(cert_raw != NULL, "failed to read certificate.json");
    cert = parse_strict_json(cert_raw, cert_len);
    free(cert_raw);
    REQUIRE(cert != NULL && cert->type == J_OBJECT, "certificate.json is not a strict JSON object");

    j_sha = jobj_get(cert, "sha256");
    j_sig = jobj_get(cert, "signal");
    j_wgt = jobj_get(cert, "router");
    j_rad = jobj_get(cert, "clip_radius_sq");
    j_taint = jobj_get(cert, "taint");
    if (!j_sha || j_sha->type != J_STR || strlen(j_sha->sval) != 64U
        || !j_rad || j_rad->type != J_INT
        || !j_taint || j_taint->type != J_OBJECT) {
        jval_free(cert);
        REQUIRE(0, "missing or malformed top-level certificate fields");
    }
    j_ic = jobj_get(j_taint, "init_ctrl");
    j_id = jobj_get(j_taint, "init_data");
    j_req = jobj_get(j_taint, "req");
    if (!j_ic || j_ic->type != J_INT || !j_id || j_id->type != J_INT
        || !j_req || j_req->type != J_INT) {
        jval_free(cert);
        REQUIRE(0, "missing or malformed taint parameter fields");
    }

    if (extract_grid(j_sig, sig_loaded) != 0 || extract_grid(j_wgt, wgt_loaded) != 0) {
        jval_free(cert);
        return 1;
    }

    /* Confirm loaded inputs match the exact problem specification */
    for (r = 0; r < N; r++) {
        for (c = 0; c < N; c++) {
            if (sig_loaded[r * N + c] != signal_cell(r, c)
                || wgt_loaded[r * N + c] != router_cell(r, c)) {
                jval_free(cert);
                REQUIRE(0, "certificate signal/router grid diverges from problem definition");
            }
        }
    }
    if (j_rad->ival != EXPECTED_RADIUS_SQ
        || j_ic->ival != 0 || j_id->ival != 0 || j_req->ival != EXPECTED_REQ) {
        jval_free(cert);
        REQUIRE(0, "certificate input parameters diverge from problem definition");
    }

    /* Independently recompute all quantities strictly from the loaded inputs */
    if (recompute_all(sig_loaded, wgt_loaded, j_rad->ival,
                      j_ic->ival, j_id->ival, j_req->ival,
                      lean_theorems, lean_toolchain, &comp) != 0) {
        jval_free(cert);
        return 1;
    }

    sbuf_init(&canon_recomp);
    sbuf_init(&canon_loaded);
    build_canonical_payload_json(&comp, &canon_recomp);
    jval_serialize_canon(cert, &canon_loaded, true);
    if (canon_recomp.oom || canon_loaded.oom) {
        sbuf_free(&canon_recomp);
        sbuf_free(&canon_loaded);
        jval_free(cert);
        REQUIRE(0, "out of memory serializing canonical payload");
    }

    sha256_hex((const uint8_t *)canon_recomp.data, canon_recomp.len, sha_recomp);
    sha256_hex((const uint8_t *)canon_loaded.data, canon_loaded.len, sha_loaded);

    if (canon_recomp.len != canon_loaded.len
        || memcmp(canon_recomp.data, canon_loaded.data, canon_recomp.len) != 0
        || strcmp(sha_recomp, sha_loaded) != 0
        || strcmp(sha_recomp, j_sha->sval) != 0) {
        sbuf_free(&canon_recomp);
        sbuf_free(&canon_loaded);
        jval_free(cert);
        REQUIRE(0, "certificate payload or sha256 mismatch against recomputed values");
    }

    sbuf_free(&canon_recomp);
    sbuf_free(&canon_loaded);
    jval_free(cert);

    emit_report(&comp, sha_recomp);

    if (bench_reps > 0) {
        clock_t t0 = clock();
        int64_t first_cs = comp.checksum;
        long rep;
        for (rep = 0; rep < bench_reps; rep++) {
            computed_t run_c;
            REQUIRE(recompute_all(sig_loaded, wgt_loaded, EXPECTED_RADIUS_SQ,
                                  0, 0, EXPECTED_REQ,
                                  lean_theorems, lean_toolchain, &run_c) == 0,
                    "benchmark pass failed");
            REQUIRE(run_c.checksum == first_cs, "nondeterministic benchmark checksum");
        }
        {
            clock_t t1 = clock();
            double secs = (double)(t1 - t0) / (double)CLOCKS_PER_SEC;
            double ms = secs * 1000.0;
            double pps = (secs > 0.0) ? ((double)bench_reps / secs) : 0.0;
            printf("bench passes=%ld taint_sequences=%" PRId64
                   " elapsed_ms=%.2f passes_per_sec=%.1f checksum=%" PRId64 "\n",
                   bench_reps,
                   (int64_t)bench_reps * comp.taint.sequences_tested,
                   ms, pps, first_cs);
        }
    }

    return 0;
}
