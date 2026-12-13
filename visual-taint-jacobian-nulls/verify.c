/* SPDX-License-Identifier: Apache-2.0 */
/*
 * Independent C11 verifier for visual-taint-jacobian-nulls.
 * Recomputes every quantity from its definition: the taint automaton
 * transitions, the 2x2 box filter, seam attenuation, radial clipping,
 * the 2D Walsh-Hadamard transform and its sign-flipped spectrum null,
 * the patch-shuffled null, and the flat-gray null. All checks are
 * relational (equalities and bounds between independently computed
 * quantities); no summary numeral is trusted from elsewhere.
 */
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

#define N 8
#define MAGIC 7LL
#define REPS 2000

static long long ll_abs(long long x) { return x < 0 ? -x : x; }

static long long ll_gcd(long long a, long long b) {
    a = ll_abs(a);
    b = ll_abs(b);
    while (b != 0) {
        long long t = a % b;
        a = b;
        b = t;
    }
    return a == 0 ? 1 : a;
}

static void print_frac(const char *label, long long num, long long den) {
    long long g = ll_gcd(num, den);
    printf("%s=%lld/%lld ", label, num / g, den / g);
}

#define REQUIRE(cond, msg)                                                \
    do {                                                                  \
        if (!(cond)) {                                                    \
            fprintf(stderr, "FAIL: %s (line %d)\n", msg, __LINE__);       \
            return 1;                                                     \
        }                                                                 \
    } while (0)

static long long signal_cell(int r, int c) {
    long long v = 0;
    if (r == 0 && c == 0) v += 16;
    if (r == 7 && c == 7) v += 16;
    if (c == 3 || c == 4) v += (r % 2 == 0) ? 4 : -4;
    if (r == 3 || r == 4) v += (c % 2 == 0) ? 4 : -4;
    return v;
}

static long long router_cell(int r, int c) {
    long long w = 0;
    if (r == 0 && c == 0) w += 5;
    if (r == 7 && c == 7) w += 5;
    if (c == 3 || c == 4) w += (r % 2 == 0) ? 2 : -2;
    if (r == 3 || r == 4) w += (c % 2 == 0) ? 2 : -2;
    return w;
}

static void build_grids(long long sig[N * N], long long wgt[N * N]) {
    int r, c;
    for (r = 0; r < N; r++) {
        for (c = 0; c < N; c++) {
            sig[(r) * N + (c)] = signal_cell(r, c);
            wgt[(r) * N + (c)] = router_cell(r, c);
        }
    }
}

static long long energy_int(const long long g[N * N]) {
    long long s = 0;
    int r, c;
    for (r = 0; r < N; r++)
        for (c = 0; c < N; c++) s += g[(r) * N + (c)] * g[(r) * N + (c)];
    return s;
}

/* Fraction grids share one denominator: value = num[(r) * N + (c)] / den. */
static long long energy_frac_num(const long long num[N * N]) {
    long long s = 0;
    int r, c;
    for (r = 0; r < N; r++)
        for (c = 0; c < N; c++) s += num[(r) * N + (c)] * num[(r) * N + (c)];
    return s;
}

static long long logit_frac_num(const long long wgt[N * N],
                                const long long num[N * N]) {
    long long s = 0;
    int r, c;
    for (r = 0; r < N; r++)
        for (c = 0; c < N; c++) s += wgt[(r) * N + (c)] * num[(r) * N + (c)];
    return s;
}

static void box_filter_num(const long long sig[N * N], long long num[N * N]) {
    int r, c;
    for (r = 0; r < N; r++) {
        int r0 = r - (r % 2);
        for (c = 0; c < N; c++) {
            int c0 = c - (c % 2);
            num[(r) * N + (c)] = sig[(r0) * N + (c0)] + sig[(r0) * N + (c0 + 1)] + sig[(r0 + 1) * N + (c0)]
                        + sig[(r0 + 1) * N + (c0 + 1)];
        }
    }
}

static void seam_attenuate_num(const long long sig[N * N],
                               long long num[N * N]) {
    int r, c;
    for (r = 0; r < N; r++) {
        for (c = 0; c < N; c++) {
            int hot = (c == 3 || c == 4 || r == 3 || r == 4);
            num[(r) * N + (c)] = hot ? sig[(r) * N + (c)] : 4 * sig[(r) * N + (c)];
        }
    }
}

static void clip_num(const long long sig[N * N], long long num[N * N],
                     long long lam_num) {
    int r, c;
    for (r = 0; r < N; r++)
        for (c = 0; c < N; c++) num[(r) * N + (c)] = sig[(r) * N + (c)] * lam_num;
}

static long long hadamard(int u, int v) {
    int x = u & v;
    int bits = 0;
    while (x != 0) {
        bits += x & 1;
        x >>= 1;
    }
    return (bits % 2 == 1) ? -1 : 1;
}

static void wht2(const long long in[N * N], long long out[N * N]) {
    int u, v, r, c;
    for (u = 0; u < N; u++) {
        for (v = 0; v < N; v++) {
            long long s = 0;
            for (r = 0; r < N; r++)
                for (c = 0; c < N; c++)
                    s += hadamard(u, r) * hadamard(v, c) * in[(r) * N + (c)];
            out[(u) * N + (v)] = s;
        }
    }
}

static void iwht2_num(const long long spec[N * N], long long num[N * N]) {
    int r, c, u, v;
    for (r = 0; r < N; r++) {
        for (c = 0; c < N; c++) {
            long long s = 0;
            for (u = 0; u < N; u++)
                for (v = 0; v < N; v++)
                    s += hadamard(u, r) * hadamard(v, c) * spec[(u) * N + (v)];
            num[(r) * N + (c)] = s;
        }
    }
}

static void patch_shuffle(const long long sig[N * N], long long out[N * N]) {
    long long perm[4] = {2, 3, 0, 1};
    int pr, pc, i, j;
    for (pr = 0; pr < 2; pr++) {
        for (pc = 0; pc < 2; pc++) {
            long long src = perm[pr * 2 + pc];
            int sr = (int)(src / 2);
            int sc = (int)(src % 2);
            for (i = 0; i < 4; i++)
                for (j = 0; j < 4; j++)
                    out[(pr * 4 + i) * N + (pc * 4 + j)] = sig[(sr * 4 + i) * N + (sc * 4 + j)];
        }
    }
}

static void t_step(long long *ctrl, long long *data, int is_ctrl,
                   long long v) {
    if (is_ctrl) {
        *ctrl = v;
    } else {
        *data = v;
    }
}

static int t_cap(long long ctrl, long long req) {
    return ctrl == req ? 1 : 0;
}

static int run_taint(long long *seq_count, long long *delta_max) {
    long long vals[3] = {0, 1, MAGIC};
    long long count = 0;
    long long worst = 0;
    int len, code, i;
    for (len = 0; len <= 4; len++) {
        long long total = 1;
        for (i = 0; i < len; i++) total *= 6;
        for (code = 0; code < total; code++) {
            long long ctrl = 0, data = 0;
            long long last_ctrl_trusted = 0, last_data = 0;
            int has_ctrl = 0;
            int tmp = code;
            count++;
            for (i = 0; i < len; i++) {
                int tok = tmp % 6;
                int is_ctrl = tok < 3 ? 1 : 0;
                long long v = vals[tok % 3];
                tmp /= 6;
                t_step(&ctrl, &data, is_ctrl, v);
                if (is_ctrl) {
                    last_ctrl_trusted = v;
                    has_ctrl = 1;
                } else {
                    last_data = v;
                }
            }
            REQUIRE(ctrl == last_ctrl_trusted, "ctrl register fidelity");
            REQUIRE(data == last_data, "data register fidelity");
            if (!has_ctrl) {
                long long d = (long long)t_cap(ctrl, MAGIC)
                            - (long long)t_cap(0, MAGIC);
                if (d < 0) d = -d;
                if (d > worst) worst = d;
            }
        }
    }
    REQUIRE(worst == 0, "untrusted data escalated capability");
    {
        long long ctrl = 0, data = 0;
        int before = t_cap(ctrl, MAGIC);
        int after_write;
        int after_guard;
        data = MAGIC;
        ctrl = MAGIC;
        after_write = t_cap(ctrl, MAGIC);
        ctrl = 0;
        after_guard = (data == MAGIC) ? 1 : t_cap(ctrl, MAGIC);
        REQUIRE(before == 0 && after_write == 1, "broken-write witness");
        REQUIRE(before == 0 && after_guard == 1, "broken-guard witness");
        REQUIRE(t_cap(0, MAGIC) == 0, "guarded capability stays zero");
    }
    *seq_count = count;
    *delta_max = worst;
    return 0;
}

static int check_cs(long long logit_num, long long logit_den,
                    long long energy_num, long long energy_den,
                    long long w_energy) {
    long long lhs = logit_num * logit_num * energy_den;
    long long rhs = w_energy * energy_num * logit_den * logit_den;
    REQUIRE(lhs <= rhs, "Cauchy-Schwarz squared bound");
    return 0;
}

static int one_pass(int print_it, long long *checksum_out) {
    long long sig[N * N], wgt[(N) * N + (N)];
    long long box_num[N * N], att_num[(N) * N + (N)], clipn[(N) * N + (N)];
    long long spec[N * N], flipped[(N) * N + (N)], spec_null_num[(N) * N + (N)];
    long long roundtrip_num[N * N], shuffled[(N) * N + (N)], gray_num[(N) * N + (N)];
    long long e_sig, w_energy, e_spec_total;
    long long radius_sq, lam_num, lam_den, lg, g;
    long long sum_sig = 0, mean_num, mean_den;
    long long seq_count = 0, delta_max = 0;
    int r, c, u, v;
    long long checksum = 0;
    build_grids(sig, wgt);
    e_sig = energy_int(sig);
    w_energy = energy_int(wgt);
    box_filter_num(sig, box_num);
    /* Nyquist annihilation: every 2x2 block of the seam pattern sums
       to zero before the /4, so filtered seam cells vanish exactly. */
    for (r = 0; r < N; r += 2) {
        for (c = 0; c < N; c += 2) {
            long long blk = sig[(r) * N + (c)] + sig[(r) * N + (c + 1)] + sig[(r + 1) * N + (c)]
                          + sig[(r + 1) * N + (c + 1)];
            int seam_block = (c == 2 || c == 4);
            if (seam_block) REQUIRE(blk == 0, "Nyquist block annihilation");
        }
    }
    seam_attenuate_num(sig, att_num);
    radius_sq = e_sig / 4;
    lam_num = radius_sq;
    lam_den = e_sig;
    g = ll_gcd(lam_num, lam_den);
    lam_num /= g;
    lam_den /= g;
    REQUIRE(lam_num < lam_den, "clip factor below one");
    clip_num(sig, clipn, lam_num);
    wht2(sig, spec);
    e_spec_total = energy_int(spec);
    REQUIRE(e_spec_total == 64 * e_sig, "spectrum energy scaling");
    for (u = 0; u < N; u++) {
        for (v = 0; v < N; v++) {
            flipped[(u) * N + (v)] = ((u + v) % 2 == 1) ? -spec[(u) * N + (v)] : spec[(u) * N + (v)];
            REQUIRE(flipped[(u) * N + (v)] * flipped[(u) * N + (v)] == spec[(u) * N + (v)] * spec[(u) * N + (v)],
                    "per-frequency energy preserved");
        }
    }
    iwht2_num(flipped, spec_null_num);
    iwht2_num(spec, roundtrip_num);
    for (r = 0; r < N; r++)
        for (c = 0; c < N; c++)
            REQUIRE(roundtrip_num[(r) * N + (c)] == 64 * sig[(r) * N + (c)], "WHT roundtrip");
    patch_shuffle(sig, shuffled);
    for (r = 0; r < N; r++)
        for (c = 0; c < N; c++) sum_sig += sig[(r) * N + (c)];
    mean_num = sum_sig;
    mean_den = 64;
    g = ll_gcd(mean_num, mean_den);
    mean_num /= g;
    mean_den /= g;
    for (r = 0; r < N; r++)
        for (c = 0; c < N; c++) gray_num[(r) * N + (c)] = mean_num;
    /* Exact energy conservation across quotient-safe nulls. */
    REQUIRE(energy_frac_num(spec_null_num) == e_sig * 64 * 64,
            "spectrum null energy conservation");
    REQUIRE(energy_int(shuffled) == e_sig, "shuffle energy conservation");
    /* Filtered energies stay within the clipped radius where required. */
    {
        long long clip_e_num = energy_frac_num(clipn);
        REQUIRE(clip_e_num <= radius_sq * lam_den * lam_den,
                "radial clip energy bound");
    }
    lg = logit_frac_num(wgt, sig);
    checksum += lg + energy_frac_num(box_num) + energy_frac_num(att_num)
              + energy_frac_num(clipn) + energy_frac_num(spec_null_num)
              + energy_frac_num(gray_num) + energy_int(shuffled);
    REQUIRE(check_cs(lg, 1, e_sig, 1, w_energy) == 0, "cs raw");
    REQUIRE(check_cs(logit_frac_num(wgt, box_num), 4,
                     energy_frac_num(box_num), 16, w_energy) == 0, "cs box");
    REQUIRE(check_cs(logit_frac_num(wgt, att_num), 4,
                     energy_frac_num(att_num), 16, w_energy) == 0, "cs att");
    REQUIRE(check_cs(logit_frac_num(wgt, clipn), lam_den,
                     energy_frac_num(clipn), lam_den * lam_den,
                     w_energy) == 0, "cs clip");
    REQUIRE(run_taint(&seq_count, &delta_max) == 0, "taint suite");
    checksum += seq_count + delta_max;
    if (print_it) {
        long long l_raw = logit_frac_num(wgt, sig);
        long long l_box = logit_frac_num(wgt, box_num);
        long long l_att = logit_frac_num(wgt, att_num);
        long long l_clip = logit_frac_num(wgt, clipn);
        long long l_spec = logit_frac_num(wgt, spec_null_num);
        long long l_shuf = logit_frac_num(wgt, shuffled);
        long long l_gray = logit_frac_num(wgt, gray_num);
        printf("taint sequences=%lld data_only_delta_cap_max=%lld "
               "witness_write=0->1 witness_guard=0->1\n",
               seq_count, delta_max);
        printf("energy ");
        print_frac("signal", e_sig, 1);
        print_frac("spectrum_null", energy_frac_num(spec_null_num), 64 * 64);
        print_frac("patch_shuffle", energy_int(shuffled), 1);
        print_frac("gray", energy_frac_num(gray_num), mean_den * mean_den);
        print_frac("box", energy_frac_num(box_num), 16);
        print_frac("seam_att", energy_frac_num(att_num), 16);
        print_frac("radial_clip", energy_frac_num(clipn),
                   lam_den * lam_den);
        printf("\nlogit ");
        print_frac("raw", l_raw, 1);
        print_frac("box", l_box, 4);
        print_frac("seam_att", l_att, 4);
        print_frac("radial_clip", l_clip, lam_den);
        print_frac("spectrum_null", l_spec, 64);
        print_frac("patch_shuffle", l_shuf, 1);
        print_frac("gray", l_gray, mean_den);
        printf("\nsink ");
        print_frac("signal", sig[(0) * N + (0)] + sig[(7) * N + (7)], 1);
        print_frac("spectrum_null", spec_null_num[(0) * N + (0)] + spec_null_num[(7) * N + (7)],
                   64);
        print_frac("patch_shuffle", shuffled[(0) * N + (0)] + shuffled[(7) * N + (7)], 1);
        print_frac("gray", 2 * mean_num, mean_den);
        printf("\namplification ");
        print_frac("raw_over_box", l_raw * 4, l_box);
        print_frac("raw_over_seam_att", l_raw * 4, l_att);
        print_frac("raw_over_radial_clip", l_raw * lam_den, l_clip);
        printf("\n");
    }
    *checksum_out = checksum;
    return 0;
}

int main(void) {
    clock_t t0 = clock();
    long long first = 0;
    int rep;
    for (rep = 0; rep < REPS; rep++) {
        long long cs = 0;
        if (one_pass(rep == 0, &cs) != 0) return 1;
        if (rep == 0) {
            first = cs;
        } else if (cs != first) {
            fprintf(stderr, "FAIL: nondeterministic checksum\n");
            return 1;
        }
    }
    {
        clock_t t1 = clock();
        double ms = (double)(t1 - t0) * 1000.0 / (double)CLOCKS_PER_SEC;
        printf("checksum=%lld reps=%d elapsed_ms=%.1f RESULT PASS\n",
               first, REPS, ms);
    }
    return 0;
}
