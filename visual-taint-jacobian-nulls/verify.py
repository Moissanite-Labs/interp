#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Exact verifier for visual-to-router taint non-interference, Jacobian seam
bounds, and spectrum-matched nulls.

Pure standard library (fractions, hashlib, json, sys). All arithmetic is
exact integer or rational. Exit code 0 and the RESULT PASS line appear only
when every check holds; any failure raises RuntimeError.
"""

from fractions import Fraction
import hashlib
import json
import sys

SCHEMA = "visual_taint_jacobian_nulls_v1"
N = 8
MAGIC = 7
LEAN_FILES = (
    "lean/VisualTaint/ZZ.lean",
    "lean/VisualTaint/Taint.lean",
    "lean/VisualTaint/JacobianSeam.lean",
    "lean/VisualTaint/NullTomography.lean",
)
LEAN_FORBIDDEN = ("sorry", "native_decide", "Classical.choice", "Decidable.em")


def check(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def frac_pair(fr):
    check(type(fr) is Fraction, "expected Fraction value")
    return [fr.numerator, fr.denominator]


def pair_frac(p):
    check(type(p) is list and len(p) == 2, "bad fraction pair shape")
    check(type(p[0]) is int and type(p[1]) is int, "bad fraction pair types")
    check(p[1] > 0, "bad fraction denominator")
    return Fraction(p[0], p[1])


def signal_cell(r, c):
    v = 0
    if r == 0 and c == 0:
        v += 16
    if r == 7 and c == 7:
        v += 16
    if c == 3 or c == 4:
        v += 4 if r % 2 == 0 else -4
    if r == 3 or r == 4:
        v += 4 if c % 2 == 0 else -4
    return v


def router_cell(r, c):
    w = 0
    if r == 0 and c == 0:
        w += 5
    if r == 7 and c == 7:
        w += 5
    if c == 3 or c == 4:
        w += 2 if r % 2 == 0 else -2
    if r == 3 or r == 4:
        w += 2 if c % 2 == 0 else -2
    return w


def build_grid(fn):
    return [[fn(r, c) for c in range(N)] for r in range(N)]


def energy_of(grid):
    total = Fraction(0)
    for row in grid:
        for v in row:
            total += Fraction(v) * Fraction(v)
    return total


def logit_of(router, grid):
    total = Fraction(0)
    for r in range(N):
        for c in range(N):
            total += Fraction(router[r][c]) * Fraction(grid[r][c])
    return total


def sink_of(grid):
    return Fraction(grid[0][0]) + Fraction(grid[7][7])


def box_filter(grid):
    out = []
    for r in range(N):
        row = []
        r0 = r - (r % 2)
        for c in range(N):
            c0 = c - (c % 2)
            s = Fraction(grid[r0][c0]) + Fraction(grid[r0][c0 + 1])
            s += Fraction(grid[r0 + 1][c0]) + Fraction(grid[r0 + 1][c0 + 1])
            row.append(s / 4)
        out.append(row)
    return out


def seam_attenuate(grid):
    out = []
    for r in range(N):
        row = []
        for c in range(N):
            v = Fraction(grid[r][c])
            if c == 3 or c == 4 or r == 3 or r == 4:
                v = v / 4
            row.append(v)
        out.append(row)
    return out


def radial_clip(grid, radius_sq):
    e = energy_of(grid)
    check(e > 0, "clip needs positive energy")
    lam = Fraction(radius_sq) / e
    check(lam < 1, "clip radius must shrink the signal")
    out = [[Fraction(grid[r][c]) * lam for c in range(N)] for r in range(N)]
    check(energy_of(out) <= Fraction(radius_sq), "clip energy bound violated")
    return out, lam


def hadamard(u, v):
    bits = bin(u & v).count("1")
    return -1 if bits % 2 == 1 else 1


def wht2(grid):
    out = []
    for u in range(N):
        row = []
        for v in range(N):
            s = 0
            for r in range(N):
                for c in range(N):
                    s += hadamard(u, r) * hadamard(v, c) * grid[r][c]
            row.append(s)
        out.append(row)
    return out


def iwht2(spec):
    out = []
    for r in range(N):
        row = []
        for c in range(N):
            s = 0
            for u in range(N):
                for v in range(N):
                    s += hadamard(u, r) * hadamard(v, c) * spec[u][v]
            row.append(Fraction(s, 64))
        out.append(row)
    return out


def spectrum_null(signal):
    spec = wht2(signal)
    flipped = []
    for u in range(N):
        row = []
        for v in range(N):
            if (u + v) % 2 == 1:
                row.append(-spec[u][v])
            else:
                row.append(spec[u][v])
        flipped.append(row)
    per_freq_ok = True
    for u in range(N):
        for v in range(N):
            if flipped[u][v] * flipped[u][v] != spec[u][v] * spec[u][v]:
                per_freq_ok = False
    check(per_freq_ok, "spectrum null must preserve per-frequency energy")
    spatial = iwht2(flipped)
    roundtrip = iwht2(spec)
    for r in range(N):
        for c in range(N):
            check(roundtrip[r][c] == Fraction(signal[r][c]),
                  "WHT roundtrip must reproduce the signal")
    return spatial, spec


def patch_shuffle(signal):
    perm = [2, 3, 0, 1]
    out = [[0 for _ in range(N)] for _ in range(N)]
    for pr in range(2):
        for pc in range(2):
            dst = pr * 2 + pc
            src = perm[dst]
            sr = src // 2
            sc = src % 2
            for i in range(4):
                for j in range(4):
                    out[pr * 4 + i][pc * 4 + j] = signal[sr * 4 + i][sc * 4 + j]
    return out


def gray_grid(signal):
    total = Fraction(0)
    for row in signal:
        for v in row:
            total += Fraction(v)
    mean = total / 64
    grid = [[mean for _ in range(N)] for _ in range(N)]
    return grid, mean


def step(state, kind, val):
    ctrl = state[0]
    data = state[1]
    if kind == "C":
        return (val, data)
    return (ctrl, val)


def step_broken_write(state, kind, val):
    if kind == "C":
        return (val, state[1])
    return (val, val)


def cap_of(state, req):
    return 1 if state[0] == req else 0


def cap_broken_guard(state, req):
    return 1 if state[0] == req or state[1] == req else 0


def run_taint_exhaustive():
    alphabet = [("C", 0), ("C", 1), ("C", MAGIC),
                ("D", 0), ("D", 1), ("D", MAGIC)]
    init = (0, 0)
    seqs = []

    def gen(prefix, depth):
        seqs.append(list(prefix))
        if depth == 4:
            return
        for tok in alphabet:
            prefix.append(tok)
            gen(prefix, depth + 1)
            prefix.pop()

    gen([], 0)
    max_delta = 0
    fidelity_ok = True
    for seq in seqs:
        state = init
        last_trusted = init[0]
        last_data = init[1]
        for kind, val in seq:
            state = step(state, kind, val)
            if kind == "C":
                last_trusted = val
            else:
                last_data = val
        if state[0] != last_trusted:
            fidelity_ok = False
        if state[1] != last_data:
            fidelity_ok = False
        delta = cap_of(state, MAGIC) - cap_of(init, MAGIC)
        if delta < 0:
            delta = -delta
        if seq and seq[-1][0] == "D":
            only_data_delta = abs(cap_of(state, MAGIC) - cap_of(init, MAGIC))
            if only_data_delta > max_delta and last_trusted == init[0]:
                max_delta = only_data_delta
    data_only_delta = 0
    for seq in seqs:
        has_ctrl = False
        for kind, val in seq:
            if kind == "C":
                has_ctrl = True
        if has_ctrl:
            continue
        state = init
        for kind, val in seq:
            state = step(state, kind, val)
        d = cap_of(state, MAGIC) - cap_of(init, MAGIC)
        if d < 0:
            d = -d
        if d > data_only_delta:
            data_only_delta = d
    check(fidelity_ok, "taint fidelity invariant violated")
    check(data_only_delta == 0, "untrusted data escalated capability")
    init_state = (0, 0)
    before = cap_of(init_state, MAGIC)
    bw = step_broken_write(init_state, "D", MAGIC)
    witness_write = [before, cap_of(bw, MAGIC)]
    bg_state = step(init_state, "D", MAGIC)
    witness_guard = [before, cap_broken_guard(bg_state, MAGIC)]
    check(witness_write == [0, 1], "broken-write witness must flip 0 to 1")
    check(witness_guard == [0, 1], "broken-guard witness must flip 0 to 1")
    check(cap_of(bg_state, MAGIC) == 0, "guarded cap must stay 0")
    return {
        "sequences_tested": len(seqs),
        "data_only_delta_cap_max": data_only_delta,
        "fidelity_ok": fidelity_ok,
        "witness_broken_write": witness_write,
        "witness_broken_guard": witness_guard,
        "init_ctrl": init[0],
        "init_data": init[1],
        "req": MAGIC,
    }


def script_dir():
    path = __file__
    idx = path.rfind("/")
    if idx < 0:
        return "."
    return path[:idx]


def read_text(path):
    handle = open(path, "r", encoding="utf-8")
    try:
        return handle.read()
    finally:
        handle.close()


def count_lean_theorems():
    total = 0
    base = script_dir()
    for rel in LEAN_FILES:
        text = read_text(base + "/" + rel)
        for bad in LEAN_FORBIDDEN:
            check(bad not in text, "forbidden Lean token present: " + bad)
        for line in text.splitlines():
            if line.startswith("theorem "):
                total += 1
    check(total >= 28, "Lean theorem count below 28")
    return total


def build_payload():
    signal = build_grid(signal_cell)
    router = build_grid(router_cell)
    boxed = box_filter(signal)
    attenuated = seam_attenuate(signal)
    clipped, lam = radial_clip(signal, 256)
    spec_null, spec = spectrum_null(signal)
    shuffled = patch_shuffle(signal)
    gray, gray_mean = gray_grid(signal)
    e_sig = energy_of(signal)
    e_spec = energy_of(spec_null)
    e_shuf = energy_of(shuffled)
    e_gray = energy_of(gray)
    check(e_sig == e_spec, "spectrum null energy must equal signal energy")
    check(e_sig == e_shuf, "shuffle null energy must equal signal energy")
    check(energy_of([[Fraction(v) for v in row] for row in spec]) == 64 * e_sig,
          "WHT spectrum energy must be 64 times spatial energy")
    l_raw = logit_of(router, signal)
    l_box = logit_of(router, boxed)
    l_att = logit_of(router, attenuated)
    l_clip = logit_of(router, clipped)
    l_spec = logit_of(router, spec_null)
    l_shuf = logit_of(router, shuffled)
    l_gray = logit_of(router, gray)
    w_energy = energy_of(router)
    seam_e = Fraction(0)
    for r in range(N):
        for c in range(N):
            if c == 3 or c == 4 or r == 3 or r == 4:
                seam_e += Fraction(signal[r][c]) * Fraction(signal[r][c])
    sink_e = Fraction(signal[0][0] * signal[0][0] + signal[7][7] * signal[7][7])
    bounds = {}
    for name,lg,gr in (("raw", l_raw, signal), ("box", l_box, boxed),
                       ("seam_att", l_att, attenuated),
                       ("radial_clip", l_clip, clipped)):
        bnd = w_energy * energy_of(gr)
        check(lg * lg <= bnd, "Cauchy-Schwarz squared bound violated: " + name)
        bounds[name] = {
            "logit_sq": frac_pair(lg * lg),
            "cs_sq_bound": frac_pair(bnd),
            "holds": lg * lg <= bnd,
        }
    payload = {
        "schema": SCHEMA,
        "grid_n": N,
        "signal": signal,
        "router": router,
        "energies": {
            "signal": frac_pair(e_sig),
            "spectrum_null": frac_pair(e_spec),
            "patch_shuffle": frac_pair(e_shuf),
            "gray": frac_pair(e_gray),
            "box": frac_pair(energy_of(boxed)),
            "seam_att": frac_pair(energy_of(attenuated)),
            "radial_clip": frac_pair(energy_of(clipped)),
            "router": frac_pair(w_energy),
            "seam_cells": frac_pair(seam_e),
            "sink_cells": frac_pair(sink_e),
            "spectrum_total": frac_pair(energy_of(spec)),
        },
        "logits": {
            "raw": frac_pair(l_raw),
            "box": frac_pair(l_box),
            "seam_att": frac_pair(l_att),
            "radial_clip": frac_pair(l_clip),
            "spectrum_null": frac_pair(l_spec),
            "patch_shuffle": frac_pair(l_shuf),
            "gray": frac_pair(l_gray),
        },
        "sink_scores": {
            "signal": frac_pair(sink_of(signal)),
            "box": frac_pair(sink_of(boxed)),
            "seam_att": frac_pair(sink_of(attenuated)),
            "radial_clip": frac_pair(sink_of(clipped)),
            "spectrum_null": frac_pair(sink_of(spec_null)),
            "patch_shuffle": frac_pair(sink_of(shuffled)),
            "gray": frac_pair(sink_of(gray)),
        },
        "cs_bounds": bounds,
        "amplification": {
            "raw_over_box": frac_pair(l_raw / l_box),
            "raw_over_seam_att": frac_pair(l_raw / l_att),
            "raw_over_radial_clip": frac_pair(l_raw / l_clip),
        },
        "clip_lambda": frac_pair(lam),
        "clip_radius_sq": 256,
        "gray_mean": frac_pair(gray_mean),
        "taint": run_taint_exhaustive(),
        "lean_theorems": count_lean_theorems(),
        "lean_toolchain": "leanprover/lean4:v4.36.0",
    }
    return payload


def canonical_hash(payload):
    text = json.dumps(payload, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def deep_copy(obj):
    return json.loads(json.dumps(obj))


def strict_equal(a, b):
    if type(a) is not type(b):
        return False
    if type(a) is dict:
        if sorted(a.keys()) != sorted(b.keys()):
            return False
        for k in a:
            if not strict_equal(a[k], b[k]):
                return False
        return True
    if type(a) is list:
        if len(a) != len(b):
            return False
        for i in range(len(a)):
            if not strict_equal(a[i], b[i]):
                return False
        return True
    return a == b


def validate_cert(cert):
    errors = []
    if type(cert) is not dict:
        return ["cert-not-dict"]
    if "sha256" not in cert:
        return ["missing-sha256"]
    sha = cert["sha256"]
    payload = {}
    for k in cert:
        if k != "sha256":
            payload[k] = cert[k]
    if type(sha) is not str:
        errors.append("sha-not-str")
    elif sha != canonical_hash(payload):
        errors.append("sha-mismatch")
    expected = build_payload()
    if not strict_equal(payload, expected):
        errors.append("payload-mismatch")
    return errors


def collect_leaf_paths(obj, prefix, out):
    if type(obj) is dict:
        for k in sorted(obj.keys()):
            collect_leaf_paths(obj[k], prefix + [k], out)
    elif type(obj) is list:
        for i in range(len(obj)):
            collect_leaf_paths(obj[i], prefix + [i], out)
    else:
        out.append(prefix)


def get_at(obj, path):
    cur = obj
    for p in path:
        cur = cur[p]
    return cur


def set_at(obj, path, val):
    cur = obj
    for p in path[:-1]:
        cur = cur[p]
    cur[path[-1]] = val


def mutate_value(val):
    if type(val) is bool:
        return not val
    if type(val) is int:
        return val + 1
    if type(val) is str:
        return val + "X"
    return None


def run_mutation_suite(cert):
    total = 0
    killed = 0
    classes = set()
    paths = []
    collect_leaf_paths(cert, [], paths)
    for path in paths:
        if path and path[0] == "sha256":
            continue
        val = get_at(cert, path)
        new_val = mutate_value(val)
        if new_val is None:
            continue
        forging = path[0]
        mutant = deep_copy(cert)
        set_at(mutant, path, new_val)
        total += 1
        classes.add(forging)
        if validate_cert(mutant):
            killed += 1
        mutant2 = deep_copy(cert)
        set_at(mutant2, path, new_val)
        payload2 = {}
        for k in mutant2:
            if k != "sha256":
                payload2[k] = mutant2[k]
        mutant2["sha256"] = canonical_hash(payload2)
        total += 1
        classes.add("forged-valid-sha")
        if validate_cert(mutant2):
            killed += 1
    extras = []
    m = deep_copy(cert)
    m["sha256"] = "0" * 64
    extras.append(m)
    m = deep_copy(cert)
    del m["logits"]
    extras.append(m)
    m = deep_copy(cert)
    m["extra_key"] = 1
    extras.append(m)
    m = deep_copy(cert)
    m["grid_n"] = True
    extras.append(m)
    m = deep_copy(cert)
    m.pop("sha256")
    extras.append(m)
    m = deep_copy(cert)
    m["energies"]["signal"] = "1024"
    extras.append(m)
    m = deep_copy(cert)
    m["taint"]["data_only_delta_cap_max"] = 1
    extras.append(m)
    m = deep_copy(cert)
    m["lean_theorems"] = m["lean_theorems"] + 5
    extras.append(m)
    for mutant in extras:
        total += 1
        classes.add("structural")
        if validate_cert(mutant):
            killed += 1
    return total, killed, total - killed, len(classes)


def fmt(fr):
    return str(fr.numerator) + "/" + str(fr.denominator)


def main():
    payload = build_payload()
    cert = {}
    for k in payload:
        cert[k] = payload[k]
    cert["sha256"] = canonical_hash(payload)
    out_path = script_dir() + "/certificate.json"
    text = json.dumps(cert, sort_keys=True, indent=2) + "\n"
    handle = open(out_path, "w", encoding="utf-8", newline="\n")
    handle.write(text)
    handle.close()
    loaded = json.loads(read_text(out_path))
    errors = validate_cert(loaded)
    check(not errors, "certificate validation failed: " + repr(errors))
    total, killed, false_accepts, n_classes = run_mutation_suite(loaded)
    check(false_accepts == 0, "mutation suite had false accepts")
    check(total >= 64, "mutation suite below 64 mutants")
    check(n_classes >= 6, "mutation suite below 6 tamper classes")
    taint = payload["taint"]
    print("visual-taint-jacobian-nulls verify schema=" + SCHEMA)
    print("taint sequences=" + str(taint["sequences_tested"])
          + " data_only_delta_cap_max=" + str(taint["data_only_delta_cap_max"])
          + " fidelity=" + ("ok" if taint["fidelity_ok"] else "bad")
          + " witness_write=0->1 witness_guard=0->1")
    print("energy signal=" + fmt(pair_frac(payload["energies"]["signal"]))
          + " spectrum_null=" + fmt(pair_frac(payload["energies"]["spectrum_null"]))
          + " patch_shuffle=" + fmt(pair_frac(payload["energies"]["patch_shuffle"]))
          + " gray=" + fmt(pair_frac(payload["energies"]["gray"])))
    print("logit raw=" + fmt(pair_frac(payload["logits"]["raw"]))
          + " box=" + fmt(pair_frac(payload["logits"]["box"]))
          + " seam_att=" + fmt(pair_frac(payload["logits"]["seam_att"]))
          + " radial_clip=" + fmt(pair_frac(payload["logits"]["radial_clip"]))
          + " spectrum_null=" + fmt(pair_frac(payload["logits"]["spectrum_null"]))
          + " patch_shuffle=" + fmt(pair_frac(payload["logits"]["patch_shuffle"]))
          + " gray=" + fmt(pair_frac(payload["logits"]["gray"])))
    print("sink signal=" + fmt(pair_frac(payload["sink_scores"]["signal"]))
          + " spectrum_null=" + fmt(pair_frac(payload["sink_scores"]["spectrum_null"]))
          + " patch_shuffle=" + fmt(pair_frac(payload["sink_scores"]["patch_shuffle"]))
          + " gray=" + fmt(pair_frac(payload["sink_scores"]["gray"])))
    print("amplification raw/box=" + fmt(pair_frac(payload["amplification"]["raw_over_box"]))
          + " raw/seam_att=" + fmt(pair_frac(payload["amplification"]["raw_over_seam_att"]))
          + " raw/radial_clip=" + fmt(pair_frac(payload["amplification"]["raw_over_radial_clip"])))
    print("cs_sq_bound raw=" + fmt(pair_frac(payload["cs_bounds"]["raw"]["cs_sq_bound"]))
          + " box=" + fmt(pair_frac(payload["cs_bounds"]["box"]["cs_sq_bound"]))
          + " seam_att=" + fmt(pair_frac(payload["cs_bounds"]["seam_att"]["cs_sq_bound"]))
          + " radial_clip=" + fmt(pair_frac(payload["cs_bounds"]["radial_clip"]["cs_sq_bound"])))
    print("lean theorems=" + str(payload["lean_theorems"])
          + " toolchain=" + payload["lean_toolchain"])
    print("mutants total=" + str(total) + " killed=" + str(killed)
          + " false_accepts=" + str(false_accepts)
          + " tamper_classes=" + str(n_classes))
    print("sha256=" + cert["sha256"])
    print("RESULT PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())

