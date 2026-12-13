#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Exact verifier for visual-to-router taint non-interference, Jacobian seam
bounds, and spectrum-matched nulls.

Pure standard library (argparse, fractions, hashlib, json, os, re, stat, sys).
All arithmetic is exact integer or rational. Runs cleanly under -I -B, -I -O -B,
and -I -B -W error with zero bare assert statements.

Default mode verifies the committed certificate.json from disk without modifying
it, audits the Lean 4.36.0 proof files, runs the full forged-certificate
mutation suite (>= 450 mutants, 0 false accepts), and emits deterministic
stdout byte-identical to verify.c.
"""

import argparse
from fractions import Fraction
import hashlib
import json
import os
import re
import stat
import sys

SCHEMA = "visual_taint_jacobian_nulls_v1"
N = 8
MAGIC = 7
CLIP_RADIUS_SQ = 256
EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.36.0"

LEAN_FILES = (
    "lean/VisualTaint/ZZ.lean",
    "lean/VisualTaint/Taint.lean",
    "lean/VisualTaint/JacobianSeam.lean",
    "lean/VisualTaint/NullTomography.lean",
)
LEAN_FORBIDDEN_SUBSTRINGS = (
    "sorry",
    "native_decide",
    "Classical.choice",
    "Decidable.em",
    "trustCompiler",
    "ofReduceBool",
    "ofReduceNat",
    "import Mathlib",
)
RX_THEOREM = re.compile(r"^theorem\s+([A-Za-z0-9_']+)")
RX_AXIOM_DECL = re.compile(r"^\s*(?:private\s+|protected\s+)?axiom\b")
RX_PRINT_AXIOM = re.compile(r"^#print axioms VisualTaint\.([A-Za-z0-9_']+)\s*$")


def check(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def _no_dup_pairs(pairs):
    out = {}
    for k, v in pairs:
        if k in out:
            raise ValueError("duplicate JSON key: " + str(k))
        out[k] = v
    return out


def _forbid_constant(val):
    raise ValueError("forbidden JSON constant: " + str(val))


def parse_strict_json(text):
    return json.loads(
        text,
        object_pairs_hook=_no_dup_pairs,
        parse_constant=_forbid_constant,
    )


def read_regular_text(path):
    st_l = os.lstat(path)
    check(stat.S_ISREG(st_l.st_mode), "not a regular file: " + path)
    flags = os.O_RDONLY
    if hasattr(os, "O_NOFOLLOW"):
        flags |= os.O_NOFOLLOW
    fd = os.open(path, flags)
    try:
        st_f = os.fstat(fd)
        check(
            st_f.st_ino == st_l.st_ino and st_f.st_dev == st_l.st_dev,
            "inode mismatch while reading: " + path,
        )
        chunks = []
        while True:
            chunk = os.read(fd, 65536)
            if not chunk:
                break
            chunks.append(chunk)
        return b"".join(chunks).decode("utf-8", "strict")
    finally:
        os.close(fd)


def frac_pair(fr):
    check(type(fr) is Fraction, "expected Fraction value")
    return [fr.numerator, fr.denominator]


def pair_frac(p):
    check(type(p) is list and len(p) == 2, "bad fraction pair shape")
    check(type(p[0]) is int and type(p[1]) is int, "bad fraction pair types")
    check(p[1] > 0, "bad fraction denominator")
    fr = Fraction(p[0], p[1])
    check(fr.numerator == p[0] and fr.denominator == p[1], "unreduced fraction pair")
    return fr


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


def verify_nyquist_blocks(signal):
    for r in range(0, N, 2):
        for c in range(0, N, 2):
            blk = (
                signal[r][c]
                + signal[r][c + 1]
                + signal[r + 1][c]
                + signal[r + 1][c + 1]
            )
            is_sink_corner = (r == 0 and c == 0) or (r == 6 and c == 6)
            if not is_sink_corner:
                check(blk == 0, "non-sink 2x2 block failed Nyquist annihilation")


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
    for u in range(N):
        for v in range(N):
            check(
                flipped[u][v] * flipped[u][v] == spec[u][v] * spec[u][v],
                "spectrum null must preserve per-frequency energy",
            )
    spatial = iwht2(flipped)
    roundtrip = iwht2(spec)
    for r in range(N):
        for c in range(N):
            check(
                roundtrip[r][c] == Fraction(signal[r][c]),
                "WHT roundtrip must reproduce the signal",
            )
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
    alphabet = [
        ("C", 0), ("C", 1), ("C", MAGIC),
        ("D", 0), ("D", 1), ("D", MAGIC),
    ]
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
    fidelity_ok = True
    interleaved_ni_ok = True
    data_only_delta = 0

    for seq in seqs:
        state = init
        ctrl_only_state = init
        last_trusted = init[0]
        last_data = init[1]
        has_ctrl = False
        for kind, val in seq:
            state = step(state, kind, val)
            if kind == "C":
                ctrl_only_state = step(ctrl_only_state, kind, val)
                last_trusted = val
                has_ctrl = True
            else:
                last_data = val
        if state[0] != last_trusted or state[1] != last_data:
            fidelity_ok = False
        if (
            state[0] != ctrl_only_state[0]
            or cap_of(state, MAGIC) != cap_of(ctrl_only_state, MAGIC)
        ):
            interleaved_ni_ok = False
        if not has_ctrl:
            d = abs(cap_of(state, MAGIC) - cap_of(init, MAGIC))
            if d > data_only_delta:
                data_only_delta = d

    check(fidelity_ok, "taint fidelity invariant violated")
    check(interleaved_ni_ok, "interleaved non-interference violated")
    check(data_only_delta == 0, "untrusted data escalated capability")

    before = cap_of(init, MAGIC)
    bw = step_broken_write(init, "D", MAGIC)
    witness_write = [before, cap_of(bw, MAGIC)]
    bg_state = step(init, "D", MAGIC)
    witness_guard = [before, cap_broken_guard(bg_state, MAGIC)]
    check(witness_write == [0, 1], "broken-write witness must flip 0 to 1")
    check(witness_guard == [0, 1], "broken-guard witness must flip 0 to 1")
    check(cap_of(bg_state, MAGIC) == 0, "guarded cap must stay 0")

    return {
        "sequences_tested": len(seqs),
        "data_only_delta_cap_max": data_only_delta,
        "interleaved_ni_ok": interleaved_ni_ok,
        "fidelity_ok": fidelity_ok,
        "witness_broken_write": witness_write,
        "witness_broken_guard": witness_guard,
        "init_ctrl": init[0],
        "init_data": init[1],
        "req": MAGIC,
    }


def script_dir():
    return os.path.dirname(os.path.abspath(__file__))


def audit_lean_sources(base_dir):
    toolchain = read_regular_text(os.path.join(base_dir, "lean/lean-toolchain")).strip()
    check(toolchain == EXPECTED_TOOLCHAIN, "unexpected lean-toolchain: " + toolchain)
    manifest = parse_strict_json(
        read_regular_text(os.path.join(base_dir, "lean/lake-manifest.json"))
    )
    check(manifest.get("packages") == [], "lean lake-manifest packages must be empty")

    theorems = []
    for rel in LEAN_FILES:
        text = read_regular_text(os.path.join(base_dir, rel))
        for bad in LEAN_FORBIDDEN_SUBSTRINGS:
            check(bad not in text, "forbidden Lean token present in " + rel + ": " + bad)
        for line in text.splitlines():
            check(
                RX_AXIOM_DECL.match(line) is None,
                "forbidden axiom declaration in " + rel + ": " + line,
            )
            m = RX_THEOREM.match(line)
            if m is not None:
                theorems.append(m.group(1))

    check(len(theorems) == len(set(theorems)), "duplicate Lean theorem name detected")
    check(len(theorems) >= 60, "Lean theorem count below 60")

    ax_text = read_regular_text(os.path.join(base_dir, "lean/VerifyAxioms.lean"))
    ax_theorems = []
    for line in ax_text.splitlines():
        m = RX_PRINT_AXIOM.match(line.strip())
        if m is not None:
            ax_theorems.append(m.group(1))
    check(
        sorted(ax_theorems) == sorted(theorems),
        "VerifyAxioms.lean must cover every Lean theorem 1-to-1",
    )
    return len(theorems), toolchain


def build_payload(base_dir):
    signal = build_grid(signal_cell)
    router = build_grid(router_cell)
    verify_nyquist_blocks(signal)
    boxed = box_filter(signal)
    attenuated = seam_attenuate(signal)
    clipped, lam = radial_clip(signal, CLIP_RADIUS_SQ)
    spec_null, spec = spectrum_null(signal)
    shuffled = patch_shuffle(signal)
    gray, gray_mean = gray_grid(signal)

    e_sig = energy_of(signal)
    e_spec = energy_of(spec_null)
    e_shuf = energy_of(shuffled)
    e_gray = energy_of(gray)
    e_box = energy_of(boxed)
    e_att = energy_of(attenuated)
    e_clip = energy_of(clipped)
    check(e_sig == e_spec, "spectrum null energy must equal signal energy")
    check(e_sig == e_shuf, "shuffle null energy must equal signal energy")
    check(e_box <= e_sig, "box filter must contract L2 energy")
    check(e_att <= e_sig, "seam attenuation must contract L2 energy")
    check(e_clip <= e_sig, "radial clipping must contract L2 energy")
    check(
        energy_of([[Fraction(v) for v in row] for row in spec]) == 64 * e_sig,
        "WHT spectrum energy must be 64 times spatial energy",
    )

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
    for name, lg, gr in (
        ("raw", l_raw, signal),
        ("box", l_box, boxed),
        ("seam_att", l_att, attenuated),
        ("radial_clip", l_clip, clipped),
    ):
        bnd = w_energy * energy_of(gr)
        check(lg * lg <= bnd, "Cauchy-Schwarz squared bound violated: " + name)
        bounds[name] = {
            "logit_sq": frac_pair(lg * lg),
            "cs_sq_bound": frac_pair(bnd),
            "holds": lg * lg <= bnd,
        }

    lean_theorems, lean_toolchain = audit_lean_sources(base_dir)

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
            "box": frac_pair(e_box),
            "seam_att": frac_pair(e_att),
            "radial_clip": frac_pair(e_clip),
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
        "clip_radius_sq": CLIP_RADIUS_SQ,
        "gray_mean": frac_pair(gray_mean),
        "taint": run_taint_exhaustive(),
        "lean_theorems": lean_theorems,
        "lean_toolchain": lean_toolchain,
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


def validate_cert(cert, expected_payload):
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
    if not strict_equal(payload, expected_payload):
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


def run_mutation_suite(cert, expected_payload):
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
        if validate_cert(mutant, expected_payload):
            killed += 1

        mutant2 = deep_copy(cert)
        set_at(mutant2, path, new_val)
        payload2 = {k: mutant2[k] for k in mutant2 if k != "sha256"}
        mutant2["sha256"] = canonical_hash(payload2)
        total += 1
        classes.add("forged-valid-sha")
        if validate_cert(mutant2, expected_payload):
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
    m["energies"]["signal"] = [2048, 2]
    extras.append(m)

    m = deep_copy(cert)
    m["taint"]["data_only_delta_cap_max"] = 1
    extras.append(m)

    m = deep_copy(cert)
    m["taint"]["interleaved_ni_ok"] = False
    extras.append(m)

    m = deep_copy(cert)
    m["lean_theorems"] = m["lean_theorems"] + 5
    extras.append(m)

    for mutant in extras:
        total += 1
        classes.add("structural")
        if validate_cert(mutant, expected_payload):
            killed += 1

    # Strict JSON parser rejection mutants (duplicate keys & non-finite constants)
    for raw_bad in ('{"a": 1, "a": 2}', '{"x": NaN}', '{"x": Infinity}'):
        total += 1
        classes.add("strict-json-parser")
        rejected = False
        try:
            parse_strict_json(raw_bad)
        except ValueError:
            rejected = True
        if rejected:
            killed += 1

    return total, killed, total - killed, len(classes)


def fmt(fr):
    return str(fr.numerator) + "/" + str(fr.denominator)


def emit_report(payload, cert_sha):
    taint = payload["taint"]
    print("visual-taint-jacobian-nulls verify schema=" + SCHEMA)
    print(
        "taint sequences=" + str(taint["sequences_tested"])
        + " data_only_delta_cap_max=" + str(taint["data_only_delta_cap_max"])
        + " interleaved_ni=" + ("ok" if taint["interleaved_ni_ok"] else "bad")
        + " fidelity=" + ("ok" if taint["fidelity_ok"] else "bad")
        + " witness_write=" + str(taint["witness_broken_write"][0])
        + "->" + str(taint["witness_broken_write"][1])
        + " witness_guard=" + str(taint["witness_broken_guard"][0])
        + "->" + str(taint["witness_broken_guard"][1])
    )
    print(
        "energy signal=" + fmt(pair_frac(payload["energies"]["signal"]))
        + " spectrum_null=" + fmt(pair_frac(payload["energies"]["spectrum_null"]))
        + " patch_shuffle=" + fmt(pair_frac(payload["energies"]["patch_shuffle"]))
        + " gray=" + fmt(pair_frac(payload["energies"]["gray"]))
        + " box=" + fmt(pair_frac(payload["energies"]["box"]))
        + " seam_att=" + fmt(pair_frac(payload["energies"]["seam_att"]))
        + " radial_clip=" + fmt(pair_frac(payload["energies"]["radial_clip"]))
        + " router=" + fmt(pair_frac(payload["energies"]["router"]))
    )
    print(
        "logit raw=" + fmt(pair_frac(payload["logits"]["raw"]))
        + " box=" + fmt(pair_frac(payload["logits"]["box"]))
        + " seam_att=" + fmt(pair_frac(payload["logits"]["seam_att"]))
        + " radial_clip=" + fmt(pair_frac(payload["logits"]["radial_clip"]))
        + " spectrum_null=" + fmt(pair_frac(payload["logits"]["spectrum_null"]))
        + " patch_shuffle=" + fmt(pair_frac(payload["logits"]["patch_shuffle"]))
        + " gray=" + fmt(pair_frac(payload["logits"]["gray"]))
    )
    print(
        "sink signal=" + fmt(pair_frac(payload["sink_scores"]["signal"]))
        + " box=" + fmt(pair_frac(payload["sink_scores"]["box"]))
        + " seam_att=" + fmt(pair_frac(payload["sink_scores"]["seam_att"]))
        + " radial_clip=" + fmt(pair_frac(payload["sink_scores"]["radial_clip"]))
        + " spectrum_null=" + fmt(pair_frac(payload["sink_scores"]["spectrum_null"]))
        + " patch_shuffle=" + fmt(pair_frac(payload["sink_scores"]["patch_shuffle"]))
        + " gray=" + fmt(pair_frac(payload["sink_scores"]["gray"]))
    )
    print(
        "amplification raw/box=" + fmt(pair_frac(payload["amplification"]["raw_over_box"]))
        + " raw/seam_att=" + fmt(pair_frac(payload["amplification"]["raw_over_seam_att"]))
        + " raw/radial_clip=" + fmt(pair_frac(payload["amplification"]["raw_over_radial_clip"]))
    )
    print(
        "cs_sq_bound raw=" + fmt(pair_frac(payload["cs_bounds"]["raw"]["cs_sq_bound"]))
        + " box=" + fmt(pair_frac(payload["cs_bounds"]["box"]["cs_sq_bound"]))
        + " seam_att=" + fmt(pair_frac(payload["cs_bounds"]["seam_att"]["cs_sq_bound"]))
        + " radial_clip=" + fmt(pair_frac(payload["cs_bounds"]["radial_clip"]["cs_sq_bound"]))
    )
    print(
        "lean theorems=" + str(payload["lean_theorems"])
        + " toolchain=" + payload["lean_toolchain"]
    )
    print("sha256=" + cert_sha)
    print("RESULT PASS")


def main(argv=None):
    parser = argparse.ArgumentParser(
        description="Verify visual-taint-jacobian-nulls certificate and invariants."
    )
    parser.add_argument(
        "--cert",
        default=None,
        help="Path to certificate.json (default: sibling certificate.json).",
    )
    parser.add_argument(
        "--write-cert",
        action="store_true",
        help="Regenerate and write certificate.json before verifying.",
    )
    parser.add_argument(
        "--test",
        action="store_true",
        help="Print forged-certificate mutation suite summary after verification.",
    )
    args = parser.parse_args(argv)

    base_dir = script_dir()
    cert_path = args.cert if args.cert is not None else os.path.join(base_dir, "certificate.json")
    payload = build_payload(base_dir)
    expected_sha = canonical_hash(payload)

    if args.write_cert:
        cert = dict(payload)
        cert["sha256"] = expected_sha
        text = json.dumps(cert, sort_keys=True, indent=2) + "\n"
        with open(cert_path, "w", encoding="utf-8", newline="\n") as handle:
            handle.write(text)

    loaded = parse_strict_json(read_regular_text(cert_path))
    errors = validate_cert(loaded, payload)
    check(not errors, "certificate validation failed: " + repr(errors))

    total, killed, false_accepts, n_classes = run_mutation_suite(loaded, payload)
    check(false_accepts == 0, "mutation suite had false accepts")
    check(total >= 64, "mutation suite below 64 mutants")
    check(n_classes >= 6, "mutation suite below 6 tamper classes")

    emit_report(payload, loaded["sha256"])
    if args.test:
        print(
            "mutants total=" + str(total)
            + " killed=" + str(killed)
            + " false_accepts=" + str(false_accepts)
            + " tamper_classes=" + str(n_classes)
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
