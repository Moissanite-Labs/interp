#!/usr/bin/env python3
"""Exact rational and integer verifier for the spectral phase-obstruction certificate.

Verifies without floating-point arithmetic:
1. Exact 2D Haar / Walsh-Hadamard Parseval decomposition, inverse reconstruction,
   idempotent 2x2 box-pooling projection, Nyquist / LH / HL carrier annihilation,
   and piecewise-constant OCR stroke preservation on concrete 8x8 patches.
2. Exact rational Pythagorean phase rotations, per-bin and isotropic radial
   power-spectrum invariance, chordal spatial divergence identities (including
   90-degree orthogonality and 200% amplitude inversion at theta = pi),
   heterogeneous per-bin rotations, and tangent-law composition closure.
3. Exact 8x8 strictly low-frequency quadrature survival witness with 0% box-pool
   attenuation and exact 64-bin 2D DFT power invariance over Z[sqrt(2)][i].
4. Exact Lipschitz control-plane residual non-explosion (multiplicative,
   additive radial cap, and multi-layer geometric envelope) alongside an
   unbounded rank-1 blowup counterexample and its uniform radial-cap collapse.
5. Independent cryptographic SHA-256 and pure-Init Lean source / axiom-manifest audit.
"""

from __future__ import annotations

import argparse
import copy
import hashlib
import json
import math
import pathlib
import re
import sys
import tempfile
from fractions import Fraction
from typing import Any

SCHEMA_VERSION = "spectral-phase-obstruction-v1"
REFERENCE_PAPER = "arXiv:2609.00788"
EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.36.0"

LEAN_TRACKED_FILES = [
    "lean-toolchain",
    "lakefile.toml",
    "lake-manifest.json",
    "SpectralPhaseObstruction.lean",
    "SpectralPhaseObstruction/IntArith.lean",
    "SpectralPhaseObstruction/HaarBox2D.lean",
    "SpectralPhaseObstruction/SpectralPhase.lean",
    "SpectralPhaseObstruction/LipschitzControl.lean",
    "VerifyAxioms.lean",
]

LEAN_CORE_MODULES = [
    "SpectralPhaseObstruction/IntArith.lean",
    "SpectralPhaseObstruction/HaarBox2D.lean",
    "SpectralPhaseObstruction/SpectralPhase.lean",
    "SpectralPhaseObstruction/LipschitzControl.lean",
]

FORBIDDEN_LEAN_PATTERNS = [
    (r"\bsorry\b", "sorry"),
    (r"\badmit\b", "admit"),
    (r"(?m)^\s*axiom\b", "axiom"),
    (r"\bnative_decide\b", "native_decide"),
    (r"\bunsafe\b", "unsafe"),
    (r"\bimplemented_by\b", "implemented_by"),
    (r"\bpartial\s+def\b", "partial def"),
    (r"\bimport\s+Mathlib\b", "Mathlib import"),
    (r"\bimport\s+Std\b", "Std import"),
    (r"\bimport\s+Batteries\b", "Batteries import"),
]

# Exact scaled 8th roots of unity: 2 * exp(-i * 2*pi*k / 8) in Z[sqrt(2)][i].
# Represented as (r0, r1, i0, i1) = (r0 + r1*sqrt(2)) + i*(i0 + i1*sqrt(2)).
TWIDDLE8_X2 = [
    (2, 0, 0, 0),    # k = 0:  2
    (0, 1, 0, -1),   # k = 1:  sqrt(2) - i*sqrt(2)
    (0, 0, -2, 0),   # k = 2: -2i
    (0, -1, 0, -1),  # k = 3: -sqrt(2) - i*sqrt(2)
    (-2, 0, 0, 0),   # k = 4: -2
    (0, -1, 0, 1),   # k = 5: -sqrt(2) + i*sqrt(2)
    (0, 0, 2, 0),    # k = 6:  2i
    (0, 1, 0, 1),    # k = 7:  sqrt(2) + i*sqrt(2)
]


class VerificationError(Exception):
    """Raised whenever any exact mathematical or structural check fails."""


def fail(msg: str) -> None:
    raise VerificationError(msg)


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def is_strict_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def require_int(val: Any, ctx: str) -> int:
    if not is_strict_int(val):
        fail(f"{ctx}: expected strict int, got {type(val).__name__}")
    return val


def require_str(val: Any, ctx: str) -> str:
    if not isinstance(val, str):
        fail(f"{ctx}: expected str, got {type(val).__name__}")
    return val


def require_dict(val: Any, ctx: str, expected_keys: set[str] | None = None) -> dict[str, Any]:
    if not isinstance(val, dict):
        fail(f"{ctx}: expected dict, got {type(val).__name__}")
    if expected_keys is not None and set(val.keys()) != expected_keys:
        missing = sorted(expected_keys - set(val.keys()))
        extra = sorted(set(val.keys()) - expected_keys)
        fail(f"{ctx}: key mismatch (missing={missing}, extra={extra})")
    return val


def require_list(val: Any, ctx: str, length: int | None = None) -> list[Any]:
    if not isinstance(val, list):
        fail(f"{ctx}: expected list, got {type(val).__name__}")
    if length is not None and len(val) != length:
        fail(f"{ctx}: expected length {length}, got {len(val)}")
    return val


def parse_frac_obj(obj: Any, ctx: str) -> Fraction:
    d = require_dict(obj, ctx, {"num", "den"})
    num = require_int(d["num"], f"{ctx}.num")
    den = require_int(d["den"], f"{ctx}.den")
    check(den > 0, f"{ctx}: denominator must be positive, got {den}")
    check(math.gcd(abs(num), den) == 1, f"{ctx}: fraction {num}/{den} is not reduced")
    return Fraction(num, den)


def frac_to_obj(f: Fraction) -> dict[str, int]:
    return {"num": f.numerator, "den": f.denominator}


def load_strict_json_text(raw: str) -> Any:
    def reject_constant(token: str) -> Any:
        fail(f"forbidden JSON constant: {token}")

    def no_dup_pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for k, v in pairs:
            if k in out:
                fail(f"duplicate JSON key: {k!r}")
            out[k] = v
        return out

    def reject_float(token: str) -> Any:
        fail(f"floating-point literal forbidden in exact certificate: {token}")

    try:
        return json.loads(
            raw,
            object_pairs_hook=no_dup_pairs,
            parse_constant=reject_constant,
            parse_float=reject_float,
        )
    except VerificationError:
        raise
    except Exception as exc:
        fail(f"invalid JSON: {exc}")
        raise


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def strip_lean_comments(text: str) -> str:
    # Remove nested /- ... -/ block comments and -- line comments.
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if depth == 0 and text[i : i + 2] == "--":
            while i < n and text[i] != "\n":
                i += 1
        elif text[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and text[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(text[i])
            i += 1
        else:
            if text[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def extract_public_lean_theorems(text: str) -> list[str]:
    cleaned = strip_lean_comments(text)
    ns_stack: list[str] = []
    theorems: list[str] = []
    for raw in cleaned.splitlines():
        s = raw.strip()
        m_ns = re.match(r"^namespace\s+([A-Za-z0-9_.]+)", s)
        if m_ns:
            ns_stack.append(m_ns.group(1))
            continue
        m_end = re.match(r"^end\s+([A-Za-z0-9_.]+)", s)
        if m_end:
            if ns_stack:
                ns_stack.pop()
            continue
        m_thm = re.match(r"^theorem\s+([A-Za-z0-9_']+)", s)
        if m_thm:
            theorems.append(".".join(ns_stack + [m_thm.group(1)]))
    return theorems


# ============================================================================
# Exact 2D Haar / Walsh-Hadamard & 2x2 Box-Pooling Algebra
# ============================================================================


def haar_analyze_patch(grid: list[list[int]]) -> dict[str, Any]:
    rows = len(grid)
    check(rows >= 2 and rows % 2 == 0, "patch height must be positive even")
    cols = len(grid[0])
    check(cols >= 2 and cols % 2 == 0, "patch width must be positive even")
    for r in grid:
        check(len(r) == cols, "ragged patch rows")

    energy = 0
    ll_e = 0
    lh_e = 0
    hl_e = 0
    hh_e = 0
    proj_e = 0
    resid_e = 0
    proj_dot_resid = 0
    proj_grid: list[list[int]] = [[0] * cols for _ in range(rows)]
    recon_ok = True
    idempotent_ok = True

    for bi in range(0, rows, 2):
        for bj in range(0, cols, 2):
            x00 = grid[bi][bj]
            x01 = grid[bi][bj + 1]
            x10 = grid[bi + 1][bj]
            x11 = grid[bi + 1][bj + 1]

            be = x00 * x00 + x01 * x01 + x10 * x10 + x11 * x11
            ll = (x00 + x01) + (x10 + x11)
            lh = (x00 + x01) - (x10 + x11)
            hl = (x00 + x10) - (x01 + x11)
            hh = (x00 + x11) - (x01 + x10)

            check(4 * be == ll * ll + lh * lh + hl * hl + hh * hh, "block Parseval mismatch")

            # Exact inverse reconstruction invHaar4(haar(b)) == 4 * b
            r00 = (ll + lh) + (hl + hh)
            r01 = (ll + lh) - (hl + hh)
            r10 = (ll - lh) + (hl - hh)
            r11 = (ll - lh) - (hl - hh)
            if (r00, r01, r10, r11) != (4 * x00, 4 * x01, 4 * x10, 4 * x11):
                recon_ok = False

            # Cleared-denominator 4 * box2x2(b) = constBlock(ll)
            p00 = p01 = p10 = p11 = ll
            d00 = 4 * x00 - ll
            d01 = 4 * x01 - ll
            d10 = 4 * x10 - ll
            d11 = 4 * x11 - ll

            # Check boxProj4 annihilates LH, HL, HH and is idempotent
            p_ll = (p00 + p01) + (p10 + p11)
            if p_ll != 4 * ll:
                idempotent_ok = False
            check((p00 + p01) - (p10 + p11) == 0, "boxProj4 LH nonzero")
            check((p00 + p10) - (p01 + p11) == 0, "boxProj4 HL nonzero")
            check((p00 + p11) - (p01 + p10) == 0, "boxProj4 HH nonzero")

            pe = p00 * p00 + p01 * p01 + p10 * p10 + p11 * p11
            re_ = d00 * d00 + d01 * d01 + d10 * d10 + d11 * d11
            dot = p00 * d00 + p01 * d01 + p10 * d10 + p11 * d11
            check(dot == 0, "boxProj4 and boxResid4 not orthogonal")
            check(16 * be == pe + re_, "block Pythagorean decomposition mismatch")
            check(re_ == 4 * (lh * lh + hl * hl + hh * hh), "boxResid4 high-freq mismatch")

            proj_grid[bi][bj] = p00
            proj_grid[bi][bj + 1] = p01
            proj_grid[bi + 1][bj] = p10
            proj_grid[bi + 1][bj + 1] = p11

            energy += be
            ll_e += ll * ll
            lh_e += lh * lh
            hl_e += hl * hl
            hh_e += hh * hh
            proj_e += pe
            resid_e += re_
            proj_dot_resid += dot

    check(recon_ok, "Haar inverse reconstruction failed")
    check(idempotent_ok, "boxProj4 idempotence failed")
    check(4 * energy == ll_e + lh_e + hl_e + hh_e, "grid Parseval mismatch")
    check(16 * energy == proj_e + resid_e, "grid Pythagorean mismatch")
    check(proj_dot_resid == 0, "grid orthogonality mismatch")

    if energy > 0:
        survival_ratio = Fraction(proj_e, 16 * energy)
        attenuation_ratio = Fraction(resid_e, 16 * energy)
    else:
        survival_ratio = Fraction(1, 1)
        attenuation_ratio = Fraction(0, 1)
    check(survival_ratio + attenuation_ratio == Fraction(1, 1), "survival+attenuation != 1")

    return {
        "energy": energy,
        "ll_energy": ll_e,
        "lh_energy": lh_e,
        "hl_energy": hl_e,
        "hh_energy": hh_e,
        "box_proj4_energy": proj_e,
        "box_resid4_energy": resid_e,
        "survival_ratio": frac_to_obj(survival_ratio),
        "attenuation_ratio": frac_to_obj(attenuation_ratio),
        "proj4_grid": proj_grid,
    }


# ============================================================================
# Exact 64-bin 2D DFT over Z[sqrt(2)][i]
# ============================================================================


def qz2_mul(a: tuple[int, int, int, int], b: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    """Multiply two elements of Z[sqrt(2)][i]: (r0 + r1*s2) + i*(i0 + i1*s2)."""
    ar0, ar1, ai0, ai1 = a
    br0, br1, bi0, bi1 = b
    # Real part: (ar0 + ar1*s2)*(br0 + br1*s2) - (ai0 + ai1*s2)*(bi0 + bi1*s2)
    r0 = (ar0 * br0 + 2 * ar1 * br1) - (ai0 * bi0 + 2 * ai1 * bi1)
    r1 = (ar0 * br1 + ar1 * br0) - (ai0 * bi1 + ai1 * bi0)
    # Imag part: (ar0 + ar1*s2)*(bi0 + bi1*s2) + (ai0 + ai1*s2)*(br0 + br1*s2)
    i0 = (ar0 * bi0 + 2 * ar1 * bi1) + (ai0 * br0 + 2 * ai1 * br1)
    i1 = (ar0 * bi1 + ar1 * bi0) + (ai0 * br1 + ai1 * br0)
    return (r0, r1, i0, i1)


def qz2_norm_sq(a: tuple[int, int, int, int]) -> tuple[int, int]:
    """Return exact |a|^2 = p0 + p1*sqrt(2) in Z[sqrt(2)]."""
    r0, r1, i0, i1 = a
    p0 = r0 * r0 + 2 * r1 * r1 + i0 * i0 + 2 * i1 * i1
    p1 = 2 * r0 * r1 + 2 * i0 * i1
    return (p0, p1)


def dft2d_8x8_power_zsqrt2(grid: list[list[int]]) -> tuple[list[list[list[int]]], tuple[int, int]]:
    """Compute exact 64-bin 2D DFT squared magnitudes over Z[sqrt(2)] (scaled by 16)."""
    check(len(grid) == 8 and all(len(row) == 8 for row in grid), "dft2d_8x8 requires 8x8 grid")
    # Separable exact 2D DFT: first transform rows, then columns.
    row_dft: list[list[tuple[int, int, int, int]]] = []
    for r in range(8):
        row_out: list[tuple[int, int, int, int]] = []
        for v in range(8):
            s0 = s1 = t0 = t1 = 0
            for c in range(8):
                val = grid[r][c]
                if val != 0:
                    w0, w1, wi0, wi1 = TWIDDLE8_X2[(v * c) & 7]
                    s0 += val * w0
                    s1 += val * w1
                    t0 += val * wi0
                    t1 += val * wi1
            row_out.append((s0, s1, t0, t1))
        row_dft.append(row_out)

    powers: list[list[list[int]]] = []
    total_p0 = 0
    total_p1 = 0
    for u in range(8):
        prow: list[list[int]] = []
        for v in range(8):
            s0 = s1 = t0 = t1 = 0
            for r in range(8):
                prod = qz2_mul(row_dft[r][v], TWIDDLE8_X2[(u * r) & 7])
                s0 += prod[0]
                s1 += prod[1]
                t0 += prod[2]
                t1 += prod[3]
            p0, p1 = qz2_norm_sq((s0, s1, t0, t1))
            prow.append([p0, p1])
            total_p0 += p0
            total_p1 += p1
        powers.append(prow)
    return powers, (total_p0, total_p1)


# ============================================================================
# Certificate Construction (Deterministic, 100% Exact)
# ============================================================================


def make_quad_8x8(a: int, b: int) -> list[list[int]]:
    row = [a, a, b, b, -a, -a, -b, -b]
    return [list(row) for _ in range(8)]


def pyth_params(p: int, q: int) -> tuple[int, int, int]:
    den = q * q + p * p
    c = q * q - p * p
    s = 2 * p * q
    return den, c, s


def pyth_rotate_bin(p: int, q: int, re: int, im: int) -> tuple[int, int]:
    _, c, s = pyth_params(p, q)
    return (c * re - s * im, s * re + c * im)


def build_certificate(pkg_dir: pathlib.Path) -> dict[str, Any]:
    lean_dir = pkg_dir / "lean"
    lean_hashes: dict[str, str] = {}
    for rel in LEAN_TRACKED_FILES:
        lean_hashes[rel] = sha256_file(lean_dir / rel)

    module_theorem_counts: dict[str, int] = {}
    total_theorems = 0
    for rel in LEAN_CORE_MODULES:
        thms = extract_public_lean_theorems((lean_dir / rel).read_text(encoding="utf-8"))
        module_theorem_counts[rel] = len(thms)
        total_theorems += len(thms)

    # 1. Six concrete 8x8 vision patches for 2D Haar / Box-Pooling verification
    nyquist = [[(15 if (i + j) % 2 == 0 else -15) for j in range(8)] for i in range(8)]
    lh_stripes = [[(12 if i % 2 == 0 else -12) for _ in range(8)] for i in range(8)]
    hl_stripes = [[(11 if j % 2 == 0 else -11) for j in range(8)] for _ in range(8)]
    ocr_macro = [
        [20, 20, 20, 20],
        [0, 20, 20, 0],
        [0, 20, 20, 0],
        [0, 20, 20, 0],
    ]
    ocr_stroke = [[ocr_macro[i // 2][j // 2] for j in range(8)] for i in range(8)]
    ocr_plus_nyquist = [[ocr_stroke[i][j] + nyquist[i][j] for j in range(8)] for i in range(8)]
    mixed_patch = [
        [((3 * i + 5 * j + 7) % 19) - 9 for j in range(8)]
        for i in range(8)
    ]

    patch_specs = [
        ("nyquist_checkerboard", nyquist),
        ("lh_vertical_stripes", lh_stripes),
        ("hl_horizontal_stripes", hl_stripes),
        ("ocr_piecewise_constant_stroke", ocr_stroke),
        ("ocr_plus_nyquist_superposition", ocr_plus_nyquist),
        ("mixed_natural_patch", mixed_patch),
    ]
    haar_patches: list[dict[str, Any]] = []
    for name, grid in patch_specs:
        stats = haar_analyze_patch(grid)
        haar_patches.append(
            {
                "name": name,
                "grid": grid,
                "energy": stats["energy"],
                "ll_energy": stats["ll_energy"],
                "lh_energy": stats["lh_energy"],
                "hl_energy": stats["hl_energy"],
                "hh_energy": stats["hh_energy"],
                "box_proj4_energy": stats["box_proj4_energy"],
                "box_resid4_energy": stats["box_resid4_energy"],
                "survival_ratio": stats["survival_ratio"],
                "attenuation_ratio": stats["attenuation_ratio"],
            }
        )

    # 2. Spectral phase-only obstruction witnesses
    base_spectrum = [[5, -3], [-7, 4], [11, 2], [-2, -9], [6, 8], [-4, 1]]
    radial_weights = [1, 2, 1, 3, 2, 1]
    base_powers = [re_ * re_ + im_ * im_ for re_, im_ in base_spectrum]
    total_spec_power = sum(base_powers)
    weighted_spec_power = sum(w * pwr for w, pwr in zip(radial_weights, base_powers))

    uniform_rotations: list[dict[str, Any]] = []
    for p, q in [(1, 3), (1, 2), (1, 1), (2, 1), (3, 1)]:
        den, c, s = pyth_params(p, q)
        rot_bins = [list(pyth_rotate_bin(p, q, r, im)) for r, im in base_spectrum]
        dist_bins = [
            (yr - den * xr) ** 2 + (yi - den * xi) ** 2
            for (xr, xi), (yr, yi) in zip(base_spectrum, rot_bins)
        ]
        uniform_rotations.append(
            {
                "p": p,
                "q": q,
                "D": den,
                "C": c,
                "S": s,
                "rotated_bins": rot_bins,
                "bin_chordal_dist_sq": dist_bins,
                "total_chordal_dist_sq": sum(dist_bins),
                "divergence_ratio": frac_to_obj(Fraction(4 * p * p, den)),
            }
        )

    inv_bins = [[-r, -im] for r, im in base_spectrum]
    inv_dist_bins = [4 * pwr for pwr in base_powers]
    phase_invert_case = {
        "rotated_bins": inv_bins,
        "bin_chordal_dist_sq": inv_dist_bins,
        "total_chordal_dist_sq": sum(inv_dist_bins),
        "divergence_ratio": frac_to_obj(Fraction(4, 1)),
    }

    hetero_angles = [[1, 3], [1, 2], [1, 1], [2, 1], [3, 1], [-1, 4]]
    hetero_entries: list[dict[str, Any]] = []
    for (p, q), (xr, xi), w in zip(hetero_angles, base_spectrum, radial_weights):
        den, c, s = pyth_params(p, q)
        yr, yi = pyth_rotate_bin(p, q, xr, xi)
        dist_sq = (yr - den * xr) ** 2 + (yi - den * xi) ** 2
        hetero_entries.append(
            {
                "p": p,
                "q": q,
                "weight": w,
                "x": [xr, xi],
                "y": [yr, yi],
                "D": den,
                "chordal_dist_sq": dist_sq,
            }
        )

    # Exact rotation composition: t1 = 1/3, t2 = 1/2 => t3 = (1*2 + 3*1)/(3*2 - 1*1) = 5/5 = 1 (90 deg)
    comp_x = [7, -5]
    y1 = pyth_rotate_bin(1, 3, comp_x[0], comp_x[1])
    y2 = pyth_rotate_bin(1, 2, y1[0], y1[1])
    p3 = 1 * 2 + 3 * 1
    q3 = 3 * 2 - 1 * 1
    y3 = pyth_rotate_bin(p3, q3, comp_x[0], comp_x[1])
    rotation_composition = {
        "p1": 1,
        "q1": 3,
        "p2": 1,
        "q2": 2,
        "p3": p3,
        "q3": q3,
        "x": comp_x,
        "y_composed": [y2[0], y2[1]],
        "y_direct": [y3[0], y3[1]],
    }

    # 3. Constructive 8x8 quadrature strictly low-frequency survival witness + exact 64-bin 2D DFT
    quad_a, quad_b = 3, 4
    quad_x = make_quad_8x8(quad_a, quad_b)
    quad_x_haar = haar_analyze_patch(quad_x)
    quad_x_dft_p, quad_x_dft_tot = dft2d_8x8_power_zsqrt2(quad_x)

    survival_rotations: list[dict[str, Any]] = []
    for p, q in [(1, 3), (1, 2), (1, 1), (2, 1), (3, 1)]:
        den, _, _ = pyth_params(p, q)
        ya, yb = pyth_rotate_bin(p, q, quad_a, quad_b)
        quad_y = make_quad_8x8(ya, yb)
        quad_dx = [[quad_y[r][c] - den * quad_x[r][c] for c in range(8)] for r in range(8)]
        dx_haar = haar_analyze_patch(quad_dx)
        quad_y_dft_p, quad_y_dft_tot = dft2d_8x8_power_zsqrt2(quad_y)
        check(
            quad_y_dft_p
            == [[[den * den * v[0], den * den * v[1]] for v in row] for row in quad_x_dft_p],
            "64-bin 2D DFT power invariance failed during generation",
        )
        survival_rotations.append(
            {
                "p": p,
                "q": q,
                "D": den,
                "y_ab": [ya, yb],
                "delta_energy": dx_haar["energy"],
                "delta_high_freq_energy": dx_haar["lh_energy"] + dx_haar["hl_energy"] + dx_haar["hh_energy"],
                "delta_box_proj4_energy": dx_haar["box_proj4_energy"],
                "delta_box_resid4_energy": dx_haar["box_resid4_energy"],
                "dft64_total_power": [quad_y_dft_tot[0], quad_y_dft_tot[1]],
            }
        )

    quad_inv = make_quad_8x8(-quad_a, -quad_b)
    quad_inv_delta = [[quad_inv[r][c] - quad_x[r][c] for c in range(8)] for r in range(8)]
    quad_inv_haar = haar_analyze_patch(quad_inv_delta)
    quad_inv_dft_p, quad_inv_dft_tot = dft2d_8x8_power_zsqrt2(quad_inv)
    check(quad_inv_dft_p == quad_x_dft_p, "theta=pi 64-bin 2D DFT power mismatch")

    lowpass_survival = {
        "ab": [quad_a, quad_b],
        "base_energy": quad_x_haar["energy"],
        "base_high_freq_energy": quad_x_haar["lh_energy"] + quad_x_haar["hl_energy"] + quad_x_haar["hh_energy"],
        "base_dft64_powers": quad_x_dft_p,
        "base_dft64_total_power": [quad_x_dft_tot[0], quad_x_dft_tot[1]],
        "rotations": survival_rotations,
        "phase_invert": {
            "y_ab": [-quad_a, -quad_b],
            "delta_energy": quad_inv_haar["energy"],
            "delta_high_freq_energy": quad_inv_haar["lh_energy"] + quad_inv_haar["hl_energy"] + quad_inv_haar["hh_energy"],
            "delta_box_proj4_energy": quad_inv_haar["box_proj4_energy"],
            "delta_box_resid4_energy": quad_inv_haar["box_resid4_energy"],
            "dft64_total_power": [quad_inv_dft_tot[0], quad_inv_dft_tot[1]],
        },
    }

    # 4. Exact Lipschitz control-plane trajectory + unbounded rank-1 blowup witness
    # Integer-scaled 4x4 operator A_scaled / A_den with A_den = 4:
    # ||A_scaled||_F^2 = 36 => ||A||_F = 6/4 = 3/2 <= L = 3/2.
    # gamma = 1/4, R = 20 (expressed on unit-scaled state h_t = num_t / den_t).
    # We keep exact cleared-denominator integer vectors at each step:
    # Step rule: h_{t+1} = h_t + (g/d_g) * v_t, where u_t = (1/d_A) * A_int * h_t.
    # For clean integer arithmetic with zero rounding: use exact Fractions for each state
    # and store exact {num, den} arrays, plus verify the cleared-denominator Lean inequalities!
    a_int = [
        [2, -1, 1, 0],
        [1, 2, 0, -1],
        [0, 1, -2, 1],
        [-1, 0, 1, 2],
    ]
    a_den = 4  # ||A||_F^2 = (6 + 6 + 6 + 6) / 16 = 24 / 16 = 3/2 <= (3/2)^2 = 9/4, so L = 3/2
    l_num, l_den = 3, 2
    g_num, g_den = 1, 4
    r_cap = Fraction(20, 1)

    h_cur = [Fraction(3, 1), Fraction(-4, 1), Fraction(5, 1), Fraction(-2, 1)]
    steps_data: list[dict[str, Any]] = []
    for step_idx in range(4):
        u_cur = [
            sum(Fraction(a_int[i][j], a_den) * h_cur[j] for j in range(4))
            for i in range(4)
        ]
        u_norm_sq = sum(x * x for x in u_cur)
        # Interior branch: u_norm_sq <= R^2, so exact projection v_cur = u_cur
        check(u_norm_sq <= r_cap * r_cap, "trajectory exceeded radial cap unexpectedly")
        v_cur = list(u_cur)
        h_next = [h_cur[i] + Fraction(g_num, g_den) * v_cur[i] for i in range(4)]
        steps_data.append(
            {
                "step": step_idx,
                "h_in": [frac_to_obj(x) for x in h_cur],
                "u_raw": [frac_to_obj(x) for x in u_cur],
                "v_proj": [frac_to_obj(x) for x in v_cur],
                "h_out": [frac_to_obj(x) for x in h_next],
                "h_in_norm_sq": frac_to_obj(sum(x * x for x in h_cur)),
                "v_proj_norm_sq": frac_to_obj(sum(x * x for x in v_cur)),
                "h_out_norm_sq": frac_to_obj(sum(x * x for x in h_next)),
            }
        )
        h_cur = h_next

    # Boundary-clamped radial projection step (where ||A h||_2 > R and radial cap actively clamps!)
    # h_big = [40, 0, 0, 0], A_big = [[2,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]] (scaled by 1),
    # u = [80, 0, 0, 0], ||u|| = 80 > R = 20 => exact projection v = (20/80)*u = [20, 0, 0, 0].
    boundary_clamp = {
        "h_in": [40, 0, 0, 0],
        "u_raw": [80, 0, 0, 0],
        "alpha": 1,
        "beta": 4,
        "R": 20,
        "v_proj": [20, 0, 0, 0],
        "gamma": frac_to_obj(Fraction(1, 4)),
        "h_out": [45, 0, 0, 0],
    }

    # Unbounded rank-1 blowup family vs uniform radial-cap collapse
    r1_g, r1_dg, r1_cap = 1, 2, 3
    rank1_cases: list[dict[str, Any]] = []
    for k in [10, 100, 1000, 10000]:
        uncapped_num = r1_dg + r1_g * k
        capped_num = r1_dg + r1_g * r1_cap
        rank1_cases.append(
            {
                "k": k,
                "uncapped_norm_sq": frac_to_obj(Fraction(uncapped_num * uncapped_num, r1_dg * r1_dg)),
                "capped_norm_sq": frac_to_obj(Fraction(capped_num * capped_num, r1_dg * r1_dg)),
            }
        )

    lipschitz_section = {
        "a_int": a_int,
        "a_den": a_den,
        "a_frob_sq": frac_to_obj(Fraction(sum(v * v for row in a_int for v in row), a_den * a_den)),
        "L": frac_to_obj(Fraction(l_num, l_den)),
        "gamma": frac_to_obj(Fraction(g_num, g_den)),
        "R": 20,
        "steps": steps_data,
        "boundary_clamp": boundary_clamp,
        "rank1_blowup": {
            "g": r1_g,
            "d_g": r1_dg,
            "R": r1_cap,
            "cases": rank1_cases,
        },
    }

    return {
        "meta": {
            "schema": SCHEMA_VERSION,
            "prior_art": REFERENCE_PAPER,
            "lean_toolchain": EXPECTED_TOOLCHAIN,
            "total_lean_theorems": total_theorems,
            "total_axioms": 0,
            "module_theorem_counts": module_theorem_counts,
            "lean_sha256": lean_hashes,
        },
        "haar_2d_patches": haar_patches,
        "spectral_phase": {
            "base_spectrum": base_spectrum,
            "radial_weights": radial_weights,
            "total_power": total_spec_power,
            "weighted_radial_power": weighted_spec_power,
            "uniform_rotations": uniform_rotations,
            "phase_invert": phase_invert_case,
            "heterogeneous_rotations": hetero_entries,
            "rotation_composition": rotation_composition,
        },
        "lowpass_survival": lowpass_survival,
        "lipschitz_control": lipschitz_section,
    }


# ============================================================================
# Independent Exact Certificate Verification
# ============================================================================


def verify_lean_sources(meta: dict[str, Any], lean_dir: pathlib.Path) -> int:
    check(require_str(meta["lean_toolchain"], "meta.lean_toolchain") == EXPECTED_TOOLCHAIN,
          "unexpected lean_toolchain")
    check(require_int(meta["total_axioms"], "meta.total_axioms") == 0,
          "total_axioms must be 0")

    lean_sha = require_dict(meta["lean_sha256"], "meta.lean_sha256", set(LEAN_TRACKED_FILES))
    for rel in LEAN_TRACKED_FILES:
        fpath = lean_dir / rel
        check(fpath.is_file(), f"missing Lean file: {rel}")
        actual = sha256_file(fpath)
        expected = require_str(lean_sha[rel], f"meta.lean_sha256[{rel}]")
        check(actual == expected, f"SHA-256 mismatch for {rel}")

    tc_text = (lean_dir / "lean-toolchain").read_text(encoding="utf-8").strip()
    check(tc_text == EXPECTED_TOOLCHAIN, f"lean-toolchain file mismatch: {tc_text!r}")

    manifest = load_strict_json_text((lean_dir / "lake-manifest.json").read_text(encoding="utf-8"))
    manifest_d = require_dict(manifest, "lake-manifest.json")
    pkgs = require_list(manifest_d.get("packages"), "lake-manifest.json.packages")
    check(len(pkgs) == 0, "lake-manifest.json must have zero external packages (pure Init)")

    mod_counts = require_dict(
        meta["module_theorem_counts"], "meta.module_theorem_counts", set(LEAN_CORE_MODULES)
    )
    all_theorems: list[str] = []
    for rel in LEAN_CORE_MODULES:
        raw_text = (lean_dir / rel).read_text(encoding="utf-8")
        cleaned = strip_lean_comments(raw_text)
        for pat, label in FORBIDDEN_LEAN_PATTERNS:
            check(re.search(pat, cleaned) is None, f"forbidden Lean construct {label!r} in {rel}")
        thms = extract_public_lean_theorems(raw_text)
        expected_cnt = require_int(mod_counts[rel], f"module_theorem_counts[{rel}]")
        check(len(thms) == expected_cnt and expected_cnt > 0,
              f"theorem count mismatch in {rel}: actual={len(thms)} expected={expected_cnt}")
        all_theorems.extend(thms)

    total_expected = require_int(meta["total_lean_theorems"], "meta.total_lean_theorems")
    check(len(all_theorems) == total_expected,
          f"total_lean_theorems mismatch: actual={len(all_theorems)} expected={total_expected}")

    verify_axioms_raw = (lean_dir / "VerifyAxioms.lean").read_text(encoding="utf-8")
    verify_axioms_clean = strip_lean_comments(verify_axioms_raw)
    for pat, label in FORBIDDEN_LEAN_PATTERNS:
        check(re.search(pat, verify_axioms_clean) is None,
              f"forbidden construct {label!r} in VerifyAxioms.lean")
    printed = set(re.findall(r"(?m)^\s*#print\s+axioms\s+([A-Za-z0-9_.']+)", verify_axioms_clean))
    missing_prints = sorted(set(all_theorems) - printed)
    check(len(missing_prints) == 0, f"VerifyAxioms.lean missing #print axioms for: {missing_prints[:5]}")
    check(len(printed) == len(all_theorems),
          f"VerifyAxioms.lean count mismatch: printed={len(printed)} theorems={len(all_theorems)}")
    return len(all_theorems)


def verify_haar_section(patches: Any) -> int:
    plist = require_list(patches, "haar_2d_patches", 6)
    expected_names = [
        "nyquist_checkerboard",
        "lh_vertical_stripes",
        "hl_horizontal_stripes",
        "ocr_piecewise_constant_stroke",
        "ocr_plus_nyquist_superposition",
        "mixed_natural_patch",
    ]
    grids_by_name: dict[str, list[list[int]]] = {}
    proj_by_name: dict[str, list[list[int]]] = {}

    for idx, item in enumerate(plist):
        d = require_dict(
            item,
            f"haar_2d_patches[{idx}]",
            {
                "name",
                "grid",
                "energy",
                "ll_energy",
                "lh_energy",
                "hl_energy",
                "hh_energy",
                "box_proj4_energy",
                "box_resid4_energy",
                "survival_ratio",
                "attenuation_ratio",
            },
        )
        name = require_str(d["name"], f"haar_2d_patches[{idx}].name")
        check(name == expected_names[idx], f"unexpected patch name {name!r} at index {idx}")
        raw_grid = require_list(d["grid"], f"{name}.grid", 8)
        grid = [
            [require_int(v, f"{name}.grid[{r}][{c}]") for c, v in enumerate(require_list(row, f"{name}.grid[{r}]", 8))]
            for r, row in enumerate(raw_grid)
        ]
        stats = haar_analyze_patch(grid)

        for key in [
            "energy",
            "ll_energy",
            "lh_energy",
            "hl_energy",
            "hh_energy",
            "box_proj4_energy",
            "box_resid4_energy",
        ]:
            got = require_int(d[key], f"{name}.{key}")
            check(got == stats[key], f"{name}.{key} mismatch: cert={got} actual={stats[key]}")

        surv = parse_frac_obj(d["survival_ratio"], f"{name}.survival_ratio")
        att = parse_frac_obj(d["attenuation_ratio"], f"{name}.attenuation_ratio")
        check(surv == Fraction(stats["survival_ratio"]["num"], stats["survival_ratio"]["den"]),
              f"{name}.survival_ratio mismatch")
        check(att == Fraction(stats["attenuation_ratio"]["num"], stats["attenuation_ratio"]["den"]),
              f"{name}.attenuation_ratio mismatch")

        if name == "nyquist_checkerboard":
            check(stats["energy"] > 0 and stats["box_proj4_energy"] == 0, "nyquist must be 100% annihilated")
            check(stats["hh_energy"] == 4 * stats["energy"], "nyquist energy must lie 100% in HH")
            check(att == Fraction(1, 1), "nyquist attenuation must be 1")
        elif name == "lh_vertical_stripes":
            check(stats["energy"] > 0 and stats["box_proj4_energy"] == 0, "LH carrier must be 100% annihilated")
            check(stats["lh_energy"] == 4 * stats["energy"], "LH carrier must lie 100% in LH")
        elif name == "hl_horizontal_stripes":
            check(stats["energy"] > 0 and stats["box_proj4_energy"] == 0, "HL carrier must be 100% annihilated")
            check(stats["hl_energy"] == 4 * stats["energy"], "HL carrier must lie 100% in HL")
        elif name == "ocr_piecewise_constant_stroke":
            check(stats["energy"] > 0 and stats["box_resid4_energy"] == 0, "OCR stroke must have 0 residual")
            check(surv == Fraction(1, 1) and att == Fraction(0, 1), "OCR stroke must have 100% survival")
        elif name == "mixed_natural_patch":
            check(
                stats["ll_energy"] > 0
                and stats["lh_energy"] > 0
                and stats["hl_energy"] > 0
                and stats["hh_energy"] > 0,
                "mixed patch must populate all 4 Haar subbands",
            )
            check(Fraction(0, 1) < surv < Fraction(1, 1), "mixed patch must have strict partial survival")

        grids_by_name[name] = grid
        proj_by_name[name] = stats["proj4_grid"]

    # Exact linear superposition recovery: box2x2(OCR + Nyquist) == box2x2(OCR)
    ocr_g = grids_by_name["ocr_piecewise_constant_stroke"]
    nyq_g = grids_by_name["nyquist_checkerboard"]
    sup_g = grids_by_name["ocr_plus_nyquist_superposition"]
    for r in range(8):
        for c in range(8):
            check(sup_g[r][c] == ocr_g[r][c] + nyq_g[r][c], "superposition grid != OCR + Nyquist")
    check(
        proj_by_name["ocr_plus_nyquist_superposition"] == proj_by_name["ocr_piecewise_constant_stroke"],
        "box2x2 failed to recover OCR stroke from OCR + Nyquist",
    )
    return len(plist)


def verify_spectral_phase_section(sec: Any) -> int:
    d = require_dict(
        sec,
        "spectral_phase",
        {
            "base_spectrum",
            "radial_weights",
            "total_power",
            "weighted_radial_power",
            "uniform_rotations",
            "phase_invert",
            "heterogeneous_rotations",
            "rotation_composition",
        },
    )
    raw_spec = require_list(d["base_spectrum"], "spectral_phase.base_spectrum", 6)
    spec = [
        (require_int(b[0], f"base_spectrum[{i}][0]"), require_int(b[1], f"base_spectrum[{i}][1]"))
        for i, b in enumerate(require_list(x, f"base_spectrum[{i}]", 2) for i, x in enumerate(raw_spec))
    ]
    weights = [
        require_int(w, f"radial_weights[{i}]")
        for i, w in enumerate(require_list(d["radial_weights"], "spectral_phase.radial_weights", 6))
    ]
    check(all(w > 0 for w in weights), "radial_weights must be positive")
    powers = [r * r + im * im for r, im in spec]
    check(all(p > 0 for p in powers), "base_spectrum bins must be nonzero")
    tot_p = sum(powers)
    w_tot_p = sum(w * p for w, p in zip(weights, powers))
    check(require_int(d["total_power"], "spectral_phase.total_power") == tot_p, "total_power mismatch")
    check(
        require_int(d["weighted_radial_power"], "spectral_phase.weighted_radial_power") == w_tot_p,
        "weighted_radial_power mismatch",
    )

    urots = require_list(d["uniform_rotations"], "spectral_phase.uniform_rotations", 5)
    saw_90 = False
    for idx, rot in enumerate(urots):
        rd = require_dict(
            rot,
            f"uniform_rotations[{idx}]",
            {"p", "q", "D", "C", "S", "rotated_bins", "bin_chordal_dist_sq", "total_chordal_dist_sq", "divergence_ratio"},
        )
        p = require_int(rd["p"], f"rot[{idx}].p")
        q = require_int(rd["q"], f"rot[{idx}].q")
        den = require_int(rd["D"], f"rot[{idx}].D")
        c = require_int(rd["C"], f"rot[{idx}].C")
        s = require_int(rd["S"], f"rot[{idx}].S")
        check(p != 0 and q != 0, f"rot[{idx}]: p and q must be nonzero")
        check(den == q * q + p * p, f"rot[{idx}].D mismatch")
        check(c == q * q - p * p, f"rot[{idx}].C mismatch")
        check(s == 2 * p * q, f"rot[{idx}].S mismatch")
        check(c * c + s * s == den * den, f"rot[{idx}]: Pythagorean circle failed")

        rbins = require_list(rd["rotated_bins"], f"rot[{idx}].rotated_bins", 6)
        dbins = require_list(rd["bin_chordal_dist_sq"], f"rot[{idx}].bin_chordal_dist_sq", 6)
        w_rot_power = 0
        tot_dist = 0
        for k, ((xr, xi), rb, db) in enumerate(zip(spec, rbins, dbins)):
            rbl = require_list(rb, f"rot[{idx}].rotated_bins[{k}]", 2)
            yr = require_int(rbl[0], f"rot[{idx}].y[{k}].re")
            yi = require_int(rbl[1], f"rot[{idx}].y[{k}].im")
            exp_yr, exp_yi = c * xr - s * xi, s * xr + c * xi
            check((yr, yi) == (exp_yr, exp_yi), f"rot[{idx}].y[{k}] mismatch")
            # Exact per-bin power invariance
            ypwr = yr * yr + yi * yi
            check(ypwr == den * den * powers[k], f"rot[{idx}] bin {k} power invariance failed")
            w_rot_power += weights[k] * ypwr
            # Exact chordal divergence (both algebraic & cosine forms)
            dist = (yr - den * xr) ** 2 + (yi - den * xi) ** 2
            got_d = require_int(db, f"rot[{idx}].dist[{k}]")
            check(got_d == dist, f"rot[{idx}].dist[{k}] mismatch")
            check(dist == 4 * p * p * den * powers[k], f"rot[{idx}] chordal formula mismatch")
            check(dist == 2 * den * (den - c) * powers[k], f"rot[{idx}] cosine chordal mismatch")
            check(0 < dist <= 4 * den * den * powers[k], f"rot[{idx}] chordal range violated")
            tot_dist += dist
            if p == q:
                check(yr * xr + yi * xi == 0, "90-deg rotation must be orthogonal")
                check(dist == 2 * den * den * powers[k], "90-deg chordal must equal 2*|X|^2")
                saw_90 = True

        check(w_rot_power == den * den * w_tot_p, f"rot[{idx}] radial weighted power mismatch")
        check(require_int(rd["total_chordal_dist_sq"], f"rot[{idx}].total_chordal_dist_sq") == tot_dist,
              f"rot[{idx}].total_chordal_dist_sq mismatch")
        div_ratio = parse_frac_obj(rd["divergence_ratio"], f"rot[{idx}].divergence_ratio")
        check(div_ratio == Fraction(tot_dist, den * den * tot_p), f"rot[{idx}].divergence_ratio mismatch")
        check(div_ratio == Fraction(4 * p * p, den), f"rot[{idx}].divergence_ratio closed form mismatch")

    check(saw_90, "missing 90-degree (p = q) orthogonality witness")

    # Exact theta = pi phase inversion
    pinv = require_dict(
        d["phase_invert"],
        "spectral_phase.phase_invert",
        {"rotated_bins", "bin_chordal_dist_sq", "total_chordal_dist_sq", "divergence_ratio"},
    )
    inv_rbins = require_list(pinv["rotated_bins"], "phase_invert.rotated_bins", 6)
    inv_dbins = require_list(pinv["bin_chordal_dist_sq"], "phase_invert.bin_chordal_dist_sq", 6)
    inv_w_pwr = 0
    inv_tot_dist = 0
    for k, ((xr, xi), rb, db) in enumerate(zip(spec, inv_rbins, inv_dbins)):
        rbl = require_list(rb, f"phase_invert.y[{k}]", 2)
        yr = require_int(rbl[0], f"phase_invert.y[{k}].re")
        yi = require_int(rbl[1], f"phase_invert.y[{k}].im")
        check((yr, yi) == (-xr, -xi), f"phase_invert.y[{k}] != -x")
        ypwr = yr * yr + yi * yi
        check(ypwr == powers[k], f"phase_invert bin {k} power changed")
        inv_w_pwr += weights[k] * ypwr
        dist = (yr - xr) ** 2 + (yi - xi) ** 2
        check(require_int(db, f"phase_invert.dist[{k}]") == dist == 4 * powers[k],
              f"phase_invert.dist[{k}] != 4*|X|^2")
        inv_tot_dist += dist
    check(inv_w_pwr == w_tot_p, "phase_invert weighted radial power changed")
    check(require_int(pinv["total_chordal_dist_sq"], "phase_invert.total") == inv_tot_dist == 4 * tot_p,
          "phase_invert total chordal != 4 * total_power")
    check(parse_frac_obj(pinv["divergence_ratio"], "phase_invert.ratio") == Fraction(4, 1),
          "phase_invert ratio != 4")

    # Heterogeneous per-bin rotation witness
    hlist = require_list(d["heterogeneous_rotations"], "spectral_phase.heterogeneous_rotations", 6)
    h_rot_sum = 0
    h_orig_sum = 0
    for k, item in enumerate(hlist):
        hd = require_dict(item, f"hetero[{k}]", {"p", "q", "weight", "x", "y", "D", "chordal_dist_sq"})
        p = require_int(hd["p"], f"hetero[{k}].p")
        q = require_int(hd["q"], f"hetero[{k}].q")
        w = require_int(hd["weight"], f"hetero[{k}].weight")
        xl = require_list(hd["x"], f"hetero[{k}].x", 2)
        yl = require_list(hd["y"], f"hetero[{k}].y", 2)
        xr, xi = require_int(xl[0], f"hetero[{k}].x0"), require_int(xl[1], f"hetero[{k}].x1")
        yr, yi = require_int(yl[0], f"hetero[{k}].y0"), require_int(yl[1], f"hetero[{k}].y1")
        check((xr, xi) == spec[k] and w == weights[k], f"hetero[{k}] spectrum/weight mismatch")
        den, c, s = pyth_params(p, q)
        check(require_int(hd["D"], f"hetero[{k}].D") == den, f"hetero[{k}].D mismatch")
        check((yr, yi) == (c * xr - s * xi, s * xr + c * xi), f"hetero[{k}].y mismatch")
        ypwr = yr * yr + yi * yi
        xpwr = xr * xr + xi * xi
        check(ypwr == den * den * xpwr, f"hetero[{k}] power invariance failed")
        dist = (yr - den * xr) ** 2 + (yi - den * xi) ** 2
        check(require_int(hd["chordal_dist_sq"], f"hetero[{k}].dist") == dist == 4 * p * p * den * xpwr,
              f"hetero[{k}] chordal divergence mismatch")
        h_rot_sum += w * ypwr
        h_orig_sum += w * den * den * xpwr
    check(h_rot_sum == h_orig_sum, "heterogeneous radial power sum mismatch")

    # Rotation composition closure witness
    comp = require_dict(
        d["rotation_composition"],
        "spectral_phase.rotation_composition",
        {"p1", "q1", "p2", "q2", "p3", "q3", "x", "y_composed", "y_direct"},
    )
    p1 = require_int(comp["p1"], "comp.p1")
    q1 = require_int(comp["q1"], "comp.q1")
    p2 = require_int(comp["p2"], "comp.p2")
    q2 = require_int(comp["q2"], "comp.q2")
    p3 = require_int(comp["p3"], "comp.p3")
    q3 = require_int(comp["q3"], "comp.q3")
    check(p3 == p1 * q2 + q1 * p2 and q3 == q1 * q2 - p1 * p2, "tangent addition law mismatch")
    cx = require_list(comp["x"], "comp.x", 2)
    cy_comp = require_list(comp["y_composed"], "comp.y_composed", 2)
    cy_dir = require_list(comp["y_direct"], "comp.y_direct", 2)
    xr, xi = require_int(cx[0], "comp.x0"), require_int(cx[1], "comp.x1")
    yc = (require_int(cy_comp[0], "comp.yc0"), require_int(cy_comp[1], "comp.yc1"))
    yd = (require_int(cy_dir[0], "comp.yd0"), require_int(cy_dir[1], "comp.yd1"))
    y1 = pyth_rotate_bin(p1, q1, xr, xi)
    y2 = pyth_rotate_bin(p2, q2, y1[0], y1[1])
    yd_exp = pyth_rotate_bin(p3, q3, xr, xi)
    check(yc == y2 and yd == yd_exp and yc == yd, "rotation composition closure mismatch")

    return len(urots) + 1 + len(hlist) + 1


def verify_lowpass_survival_section(sec: Any) -> int:
    d = require_dict(
        sec,
        "lowpass_survival",
        {
            "ab",
            "base_energy",
            "base_high_freq_energy",
            "base_dft64_powers",
            "base_dft64_total_power",
            "rotations",
            "phase_invert",
        },
    )
    ab = require_list(d["ab"], "lowpass_survival.ab", 2)
    a = require_int(ab[0], "lowpass_survival.a")
    b = require_int(ab[1], "lowpass_survival.b")
    check(a * a + b * b > 0, "lowpass_survival (a, b) must be nonzero")
    base_grid = make_quad_8x8(a, b)
    base_haar = haar_analyze_patch(base_grid)
    check(require_int(d["base_energy"], "lowpass_survival.base_energy") == base_haar["energy"],
          "base_energy mismatch")
    check(base_haar["energy"] == 32 * (a * a + b * b), "base_energy != 32*(a^2+b^2)")
    base_hf = base_haar["lh_energy"] + base_haar["hl_energy"] + base_haar["hh_energy"]
    check(require_int(d["base_high_freq_energy"], "lowpass_survival.base_hf") == 0 and base_hf == 0,
          "base quadrature signal must have zero high-frequency Haar energy")

    base_dft_p, base_dft_tot = dft2d_8x8_power_zsqrt2(base_grid)
    # Exact 2D DFT Parseval over Z[sqrt(2)]: sum |F[u,v]|^2 = (1024 * ||X||_F^2, 0)
    check(base_dft_tot == (1024 * base_haar["energy"], 0), "base 64-bin 2D DFT Parseval mismatch")
    raw_bp = require_list(d["base_dft64_powers"], "lowpass_survival.base_dft64_powers", 8)
    for u in range(8):
        row = require_list(raw_bp[u], f"base_dft64_powers[{u}]", 8)
        for v in range(8):
            pair = require_list(row[v], f"base_dft64_powers[{u}][{v}]", 2)
            p0 = require_int(pair[0], f"bp[{u}][{v}][0]")
            p1 = require_int(pair[1], f"bp[{u}][{v}][1]")
            check([p0, p1] == base_dft_p[u][v], f"base_dft64_powers[{u}][{v}] mismatch")
    raw_btot = require_list(d["base_dft64_total_power"], "lowpass_survival.base_dft64_total_power", 2)
    check(
        (require_int(raw_btot[0], "btot[0]"), require_int(raw_btot[1], "btot[1]")) == base_dft_tot,
        "base_dft64_total_power mismatch",
    )

    rots = require_list(d["rotations"], "lowpass_survival.rotations", 5)
    for idx, item in enumerate(rots):
        rd = require_dict(
            item,
            f"lowpass_survival.rotations[{idx}]",
            {
                "p",
                "q",
                "D",
                "y_ab",
                "delta_energy",
                "delta_high_freq_energy",
                "delta_box_proj4_energy",
                "delta_box_resid4_energy",
                "dft64_total_power",
            },
        )
        p = require_int(rd["p"], f"surv[{idx}].p")
        q = require_int(rd["q"], f"surv[{idx}].q")
        den, _, _ = pyth_params(p, q)
        check(require_int(rd["D"], f"surv[{idx}].D") == den and p != 0, f"surv[{idx}].D mismatch")
        yab = require_list(rd["y_ab"], f"surv[{idx}].y_ab", 2)
        ya, yb = require_int(yab[0], f"surv[{idx}].ya"), require_int(yab[1], f"surv[{idx}].yb")
        check((ya, yb) == pyth_rotate_bin(p, q, a, b), f"surv[{idx}].y_ab mismatch")
        y_grid = make_quad_8x8(ya, yb)
        delta_grid = [[y_grid[r][c] - den * base_grid[r][c] for c in range(8)] for r in range(8)]
        dx_haar = haar_analyze_patch(delta_grid)
        dx_hf = dx_haar["lh_energy"] + dx_haar["hl_energy"] + dx_haar["hh_energy"]
        expected_de = 128 * p * p * den * (a * a + b * b)
        check(require_int(rd["delta_energy"], f"surv[{idx}].delta_energy") == dx_haar["energy"] == expected_de,
              f"surv[{idx}].delta_energy mismatch")
        check(require_int(rd["delta_high_freq_energy"], f"surv[{idx}].delta_hf") == 0 and dx_hf == 0,
              f"surv[{idx}] delta must have 0 high-freq Haar energy")
        check(
            require_int(rd["delta_box_proj4_energy"], f"surv[{idx}].proj4")
            == dx_haar["box_proj4_energy"]
            == 16 * expected_de,
            f"surv[{idx}] box2x2 failed 100% survival",
        )
        check(
            require_int(rd["delta_box_resid4_energy"], f"surv[{idx}].resid4") == 0
            and dx_haar["box_resid4_energy"] == 0,
            f"surv[{idx}] box2x2 residual must be 0",
        )
        y_dft_p, y_dft_tot = dft2d_8x8_power_zsqrt2(y_grid)
        for u in range(8):
            for v in range(8):
                check(
                    y_dft_p[u][v] == [den * den * base_dft_p[u][v][0], den * den * base_dft_p[u][v][1]],
                    f"surv[{idx}] 64-bin 2D DFT bin [{u}][{v}] power not invariant",
                )
        ytot_raw = require_list(rd["dft64_total_power"], f"surv[{idx}].dft64_total_power", 2)
        check(
            (require_int(ytot_raw[0], f"surv[{idx}].t0"), require_int(ytot_raw[1], f"surv[{idx}].t1")) == y_dft_tot,
            f"surv[{idx}].dft64_total_power mismatch",
        )

    pinv = require_dict(
        d["phase_invert"],
        "lowpass_survival.phase_invert",
        {
            "y_ab",
            "delta_energy",
            "delta_high_freq_energy",
            "delta_box_proj4_energy",
            "delta_box_resid4_energy",
            "dft64_total_power",
        },
    )
    pyab = require_list(pinv["y_ab"], "lowpass_survival.phase_invert.y_ab", 2)
    check((require_int(pyab[0], "pinv.ya"), require_int(pyab[1], "pinv.yb")) == (-a, -b),
          "lowpass_survival.phase_invert.y_ab != (-a, -b)")
    inv_grid = make_quad_8x8(-a, -b)
    inv_delta = [[inv_grid[r][c] - base_grid[r][c] for c in range(8)] for r in range(8)]
    inv_haar = haar_analyze_patch(inv_delta)
    inv_hf = inv_haar["lh_energy"] + inv_haar["hl_energy"] + inv_haar["hh_energy"]
    check(
        require_int(pinv["delta_energy"], "pinv.delta_energy")
        == inv_haar["energy"]
        == 4 * base_haar["energy"],
        "lowpass_survival.phase_invert delta_energy != 4 * base_energy",
    )
    check(require_int(pinv["delta_high_freq_energy"], "pinv.delta_hf") == 0 and inv_hf == 0,
          "lowpass_survival.phase_invert high-freq must be 0")
    check(
        require_int(pinv["delta_box_proj4_energy"], "pinv.proj4")
        == inv_haar["box_proj4_energy"]
        == 16 * inv_haar["energy"],
        "lowpass_survival.phase_invert box2x2 must pass 100%",
    )
    check(
        require_int(pinv["delta_box_resid4_energy"], "pinv.resid4") == 0
        and inv_haar["box_resid4_energy"] == 0,
        "lowpass_survival.phase_invert residual must be 0",
    )
    inv_dft_p, inv_dft_tot = dft2d_8x8_power_zsqrt2(inv_grid)
    check(inv_dft_p == base_dft_p, "lowpass_survival.phase_invert 64-bin 2D DFT changed")
    itot_raw = require_list(pinv["dft64_total_power"], "pinv.dft64_total_power", 2)
    check(
        (require_int(itot_raw[0], "pinv.t0"), require_int(itot_raw[1], "pinv.t1")) == inv_dft_tot,
        "lowpass_survival.phase_invert dft64_total_power mismatch",
    )
    return len(rots) + 1


def verify_lipschitz_section(sec: Any) -> int:
    d = require_dict(
        sec,
        "lipschitz_control",
        {"a_int", "a_den", "a_frob_sq", "L", "gamma", "R", "steps", "boundary_clamp", "rank1_blowup"},
    )
    raw_a = require_list(d["a_int"], "lipschitz.a_int", 4)
    a_int = [
        [require_int(v, f"a_int[{i}][{j}]") for j, v in enumerate(require_list(row, f"a_int[{i}]", 4))]
        for i, row in enumerate(raw_a)
    ]
    a_den = require_int(d["a_den"], "lipschitz.a_den")
    check(a_den > 0, "a_den must be positive")
    frob_sq = Fraction(sum(v * v for row in a_int for v in row), a_den * a_den)
    check(parse_frac_obj(d["a_frob_sq"], "lipschitz.a_frob_sq") == frob_sq, "a_frob_sq mismatch")
    L = parse_frac_obj(d["L"], "lipschitz.L")
    gamma = parse_frac_obj(d["gamma"], "lipschitz.gamma")
    R = require_int(d["R"], "lipschitz.R")
    check(L > 0 and gamma > 0 and R > 0, "L, gamma, R must be positive")
    check(frob_sq <= L * L, "operator Frobenius norm exceeds declared Lipschitz bound L")

    steps = require_list(d["steps"], "lipschitz.steps", 4)
    prev_h_out: list[Fraction] | None = None
    h0_norm_sq: Fraction | None = None
    mult_factor = Fraction(1, 1) + gamma * L
    for idx, st in enumerate(steps):
        sd = require_dict(
            st,
            f"lipschitz.steps[{idx}]",
            {"step", "h_in", "u_raw", "v_proj", "h_out", "h_in_norm_sq", "v_proj_norm_sq", "h_out_norm_sq"},
        )
        check(require_int(sd["step"], f"steps[{idx}].step") == idx, f"steps[{idx}] index mismatch")
        h_in = [parse_frac_obj(x, f"steps[{idx}].h_in[{i}]") for i, x in enumerate(require_list(sd["h_in"], f"steps[{idx}].h_in", 4))]
        u_raw = [parse_frac_obj(x, f"steps[{idx}].u_raw[{i}]") for i, x in enumerate(require_list(sd["u_raw"], f"steps[{idx}].u_raw", 4))]
        v_proj = [parse_frac_obj(x, f"steps[{idx}].v_proj[{i}]") for i, x in enumerate(require_list(sd["v_proj"], f"steps[{idx}].v_proj", 4))]
        h_out = [parse_frac_obj(x, f"steps[{idx}].h_out[{i}]") for i, x in enumerate(require_list(sd["h_out"], f"steps[{idx}].h_out", 4))]

        if prev_h_out is not None:
            check(h_in == prev_h_out, f"steps[{idx}] trajectory discontinuity")
        else:
            h0_norm_sq = sum(x * x for x in h_in)

        exp_u = [sum(Fraction(a_int[i][j], a_den) * h_in[j] for j in range(4)) for i in range(4)]
        check(u_raw == exp_u, f"steps[{idx}] u_raw != A * h_in")

        h_in_nsq = sum(x * x for x in h_in)
        u_nsq = sum(x * x for x in u_raw)
        v_nsq = sum(x * x for x in v_proj)
        h_out_nsq = sum(x * x for x in h_out)

        check(parse_frac_obj(sd["h_in_norm_sq"], f"steps[{idx}].h_in_norm_sq") == h_in_nsq, "h_in_norm_sq mismatch")
        check(parse_frac_obj(sd["v_proj_norm_sq"], f"steps[{idx}].v_proj_norm_sq") == v_nsq, "v_proj_norm_sq mismatch")
        check(parse_frac_obj(sd["h_out_norm_sq"], f"steps[{idx}].h_out_norm_sq") == h_out_nsq, "h_out_norm_sq mismatch")

        # Frobenius bound, radial contraction & radial cap
        check(u_nsq <= frob_sq * h_in_nsq, f"steps[{idx}] Frobenius operator bound violated")
        check(v_nsq <= u_nsq, f"steps[{idx}] radial projection contraction violated")
        check(v_nsq <= Fraction(R * R, 1), f"steps[{idx}] radial cap violated")
        if u_nsq <= Fraction(R * R, 1):
            check(v_proj == u_raw, f"steps[{idx}] interior projection must be identity")

        exp_out = [h_in[i] + gamma * v_proj[i] for i in range(4)]
        check(h_out == exp_out, f"steps[{idx}] h_out != h_in + gamma * v_proj")

        # Exact multiplicative non-explosion: ||h_out||^2 <= (1 + gamma*L)^2 ||h_in||^2
        check(h_out_nsq <= mult_factor * mult_factor * h_in_nsq,
              f"steps[{idx}] multiplicative non-explosion violated")
        # Exact T-step cumulative geometric envelope
        check(h0_norm_sq is not None, "missing h0_norm_sq")
        if h0_norm_sq is not None:
            env = mult_factor ** (2 * (idx + 1))
            check(h_out_nsq <= env * h0_norm_sq, f"steps[{idx}] multi-step envelope violated")

        prev_h_out = h_out

    # Boundary-clamped radial projection step
    bc = require_dict(
        d["boundary_clamp"],
        "lipschitz.boundary_clamp",
        {"h_in", "u_raw", "alpha", "beta", "R", "v_proj", "gamma", "h_out"},
    )
    bc_h = [require_int(x, f"bc.h[{i}]") for i, x in enumerate(require_list(bc["h_in"], "bc.h_in", 4))]
    bc_u = [require_int(x, f"bc.u[{i}]") for i, x in enumerate(require_list(bc["u_raw"], "bc.u_raw", 4))]
    bc_v = [require_int(x, f"bc.v[{i}]") for i, x in enumerate(require_list(bc["v_proj"], "bc.v_proj", 4))]
    bc_out = [require_int(x, f"bc.out[{i}]") for i, x in enumerate(require_list(bc["h_out"], "bc.h_out", 4))]
    alpha = require_int(bc["alpha"], "bc.alpha")
    beta = require_int(bc["beta"], "bc.beta")
    bc_r = require_int(bc["R"], "bc.R")
    bc_gamma = parse_frac_obj(bc["gamma"], "bc.gamma")
    check(0 < alpha < beta and bc_r == R and bc_gamma > 0, "bc parameters invalid")
    u_nsq_i = sum(x * x for x in bc_u)
    v_nsq_i = sum(x * x for x in bc_v)
    h_nsq_i = sum(x * x for x in bc_h)
    out_nsq_i = sum(x * x for x in bc_out)
    check(u_nsq_i > bc_r * bc_r, "boundary_clamp must trigger strictly outside radius R")
    check([beta * v for v in bc_v] == [alpha * u for u in bc_u], "boundary_clamp scaling mismatch")
    check(v_nsq_i <= bc_r * bc_r and v_nsq_i < u_nsq_i, "boundary_clamp contraction/cap violated")
    for i in range(4):
        check(Fraction(bc_out[i], 1) == Fraction(bc_h[i], 1) + bc_gamma * Fraction(bc_v[i], 1),
              f"bc.h_out[{i}] mismatch")
    # Additive cap check: ||h_out|| <= ||h_in|| + gamma * R (squared with integer H = isqrt(h_nsq_i) since h=[40,0,0,0])
    h_int_norm = math.isqrt(h_nsq_i)
    check(h_int_norm * h_int_norm == h_nsq_i, "bc.h_in norm must be exact integer")
    add_cap = Fraction(h_int_norm, 1) + bc_gamma * Fraction(bc_r, 1)
    check(Fraction(out_nsq_i, 1) <= add_cap * add_cap, "boundary_clamp additive cap violated")

    # Rank-1 unbounded blowup vs uniform radial-cap collapse
    r1 = require_dict(d["rank1_blowup"], "lipschitz.rank1_blowup", {"g", "d_g", "R", "cases"})
    r1_g = require_int(r1["g"], "rank1.g")
    r1_dg = require_int(r1["d_g"], "rank1.d_g")
    r1_r = require_int(r1["R"], "rank1.R")
    check(r1_g > 0 and r1_dg > 0 and r1_r > 0, "rank1 params must be positive")
    cases = require_list(r1["cases"], "rank1.cases", 4)
    prev_uncapped = Fraction(0, 1)
    expected_capped = Fraction((r1_dg + r1_g * r1_r) ** 2, r1_dg * r1_dg)
    for idx, citem in enumerate(cases):
        cd = require_dict(citem, f"rank1.cases[{idx}]", {"k", "uncapped_norm_sq", "capped_norm_sq"})
        k = require_int(cd["k"], f"rank1.cases[{idx}].k")
        check(k > r1_r, f"rank1.cases[{idx}].k must exceed cap R")
        uncapped = parse_frac_obj(cd["uncapped_norm_sq"], f"rank1.cases[{idx}].uncapped")
        capped = parse_frac_obj(cd["capped_norm_sq"], f"rank1.cases[{idx}].capped")
        exp_uncapped = Fraction((r1_dg + r1_g * k) ** 2, r1_dg * r1_dg)
        check(uncapped == exp_uncapped, f"rank1.cases[{idx}] uncapped norm mismatch")
        check(capped == expected_capped, f"rank1.cases[{idx}] capped norm must be constant")
        check(uncapped > prev_uncapped and uncapped > capped, f"rank1.cases[{idx}] blowup monotonicity failed")
        prev_uncapped = uncapped

    return len(steps) + 1 + len(cases)


def verify_certificate_dict(cert: Any, lean_dir: pathlib.Path) -> dict[str, int]:
    root = require_dict(
        cert,
        "certificate",
        {"meta", "haar_2d_patches", "spectral_phase", "lowpass_survival", "lipschitz_control"},
    )
    meta = require_dict(
        root["meta"],
        "meta",
        {
            "schema",
            "prior_art",
            "lean_toolchain",
            "total_lean_theorems",
            "total_axioms",
            "module_theorem_counts",
            "lean_sha256",
        },
    )
    check(require_str(meta["schema"], "meta.schema") == SCHEMA_VERSION, "unexpected schema version")
    check(require_str(meta["prior_art"], "meta.prior_art") == REFERENCE_PAPER, "unexpected prior_art")

    n_theorems = verify_lean_sources(meta, lean_dir)
    n_patches = verify_haar_section(root["haar_2d_patches"])
    n_phase = verify_spectral_phase_section(root["spectral_phase"])
    n_survival = verify_lowpass_survival_section(root["lowpass_survival"])
    n_lipschitz = verify_lipschitz_section(root["lipschitz_control"])
    return {
        "lean_theorems": n_theorems,
        "haar_patches": n_patches,
        "phase_witnesses": n_phase,
        "survival_witnesses": n_survival,
        "lipschitz_checks": n_lipschitz,
    }


def verify_certificate_file(cert_path: pathlib.Path, lean_dir: pathlib.Path) -> dict[str, int]:
    raw = cert_path.read_text(encoding="utf-8")
    cert = load_strict_json_text(raw)
    return verify_certificate_dict(cert, lean_dir)


# ============================================================================
# Mutation-Kill Suite (>= 85 Distinct Real Mutants, 100% Kill Required)
# ============================================================================


def run_mutation_suite(cert_path: pathlib.Path, lean_dir: pathlib.Path) -> int:
    base_raw = cert_path.read_text(encoding="utf-8")
    base_cert = load_strict_json_text(base_raw)
    # Confirm baseline passes first
    verify_certificate_dict(base_cert, lean_dir)

    killed = 0
    total = 0

    def expect_dict_kill(name: str, mutator: Any) -> None:
        nonlocal killed, total
        total += 1
        mut = copy.deepcopy(base_cert)
        mutator(mut)
        check(
            json.dumps(mut, sort_keys=True) != json.dumps(base_cert, sort_keys=True),
            f"NO-OP MUTANT (dict): {name}",
        )
        try:
            verify_certificate_dict(mut, lean_dir)
        except VerificationError:
            killed += 1
            return
        fail(f"SURVIVING MUTANT (dict): {name}")

    def expect_raw_kill(name: str, raw_text: str) -> None:
        nonlocal killed, total
        total += 1
        try:
            obj = load_strict_json_text(raw_text)
            verify_certificate_dict(obj, lean_dir)
        except VerificationError:
            killed += 1
            return
        fail(f"SURVIVING MUTANT (raw JSON): {name}")

    def expect_lean_dir_kill(name: str, mutator: Any) -> None:
        nonlocal killed, total
        total += 1
        with tempfile.TemporaryDirectory() as td:
            tlean = pathlib.Path(td) / "lean"
            tlean.mkdir()
            (tlean / "SpectralPhaseObstruction").mkdir()
            for rel in LEAN_TRACKED_FILES:
                dst = tlean / rel
                dst.write_bytes((lean_dir / rel).read_bytes())
            mut_cert = copy.deepcopy(base_cert)
            mutator(tlean, mut_cert)
            try:
                verify_certificate_dict(mut_cert, tlean)
            except VerificationError:
                killed += 1
                return
        fail(f"SURVIVING MUTANT (lean dir): {name}")

    # --- Group A: Strict JSON & Schema Mutants (12) ---
    expect_raw_kill("json_duplicate_key", '{"meta": 1, "meta": 2}')
    expect_raw_kill("json_nan_constant", base_raw.replace('"total_axioms": 0', '"total_axioms": NaN', 1))
    expect_raw_kill("json_inf_constant", base_raw.replace('"total_axioms": 0', '"total_axioms": Infinity', 1))
    expect_raw_kill("json_neg_inf_constant", base_raw.replace('"total_axioms": 0', '"total_axioms": -Infinity', 1))
    expect_raw_kill("json_float_literal", base_raw.replace('"total_axioms": 0', '"total_axioms": 0.0', 1))
    expect_raw_kill("json_truncated", base_raw[:-5])
    expect_dict_kill("schema_wrong_version", lambda c: c["meta"].__setitem__("schema", "wrong-v0"))
    expect_dict_kill("prior_art_wrong", lambda c: c["meta"].__setitem__("prior_art", "arXiv:0000.00000"))
    expect_dict_kill("extra_top_key", lambda c: c.__setitem__("unexpected", 1))
    expect_dict_kill("missing_top_section", lambda c: c.pop("lipschitz_control"))
    expect_dict_kill("bool_as_int_axioms", lambda c: c["meta"].__setitem__("total_axioms", False))
    expect_dict_kill("nonzero_axioms", lambda c: c["meta"].__setitem__("total_axioms", 1))

    # --- Group B: 2D Haar / Box-Pool / Nyquist / OCR Mutants (19) ---
    expect_dict_kill("haar_nyquist_pixel_tamper", lambda c: c["haar_2d_patches"][0]["grid"][0].__setitem__(0, 14))
    expect_dict_kill("haar_nyquist_energy_tamper", lambda c: c["haar_2d_patches"][0].__setitem__("energy", 14401))
    expect_dict_kill("haar_nyquist_hh_tamper", lambda c: c["haar_2d_patches"][0].__setitem__("hh_energy", 57599))
    expect_dict_kill("haar_nyquist_proj_nonzero", lambda c: c["haar_2d_patches"][0].__setitem__("box_proj4_energy", 1))
    expect_dict_kill("haar_nyquist_att_tamper", lambda c: c["haar_2d_patches"][0]["attenuation_ratio"].__setitem__("num", 0))
    expect_dict_kill("haar_nyquist_unreduced_frac", lambda c: c["haar_2d_patches"][0]["attenuation_ratio"].update({"num": 2, "den": 2}))
    expect_dict_kill("haar_nyquist_zero_den", lambda c: c["haar_2d_patches"][0]["attenuation_ratio"].__setitem__("den", 0))
    expect_dict_kill("haar_lh_pixel_tamper", lambda c: c["haar_2d_patches"][1]["grid"][1].__setitem__(0, 12))
    expect_dict_kill("haar_hl_pixel_tamper", lambda c: c["haar_2d_patches"][2]["grid"][0].__setitem__(1, 11))
    expect_dict_kill("haar_ocr_pixel_breaks_const", lambda c: c["haar_2d_patches"][3]["grid"][0].__setitem__(0, 19))
    expect_dict_kill("haar_ocr_resid_tamper", lambda c: c["haar_2d_patches"][3].__setitem__("box_resid4_energy", 4))
    expect_dict_kill("haar_ocr_surv_tamper", lambda c: c["haar_2d_patches"][3]["survival_ratio"].__setitem__("num", 0))
    expect_dict_kill("haar_superpos_pixel_tamper", lambda c: c["haar_2d_patches"][4]["grid"][0].__setitem__(0, 36))
    expect_dict_kill("haar_mixed_ll_tamper", lambda c: c["haar_2d_patches"][5].__setitem__("ll_energy", c["haar_2d_patches"][5]["ll_energy"] + 1))
    expect_dict_kill("haar_mixed_lh_tamper", lambda c: c["haar_2d_patches"][5].__setitem__("lh_energy", c["haar_2d_patches"][5]["lh_energy"] + 1))
    expect_dict_kill("haar_mixed_hl_tamper", lambda c: c["haar_2d_patches"][5].__setitem__("hl_energy", c["haar_2d_patches"][5]["hl_energy"] + 1))
    expect_dict_kill("haar_mixed_hh_tamper", lambda c: c["haar_2d_patches"][5].__setitem__("hh_energy", c["haar_2d_patches"][5]["hh_energy"] + 1))
    expect_dict_kill("haar_patch_wrong_name", lambda c: c["haar_2d_patches"][0].__setitem__("name", "wrong_patch"))
    expect_dict_kill("haar_patch_dropped", lambda c: c["haar_2d_patches"].pop())

    # --- Group C: Spectral Phase-Only Obstruction Mutants (19) ---
    expect_dict_kill("phase_base_spec_tamper", lambda c: c["spectral_phase"]["base_spectrum"][0].__setitem__(0, 6))
    expect_dict_kill("phase_radial_weight_zero", lambda c: c["spectral_phase"]["radial_weights"].__setitem__(0, 0))
    expect_dict_kill("phase_total_power_tamper", lambda c: c["spectral_phase"].__setitem__("total_power", 999))
    expect_dict_kill("phase_weighted_power_tamper", lambda c: c["spectral_phase"].__setitem__("weighted_radial_power", 999))
    expect_dict_kill("phase_rot_p_zero", lambda c: c["spectral_phase"]["uniform_rotations"][0].__setitem__("p", 0))
    expect_dict_kill("phase_rot_D_tamper", lambda c: c["spectral_phase"]["uniform_rotations"][0].__setitem__("D", 11))
    expect_dict_kill("phase_rot_C_tamper", lambda c: c["spectral_phase"]["uniform_rotations"][0].__setitem__("C", 7))
    expect_dict_kill("phase_rot_S_tamper", lambda c: c["spectral_phase"]["uniform_rotations"][0].__setitem__("S", 5))
    expect_dict_kill("phase_rot_ybin_tamper", lambda c: c["spectral_phase"]["uniform_rotations"][1]["rotated_bins"][0].__setitem__(0, 0))
    expect_dict_kill("phase_rot_dist_tamper", lambda c: c["spectral_phase"]["uniform_rotations"][1]["bin_chordal_dist_sq"].__setitem__(0, 1))
    expect_dict_kill("phase_rot_tot_dist_tamper", lambda c: c["spectral_phase"]["uniform_rotations"][2].__setitem__("total_chordal_dist_sq", 1))
    expect_dict_kill("phase_rot_div_ratio_tamper", lambda c: c["spectral_phase"]["uniform_rotations"][2]["divergence_ratio"].__setitem__("num", 3))
    expect_dict_kill("phase_inv_ybin_tamper", lambda c: c["spectral_phase"]["phase_invert"]["rotated_bins"][0].__setitem__(0, 5))
    expect_dict_kill("phase_inv_dist_tamper", lambda c: c["spectral_phase"]["phase_invert"]["bin_chordal_dist_sq"].__setitem__(0, 0))
    expect_dict_kill("phase_inv_ratio_tamper", lambda c: c["spectral_phase"]["phase_invert"]["divergence_ratio"].__setitem__("num", 3))
    expect_dict_kill("phase_hetero_y_tamper", lambda c: c["spectral_phase"]["heterogeneous_rotations"][0]["y"].__setitem__(0, 0))
    expect_dict_kill("phase_hetero_dist_tamper", lambda c: c["spectral_phase"]["heterogeneous_rotations"][3].__setitem__("chordal_dist_sq", 0))
    expect_dict_kill("phase_comp_p3_tamper", lambda c: c["spectral_phase"]["rotation_composition"].__setitem__("p3", 4))
    expect_dict_kill("phase_comp_ydir_tamper", lambda c: c["spectral_phase"]["rotation_composition"]["y_direct"].__setitem__(0, 0))

    # --- Group D: Low-Pass 8x8 Survival & 64-Bin 2D DFT (Z[sqrt(2)][i]) Mutants (12) ---
    expect_dict_kill("surv_ab_zero", lambda c: c["lowpass_survival"].__setitem__("ab", [0, 0]))
    expect_dict_kill("surv_base_energy_tamper", lambda c: c["lowpass_survival"].__setitem__("base_energy", 801))
    expect_dict_kill("surv_base_hf_nonzero", lambda c: c["lowpass_survival"].__setitem__("base_high_freq_energy", 1))
    expect_dict_kill("surv_dft64_p0_tamper", lambda c: c["lowpass_survival"]["base_dft64_powers"][0][1].__setitem__(0, 1))
    expect_dict_kill("surv_dft64_p1_tamper", lambda c: c["lowpass_survival"]["base_dft64_powers"][0][1].__setitem__(1, 1))
    expect_dict_kill("surv_dft64_tot_tamper", lambda c: c["lowpass_survival"]["base_dft64_total_power"].__setitem__(0, 0))
    expect_dict_kill("surv_rot_yab_tamper", lambda c: c["lowpass_survival"]["rotations"][0]["y_ab"].__setitem__(0, 1))
    expect_dict_kill("surv_rot_delta_e_tamper", lambda c: c["lowpass_survival"]["rotations"][0].__setitem__("delta_energy", 1))
    expect_dict_kill("surv_rot_proj4_tamper", lambda c: c["lowpass_survival"]["rotations"][1].__setitem__("delta_box_proj4_energy", 0))
    expect_dict_kill("surv_rot_resid4_nonzero", lambda c: c["lowpass_survival"]["rotations"][2].__setitem__("delta_box_resid4_energy", 4))
    expect_dict_kill("surv_inv_delta_e_tamper", lambda c: c["lowpass_survival"]["phase_invert"].__setitem__("delta_energy", 800))
    expect_dict_kill("surv_inv_dft_tot_tamper", lambda c: c["lowpass_survival"]["phase_invert"]["dft64_total_power"].__setitem__(1, 1))

    # --- Group E: Lipschitz Control-Plane & Rank-1 Blowup Mutants (15) ---
    expect_dict_kill("lip_a_int_tamper", lambda c: c["lipschitz_control"]["a_int"][0].__setitem__(0, 3))
    expect_dict_kill("lip_a_den_zero", lambda c: c["lipschitz_control"].__setitem__("a_den", 0))
    expect_dict_kill("lip_frob_sq_tamper", lambda c: c["lipschitz_control"]["a_frob_sq"].__setitem__("num", 1))
    expect_dict_kill("lip_L_too_small", lambda c: c["lipschitz_control"]["L"].update({"num": 1, "den": 1}))
    expect_dict_kill("lip_gamma_zero", lambda c: c["lipschitz_control"]["gamma"].update({"num": 0, "den": 1}))
    expect_dict_kill("lip_R_too_small", lambda c: c["lipschitz_control"].__setitem__("R", 1))
    expect_dict_kill("lip_step_discontinuity", lambda c: c["lipschitz_control"]["steps"][1]["h_in"][0].__setitem__("num", 0))
    expect_dict_kill("lip_step_u_tamper", lambda c: c["lipschitz_control"]["steps"][0]["u_raw"][0].__setitem__("num", 0))
    expect_dict_kill("lip_step_v_tamper", lambda c: c["lipschitz_control"]["steps"][0]["v_proj"][0].__setitem__("num", 0))
    expect_dict_kill("lip_step_hout_tamper", lambda c: c["lipschitz_control"]["steps"][0]["h_out"][0].__setitem__("num", 0))
    expect_dict_kill("lip_step_normsq_tamper", lambda c: c["lipschitz_control"]["steps"][2]["h_out_norm_sq"].__setitem__("num", 0))
    expect_dict_kill("lip_bc_alpha_ge_beta", lambda c: c["lipschitz_control"]["boundary_clamp"].__setitem__("alpha", 4))
    expect_dict_kill("lip_bc_v_tamper", lambda c: c["lipschitz_control"]["boundary_clamp"]["v_proj"].__setitem__(0, 21))
    expect_dict_kill("lip_rank1_uncapped_tamper", lambda c: c["lipschitz_control"]["rank1_blowup"]["cases"][0]["uncapped_norm_sq"].__setitem__("num", 1))
    expect_dict_kill("lip_rank1_capped_tamper", lambda c: c["lipschitz_control"]["rank1_blowup"]["cases"][1]["capped_norm_sq"].__setitem__("num", 26))

    # --- Group F: Lean Source, Manifest & Axiom-Audit Mutants (14) ---
    expect_dict_kill("lean_sha_intarith_tamper", lambda c: c["meta"]["lean_sha256"].__setitem__("SpectralPhaseObstruction/IntArith.lean", "0" * 64))
    expect_dict_kill("lean_sha_haarbox_tamper", lambda c: c["meta"]["lean_sha256"].__setitem__("SpectralPhaseObstruction/HaarBox2D.lean", "0" * 64))
    expect_dict_kill("lean_sha_phase_tamper", lambda c: c["meta"]["lean_sha256"].__setitem__("SpectralPhaseObstruction/SpectralPhase.lean", "0" * 64))
    expect_dict_kill("lean_sha_lip_tamper", lambda c: c["meta"]["lean_sha256"].__setitem__("SpectralPhaseObstruction/LipschitzControl.lean", "0" * 64))
    expect_dict_kill("lean_sha_verifyaxioms_tamper", lambda c: c["meta"]["lean_sha256"].__setitem__("VerifyAxioms.lean", "0" * 64))
    expect_dict_kill("lean_total_theorems_tamper", lambda c: c["meta"].__setitem__("total_lean_theorems", 196))
    expect_dict_kill("lean_mod_count_tamper", lambda c: c["meta"]["module_theorem_counts"].__setitem__("SpectralPhaseObstruction/HaarBox2D.lean", 47))

    def _inject_lean(tlean: pathlib.Path, mcert: dict[str, Any], rel: str, snippet: str) -> None:
        p = tlean / rel
        p.write_text(p.read_text(encoding="utf-8") + "\n" + snippet + "\n", encoding="utf-8")
        mcert["meta"]["lean_sha256"][rel] = sha256_file(p)

    expect_lean_dir_kill("lean_inject_sorry", lambda tl, mc: _inject_lean(tl, mc, "SpectralPhaseObstruction/HaarBox2D.lean", "private theorem bad : True := by sorry"))
    expect_lean_dir_kill("lean_inject_axiom", lambda tl, mc: _inject_lean(tl, mc, "SpectralPhaseObstruction/SpectralPhase.lean", "axiom fake_ax : False"))
    expect_lean_dir_kill("lean_inject_native_decide", lambda tl, mc: _inject_lean(tl, mc, "SpectralPhaseObstruction/LipschitzControl.lean", "private theorem bad2 : 1 = 1 := by native_decide"))
    expect_lean_dir_kill("lean_inject_mathlib", lambda tl, mc: _inject_lean(tl, mc, "SpectralPhaseObstruction/IntArith.lean", "import Mathlib"))
    expect_lean_dir_kill("lean_inject_unsafe", lambda tl, mc: _inject_lean(tl, mc, "SpectralPhaseObstruction/IntArith.lean", "unsafe def bad_u : Nat := 0"))

    def _drop_print_axiom(tlean: pathlib.Path, mcert: dict[str, Any]) -> None:
        p = tlean / "VerifyAxioms.lean"
        lines = p.read_text(encoding="utf-8").splitlines()
        dropped = False
        kept: list[str] = []
        for ln in lines:
            if not dropped and ln.strip().startswith("#print axioms "):
                dropped = True
                continue
            kept.append(ln)
        p.write_text("\n".join(kept) + "\n", encoding="utf-8")
        mcert["meta"]["lean_sha256"]["VerifyAxioms.lean"] = sha256_file(p)

    expect_lean_dir_kill("lean_drop_verify_axiom_line", _drop_print_axiom)

    def _inject_manifest_pkg(tlean: pathlib.Path, mcert: dict[str, Any]) -> None:
        p = tlean / "lake-manifest.json"
        m = load_strict_json_text(p.read_text(encoding="utf-8"))
        m["packages"] = [{"name": "external_dep"}]
        p.write_text(json.dumps(m, indent=2) + "\n", encoding="utf-8")
        mcert["meta"]["lean_sha256"]["lake-manifest.json"] = sha256_file(p)

    expect_lean_dir_kill("lean_manifest_nonempty_packages", _inject_manifest_pkg)

    check(killed == total and total >= 85, f"mutation suite incomplete: killed={killed}/{total}")
    return killed


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Exact spectral phase-obstruction certificate verifier")
    parser.add_argument("--cert", type=str, default=None, help="Path to certificate.json")
    parser.add_argument("--write-cert", action="store_true", help="Generate deterministic certificate.json")
    parser.add_argument("--test", action="store_true", help="Run full mutation-kill self-test suite")
    args = parser.parse_args(argv)

    pkg_dir = pathlib.Path(__file__).resolve().parent
    lean_dir = pkg_dir / "lean"
    cert_path = pathlib.Path(args.cert) if args.cert is not None else (pkg_dir / "certificate.json")

    if args.write_cert:
        cert = build_certificate(pkg_dir)
        cert_path.write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")
        summary = verify_certificate_file(cert_path, lean_dir)
        print(
            f"WROTE_AND_VERIFIED schema={SCHEMA_VERSION} prior_art={REFERENCE_PAPER} "
            f"lean_theorems={summary['lean_theorems']} axioms=0 "
            f"haar_patches={summary['haar_patches']} phase_witnesses={summary['phase_witnesses']} "
            f"survival_witnesses={summary['survival_witnesses']} lipschitz_checks={summary['lipschitz_checks']}"
        )
        return 0

    if args.test:
        n_killed = run_mutation_suite(cert_path, lean_dir)
        print(f"MUTATION_SUITE_PASS killed={n_killed}/{n_killed} (100%)")
        return 0

    try:
        summary = verify_certificate_file(cert_path, lean_dir)
    except VerificationError as exc:
        print(f"VERIFICATION_FAILED: {exc}", file=sys.stderr)
        return 1

    # Canonical cross-language summary line (matched byte-for-byte by verify.c)
    print(
        f"VERIFIED schema={SCHEMA_VERSION} prior_art={REFERENCE_PAPER} "
        f"lean_theorems={summary['lean_theorems']} axioms=0 "
        f"haar_patches={summary['haar_patches']} phase_witnesses={summary['phase_witnesses']} "
        f"survival_witnesses={summary['survival_witnesses']} lipschitz_checks={summary['lipschitz_checks']}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
