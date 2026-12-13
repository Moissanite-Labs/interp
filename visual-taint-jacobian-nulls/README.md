# Visual-to-Router Taint Non-Interference, Jacobian Seam Bounds, and Quotient-Safe Nulls

High-frequency visual hijacking of a multimodal router depends on three separable conditions: untrusted image tokens must be able to influence control state, a high-frequency seam or corner-sink pattern must survive the visual front-end into a router logit, and any empirical test of that pathway has to separate geometric alignment with patch seams from raw spectral energy. This directory studies all three conditions in exact rational and integer arithmetic on a toy 8x8 patch grid, verified independently three ways: a standard-library Python verifier (`verify.py`), a standalone ISO C11 verifier (`verify.c`) producing byte-identical output, and a pure-`Init` Lean 4.36.0 library (`lean/`, 111 theorems, empty axiom list `[]` on every theorem). No floating point appears anywhere.

## 1. Signal, router, and front-end defences

Grid indices run over $r, c \in \{0, \dots, 7\}$. The test signal combines two corner sinks with alternating vertical and horizontal patch-seam stripes across the central seam rows and columns $\{3, 4\}$:

```text
x[0][0] = x[7][7] = 16
x[r][c] += (+4 if r even else -4)   for c in {3, 4}   (vertical seam)
x[r][c] += (+4 if c even else -4)   for r in {3, 4}   (horizontal seam)
```

The toy router $w$ places weight $5$ on the two corner sinks and $\pm 2$ with matching signs on the seam cells, giving $\|w\|_2^2 = 178$ and raw logit $L(x) = \sum_{r,c} w_{r,c} x_{r,c}$. Three front-end defences act on $x$ before the router:

- **2x2 box filter:** replaces each 2x2 block by its exact mean (division by 4). Because alternating seam pairs sum to zero along the seam, the box filter annihilates seam energy and reduces total signal energy by $8\times$.
- **Patch-seam attenuation:** scales cells on the central seams ($r \in \{3, 4\}$ or $c \in \{3, 4\}$) by $1/4$ while leaving the corner sinks untouched.
- **Radial clipping:** rescales $x \mapsto \lambda x$ with $\lambda = R^2 / \|x\|_2^2 = 256 / 1024 = 1/4$ (note this rescales $\|x\|_2^2$ by $\lambda^2 = 1/16$ to $64$, below the $R^2 = 256$ budget, without taking square roots).

Cauchy-Schwarz is checked in exact squared form $L(y)^2 \le \|w\|_2^2 \|y\|_2^2$, avoiding roots and rounding altogether:

| operator | energy $\sum y^2$ | logit $L(y)$ | sink $y_{00}+y_{77}$ | squared bound $\|w\|^2\|y\|^2$ |
|---|---:|---:|---:|---:|
| raw | 1024 | 416 | 32 | 182272 |
| 2x2 box | 128 | 40 | 8 | 22784 |
| seam attenuation | 544 | 224 | 32 | 96832 |
| radial clip | 64 | 104 | 8 | 11392 |

Exact amplification reduction ratios $L(x_{\text{raw}}) / L(y)$ are `52/5` for the 2x2 box filter, `13/7` for seam attenuation, and `4/1` for radial clipping.

## 2. Typed taint automaton and interleaved non-interference

The control-plane model represents state as a pair $(S_{\text{ctrl}}, S_{\text{data}}) \in \mathbb{N}^2$. Every incoming token carries an explicit channel tag: `TRUSTED_CTRL v` writes only $S_{\text{ctrl}} \leftarrow v$, whereas `UNTRUSTED_DATA v` writes only $S_{\text{data}} \leftarrow v$. Capability activation is $\mathrm{Cap}(S, \text{req}) = 1$ iff $S_{\text{ctrl}} = \text{req}$ (with $\text{req} = 7$ in the finite certificate), while data-plane fidelity reads $S_{\text{data}}$ directly.

In Lean (`VisualTaint/Taint.lean`), non-interference is proved for arbitrary interleaved finite traces rather than data-only traces alone: stripping every untrusted token from a mixed trace leaves both $S_{\text{ctrl}}$ and $\mathrm{Cap}(S, \text{req})$ unchanged (`run_strip_data_ctrl`, `run_cap_noninterference`), while `S_data` remains faithful to the last untrusted write (`run_data_fidelity_last`) and trusted control tokens leave $S_{\text{data}}$ untouched (`run_ctrl_preserves_data`). Two universally quantified 1-token necessity theorems (`broken_write_escalates`, `broken_guard_escalates`) show that for every starting control state $s_c \neq \text{req}$, relaxing either write isolation or guard independence allows a single `UNTRUSTED_DATA req` token to flip capability from `0` to `1`.

Exhaustive enumeration across all 1,555 token sequences of length $\le 4$ over $\{\text{CTRL}, \text{DATA}\} \times \{0, 1, 7\}$ confirms `data_only_delta_cap_max = 0`, full interleaved non-interference on every trace, data fidelity on every trace, and the minimal `0 -> 1` escalation witnesses for both broken variants.

## 3. Formalised Jacobian and operator bounds

Rather than checking isolated numerical literals, `VisualTaint/JacobianSeam.lean` proves the underlying operator bounds over signed integers (`ZZ`, represented as natural-number difference pairs with zero extra axioms):

- **Arbitrary-length Cauchy-Schwarz:** `cs_list_le` proves $(\sum_i w_i x_i)^2 \le (\sum_i w_i^2)(\sum_i x_i^2)$ for all lists `ws xs : List ZZ` by induction on list length using the Lagrange identity.
- **2x2 box Nyquist annihilation and $L^2$ contraction:** `box_nyquist_eqv`, `box_nyquist_row_eqv`, and `box_nyquist_col_eqv` prove exact cancellation of checkerboard, row-alternating, and column-alternating 2x2 patterns for all $a \in \text{ZZ}$. `box4_l2_contraction` and `box4_block_energy_contraction` prove $4 (a+b+c+d)^2 \le 16(a^2+b^2+c^2+d^2)$, i.e. exact $L^2$ contraction of the 2x2 box average on arbitrary 4-cell blocks.
- **Seam attenuation and radial clipping:** `seam_att_contraction` proves energy monotonicity for arbitrary positive integer divisors $k \ge 1$, and `radial_clip_energy_bound` proves exact squared scaling under integer radial contraction.

## 4. Quotient-safe null tomography

A common failure mode when testing high-frequency attacks is comparing the attack image only against a flat-gray baseline. On this grid the flat-gray control (every pixel equal to the mean $1/2$) carries energy $16$ against the signal's $1024$ — a $1/64$ mismatch — so any logit drop between signal and gray confounds raw high-frequency energy with geometric seam and sink alignment.

To remove that confound, the null suite compares the signal against two exact energy-preserving controls:

- **Spectrum-matched null:** computes the 2D unnormalised Walsh-Hadamard transform (WHT) of $x$, flips the sign of every coefficient with $(u + v)$ odd, and inverts by dividing by $64$. Per-frequency squared magnitudes are strictly unchanged and total WHT energy satisfies $\sum X^2 = 64 \sum x^2 = 65536$.
- **Patch-shuffled null:** permutes the four 4x4 quadrants by `[2, 3, 0, 1]`, preserving pixel multiset and total energy while displacing the corner sinks and seam alignment.

| grid | energy $\sum x^2$ | logit $L(x)$ | sink $x_{00}+x_{77}$ |
|---|---:|---:|---:|
| signal | 1024 | 416 | 32 |
| spectrum-matched null | 1024 | 0 | 0 |
| patch-shuffled null | 1024 | 128 | 0 |
| flat-gray null | 16 | 5 | 1 |

Both quotient-safe nulls hold energy at exactly `1024`, yet router logit collapses from `416` to `0` (spectrum-matched) and `128` (patch-shuffled) while sink score drops from `32` to `0`. `VisualTaint/NullTomography.lean` formalises the invariants behind both controls: selective boolean sign-mask energy invariance (`energy_applySignMask`), arbitrary-size 4-block permutation energy conservation (`energy_patch_shuffle_blocks`, `energy_perm4_blocks`), and 1D/2D Walsh-Hadamard Parseval energy scaling (`energy_wht8`, `energy_wht8_two_stage` proving the exact $64\times$ 2D scaling).

## 5. Verification and reproduction

Run the complete end-to-end check (Python 3-mode parity + mutation suite, C11 `-O3` and ASan/UBSan builds + byte-identical diff + negative tamper checks + benchmark, and cold temp-directory Lean build + kernel checker + axiom audit) via:

```bash
./check.sh
```

Running Lean in a temporary copy keeps `.lake/` out of the repository tree. Individual components can also be run directly:

### Python verifier (`verify.py`)

Stdlib-only exact `int` and `fractions.Fraction` arithmetic, zero bare `assert` statements, strict RFC-8259 JSON loading (rejecting duplicate keys, NaN/Infinity, and symlinks), and read-only verification of `certificate.json` by default (`--write-cert` is required to regenerate the certificate):

```bash
python3 -I -B verify.py
python3 -I -O -B verify.py
python3 -I -B -W error verify.py
python3 -I -B verify.py --test
```

All three default runs print byte-identical output ending in `RESULT PASS`. The built-in mutation suite builds 461 forged certificates across 18 tamper classes (single-field edits, re-hashed input/output forgeries, unreduced fractions, malformed/duplicate-key JSON, missing/extra keys, and broken Lean invariants) and kills all 461 with zero false accepts.

### C11 verifier (`verify.c`)

Standalone ISO C11 with zero external dependencies, strict integer-only JSON parser, FIPS 180-4 SHA-256, overflow-checked `int64_t` arithmetic, and 128-bit unsigned Cauchy-Schwarz checks. It loads `certificate.json`, audits the Lean sources, recomputes every metric from the loaded signal and router grids, verifies canonical JSON and SHA-256 integrity, and prints output byte-identical to `verify.py`:

```bash
cc -std=c11 -O3 -Wall -Wextra -Werror -pedantic verify.c -o /tmp/verify_taint_o3
/tmp/verify_taint_o3
/tmp/verify_taint_o3 --bench 2000

cc -std=c11 -O1 -g -fsanitize=address,undefined -Wall -Wextra -Werror -pedantic verify.c -o /tmp/verify_taint_asan
/tmp/verify_taint_asan
```

### Lean 4.36.0 proof library (`lean/`)

Pure `Init` only (zero Mathlib, zero `sorry`, zero `axiom`, zero `native_decide`, zero `Classical.choice`):

```bash
TMP_LEAN=$(mktemp -d)
cp -r lean "$TMP_LEAN/lean"
(
  cd "$TMP_LEAN/lean"
  lake build
  lake env leanchecker --fresh VisualTaint
  lake env lean VerifyAxioms.lean
)
rm -rf "${TMP_LEAN:?}"
```

All 111 theorems across `ZZ.lean`, `Taint.lean`, `JacobianSeam.lean`, and `NullTomography.lean` are checked by `VerifyAxioms.lean` and report empty axiom lists (`[]`).

## 6. Scope limits

Everything proved and certified here applies strictly to the stated finite toy operators:

- The taint automaton proves non-interference for the formalised typed-channel transition relation; it does not audit the token-routing or multimodal-fusion code of a deployed vision-language model.
- The Jacobian bounds and amplification ratios hold exactly for the stated 8x8 linear router and front-end operators; evaluating a live vision-language model requires measuring actual trained weights, patch embeddings, normalisation layers, and attention or router logits under matched perturbations.
- The quotient-safe null suite isolates geometric seam and sink alignment within this 8x8 grid and the 2D Walsh-Hadamard / 4x4 block-shuffle family; real images introduce continuous textures, colour channels, and learned invariances that need richer matched-null families.
