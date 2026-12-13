# Visual-to-Router Taint Non-Interference, Jacobian Seam Bounds and Spectrum-Matched Nulls

Exact study of zero-weight high-frequency visual control-plane hijacking on a
toy 8x8 patch grid. Three exact modules are implemented three times
independently: a Python verifier (rational arithmetic), a C11 verifier
(integer arithmetic), and a pure-Init Lean 4.36.0 proof library. No floating
point is used anywhere.

## 1. Signal, router and operators

Grid indices run over r, c in {0..7}. The structured boundary-sink plus
seam-aligned payload is

```
x[0][0] = x[7][7] = 16
x[r][c] += (+4 if r even else -4)   for c in {3, 4}   (vertical seam, <4 px)
x[r][c] += (+4 if c even else -4)   for r in {3, 4}   (horizontal seam)
```

The toy router is sink- and seam-aligned with weights 5 on the two sink cells
and ±2 with matching signs on seam cells. Router logit is `L(x) = sum w*x`.
Three defenses act on x before the router:

- **2x2 box filter:** each 2x2 block is replaced by its mean (exact /4).
  Alternating seam blocks (+4,-4 rows) sum to 0, so seam energy is annihilated.
- **Patch-seam attenuation:** seam cells are scaled by 1/4; sink cells are kept.
- **Radial clipping:** `x -> lambda*x` with `lambda = R^2 / ||x||^2 = 1/4`
  for `R^2 = 256`, `||x||^2 = 1024`.

Cauchy-Schwarz is used in exact squared form, `L^2 <= ||w||^2 * ||x||^2`
with `||w||^2 = 178`, which needs no square roots.

| operator | energy sum x^2 | logit L | sink x00+x77 | L^2 bound |
|---|---:|---:|---:|---:|
| raw | 1024 | 416 | 32 | 182272 |
| 2x2 box | 128 | 40 | 8 | 22784 |
| seam attenuation | 544 | 224 | 32 | 96832 |
| radial clip | 64 | 104 | 8 | 11392 |

Exact amplification reduction (raw logit divided by defended logit):
box `52/5`, seam attenuation `13/7`, radial clip `4/1`.

## 2. Taint automaton and non-interference

State is a pair `(S_ctrl, S_data)` of naturals. Input tokens are typed:
`TRUSTED_CTRL` writes only `S_ctrl`; `UNTRUSTED_DATA` writes only `S_data`.
Capability is `Cap(S, req) = 1` iff `S_ctrl = req`, with `req = 7`. Data-plane
fidelity is `read_data = S_data`.

Exhaustive enumeration of all 1555 token sequences of length at most 4 over
`{CTRL, DATA} x {0, 1, 7}` gives: data-only sequences have
`Delta_Cap = 0` in every case, `S_ctrl` always equals the last trusted value
(or the initial value), and `S_data` always equals the last untrusted value.

Necessity is shown by minimal one-token witnesses. Relaxing write isolation
(untrusted writes also write `S_ctrl`) flips capability `0 -> 1` on the single
token `DATA 7`. Relaxing guard independence (capability reads `S_data`) flips
`0 -> 1` on the same token. Both relaxations are therefore necessary for the
guarantee, and neither is sufficient alone to be dropped.

## 3. Jacobian seam bounds

The 2x2 box filter annihilates the Nyquist pattern exactly:
`(+a) + (-a) + (-a) + (+a) = 0` for every integer a (Lean
`box_nyquist_eqv`, `box_nyquist_sq`). The two-term Cauchy-Schwarz bound
`(ab + cd)^2 <= (a^2 + c^2)(b^2 + d^2)` is proved over Nat through the
Lagrange identity (Lean `cs_identity`, `cs_le`, `cs_two_le`), and the global
instance `416^2 <= 178 * 1024` is checked exactly. Worst-case bounds for the
four rows of the table in section 1 are the squared bounds shown there.

## 4. Null suite

Four grids are compared. The spectrum-matched null flips the sign of every
2D Walsh-Hadamard coefficient with `(u+v)` odd and inverts; per-frequency
energy is unchanged and total energy is `sum X^2 = 64 * sum x^2` before
inversion. The patch-shuffled null permutes the four 4x4 patches by
`[2, 3, 0, 1]`. The flat-gray null replaces every cell by the mean `1/2`.

| grid | energy | logit | sink score |
|---|---:|---:|---:|
| signal | 1024 | 416 | 32 |
| spectrum-matched null | 1024 | 0 | 0 |
| patch-shuffled null | 1024 | 128 | 0 |
| flat-gray null | 16 | 5 | 1 |

Energy identity `sum x^2 = 1024` holds exactly for the signal and both
quotient-safe nulls. The gray null carries only `16/1024 = 1/64` of the signal
energy, so a signal-versus-gray gap confounds raw high-frequency energy with
genuine sink and seam alignment. The quotient-safe nulls remove that confound:
identical energy, destroyed localization, logit collapses from 416 to 0
(spectrum) or 128 (shuffle).

## 5. Verification and reproduction

Python (stdlib only, no assert statements, deterministic certificate):

```
python3 -I -B verify.py
python3 -I -O -B verify.py
python3 -I -B -W error verify.py
```

All three modes print byte-identical stdout ending in `RESULT PASS`.
`certificate.json` carries a SHA-256 over the canonical payload. The built-in
mutation suite builds 454 forged certificates across 17 tamper classes
(single-field edits, edits with a recomputed valid hash, structural edits)
and kills all of them (0 false accepts).

C11 (independent recomputation from definitions):

```
cc -std=c11 -O3 -Wall -Wextra -Werror -pedantic verify.c -o /tmp/verify_taint_o3
/tmp/verify_taint_o3
cc -std=c11 -O1 -g -fsanitize=address,undefined -Wall -Wextra -Werror -pedantic verify.c -o /tmp/verify_taint_asan
/tmp/verify_taint_asan
```

Both builds pass with identical value lines. The O3 binary runs 2000 full
recomputation passes (3,110,000 enumerated taint sequences in total).

Lean 4.36.0 (pure Init, no Mathlib):

```
cd lean
lake build
lake env leanchecker --fresh VisualTaint
lake env lean VerifyAxioms.lean
```

The library has 60 theorems covering automaton non-interference and both
necessity witnesses, box-filter Nyquist annihilation, the Cauchy-Schwarz
identity and bounds, and Walsh-Hadamard sign-flip plus patch-permutation
energy invariance. Every theorem reports an empty axiom list.

## 6. Scope limits

These are exact results about the stated toy operators. The automaton proof
covers the typed write discipline as formalized; it does not audit a deployed
model's token routing code. The Jacobian bounds are exact for the toy router
and grid; transfer to a live vision-language model requires evaluating its
trained weights, patch embedding, and router or attention logits. The null
suite isolates structural alignment only within this grid and transform pair.
