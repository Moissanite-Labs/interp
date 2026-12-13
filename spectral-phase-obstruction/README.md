# Exact Discrete 2D Box/Nyquist Attenuation & Spectral Phase-vs-Amplitude Obstruction

Linear spatial low-pass filtering defeats high-frequency checkerboard and stripe carriers completely because $2\times 2$ box pooling is an exact orthogonal projection onto the `LL` Haar subspace; by the same geometry, it cannot attenuate an in-band perturbation that preserves every radial Fourier magnitude while rotating spectral phase. This directory holds a self-contained, four-layer exact certificate (pure-`Init` Lean 4, exact rational Python, strict ISO C11, and a 91-mutant falsification suite) establishing that structural boundary and pairing it with a Lipschitz-bounded residual control-plane cap that closes the remaining norm-explosion channel.

## Prior Art and Scope

Empirical spectral-domain attacks on multimodal language models—specifically the phase- and frequency-selective attention-removal construction of Daizong Liu, Junhao Dong, Zhiyuan Ma, Xiaoye Qu, Xiang Fang, Runwei Guan, Keke Tang, Jianfeng Dong, and Yew-Soon Ong, *"Forbid Your Attention: Fooling Multimodal Large Language Models by Selectively Removing Intrinsic Focus in Spectral Domain"* ([arXiv:2609.00788](https://arxiv.org/abs/2609.00788))—motivate the obstruction analysed here and are credited as established prior art (`N0`). What this package contributes is not a new empirical attack, nor a heuristic detector, but an exact, machine-checked algebraic characterisation over $\mathbb{Z}$ and $\mathbb{Q}$ showing precisely which perturbations linear spatial/magnitude filters eliminate, why pure phase rotations evade every isotropic magnitude detector without triggering high-frequency attenuation, and what operator-norm plus radial-cap invariant is required downstream to bound residual state growth.

## Main Results Formalised

All theorems live in pure-`Init` Lean 4 (`v4.36.0`, zero external dependencies in `lake-manifest.json`, zero `sorry`, zero `axiom`, zero `native_decide`) and are checked by `lake env leanchecker --fresh SpectralPhaseObstruction` alongside a per-theorem `#print axioms` audit confirming `197/197` theorems depend on `[]` (no axioms, not even `propext`, `Classical.choice`, or `Quot.sound`).

1. **Exact Discrete $2\times 2$ Box-Pool vs 2D Haar/Walsh–Hadamard Annihilation** (`lean/SpectralPhaseObstruction/HaarBox2D.lean`, 48 theorems):
   - Every $2\times 2$ integer block decomposes orthogonally into `(LL, LH, HL, HH)` with exact single-block and arbitrary-grid Parseval identity $4\|X\|_F^2 = \|LL\|_F^2 + \|LH\|_F^2 + \|HL\|_F^2 + \|HH\|_F^2$ and exact inverse reconstruction `invHaar4 (haar b) = 4 b`.
   - The cleared-denominator $2\times 2$ box projection `boxProj4` sends all three Nyquist subbands identically to zero (`LH = HL = HH = 0`), preserves `100%` of the `LL` subband, is idempotent and linear, stands orthogonal to the residual `boxResid4`, and obeys the exact Pythagorean energy split $16\|X\|_F^2 = \|\mathrm{boxProj4}(X)\|_F^2 + \|\mathrm{boxResid4}(X)\|_F^2$.
   - Consequently, Nyquist checkerboard $(-1)^{i+j}$, horizontal `HL`, and vertical `LH` carriers undergo `100%` attenuation, while block-constant piecewise OCR strokes suffer `0%` distortion and are recovered identically from `OCR + Nyquist` superpositions.

2. **Exact Spectral Phase-Only Obstruction & Low-Pass Survival Witness** (`lean/SpectralPhaseObstruction/SpectralPhase.lean`, 30 theorems):
   - Parameterising rational phase rotations via the Pythagorean unit circle $(C, S, D) = (q^2 - p^2,\, 2pq,\, q^2 + p^2)$ with $C^2 + S^2 = D^2$ yields exact per-bin and isotropic radial power-spectrum invariance $|\hat{Y}_k|^2 = D^2|\hat{X}_k|^2$ (for uniform, heterogeneous per-bin, and $\theta = \pi$ inverted rotations), leaving every radial magnitude or power-spectrum filter blind to the perturbation.
   - Simultaneously, the exact chordal spatial divergence satisfies $\|\hat{Y}_k - D\hat{X}_k\|^2 = 2D(D - C)|\hat{X}_k|^2 = 4p^2 D|\hat{X}_k|^2 > 0$ for every $p \ne 0$, hitting exact orthogonality ($2|\hat{X}_k|^2$) at $p = q$ ($\theta = \pi/2$) and `200%` amplitude inversion ($4|\hat{X}_k|^2$) at $\theta = \pi$, with rational tangent-addition closure under composition.
   - An explicit strictly low-frequency quadrature strip (`LH = HL = HH = 0`) demonstrates that phase rotations—including `200%` inversion—preserve every DFT bin magnitude (proved in Lean over a 4-macro-column Gaussian-integer DFT and verified independently in Python and C11 across all 64 bins of the exact $8\times 8$ 2D DFT over $\mathbb{Z}[\sqrt{2}][i]$) while passing `100%` unchanged through $2\times 2$ box pooling (`0%` attenuation).

3. **Exact Lipschitz Control-Plane Perturbation Cap & Rank-1 Blowup Counterexample** (`lean/SpectralPhaseObstruction/LipschitzControl.lean`, 19 theorems):
   - Because spatial low-pass filtering cannot intercept in-band phase rotations, bounding representation drift requires a control-plane constraint on residual updates $h' = h + \gamma\,\mathrm{proj}_{\|u\|_2 \le R}(A h)$ with $\|A\|_{\mathrm{op}} \le \|A\|_F \le L$.
   - Using an arbitrary-dimension signed Cauchy–Schwarz inequality proved from scratch (`lean/SpectralPhaseObstruction/IntArith.lean`, 100 theorems), we prove exact single-step multiplicative non-explosion $\|h'\|_2 \le (1 + \gamma L)\|h\|_2$, additive radial-cap stability $\|h'\|_2 \le \|h\|_2 + \gamma R$, and the $T$-step geometric envelope $\|h_T\|_2 \le (1 + \gamma L)^T \|h_0\|_2$.
   - Removing the radial cap permits an explicit rank-1 counterexample whose output norm exceeds every target bound $M$, whereas restoring the radial cap collapses the entire unbounded family to the uniform constant $(1 + \gamma R)$.

## Structure

| Path | Role |
| --- | --- |
| `lean/SpectralPhaseObstruction/IntArith.lean` | Zero-axiom signed integer ring reflection engine, Lagrange identity, and arbitrary-dimension Cauchy–Schwarz (100 theorems). |
| `lean/SpectralPhaseObstruction/HaarBox2D.lean` | Exact 2D Haar Parseval, `boxProj4` annihilation, Nyquist cancellation, and OCR stroke recovery (48 theorems). |
| `lean/SpectralPhaseObstruction/SpectralPhase.lean` | Exact Pythagorean phase rotations, radial power invariance, chordal divergence, and low-pass survival witness (30 theorems). |
| `lean/SpectralPhaseObstruction/LipschitzControl.lean` | Frobenius operator bound, radial-cap projection, multi-step non-explosion, and rank-1 blowup counterexample (19 theorems). |
| `lean/VerifyAxioms.lean` | Exhaustive `#print axioms` check across all 197 public theorems (`[]` axioms). |
| `certificate.json` | Deterministic exact integer/rational witness bundle covering all four sections and Lean SHA-256 digests. |
| `verify.py` | Zero-float, zero-`assert` stdlib Python verifier (`int` / `fractions.Fraction`) with an embedded 91-mutant falsification suite (`--test`). |
| `verify.c` | Independent strict ISO C11 verifier (custom strict JSON parser, FIPS 180-4 SHA-256, portable 128-bit exact rational checks) and exact integer kernel benchmark (`--bench N`). |
| `check.sh` | Single-command verification driver (Python 3-mode `-I` parity, 91/91 mutants, C11 `-O3` + ASan/UBSan + tamper tests + benchmark, and cold `flock`-serialised Lean build + `leanchecker --fresh` + axiom audit). |

## Reproduction

Run the complete four-layer verification suite (leaving zero build artifacts in the working tree):

```bash
./spectral-phase-obstruction/check.sh
```

To run only the Python, mutation-kill, and ISO C11 checks on a host without Lean 4 installed:

```bash
./spectral-phase-obstruction/check.sh --skip-lean
```

Both `verify.py` and `verify.c` (under `-O3` and `-fsanitize=address,undefined`) emit the exact same verification summary line:

```text
VERIFIED schema=spectral-phase-obstruction-v1 prior_art=arXiv:2609.00788 lean_theorems=197 axioms=0 haar_patches=6 phase_witnesses=13 survival_witnesses=6 lipschitz_checks=9
```

## License

MIT — see [`LICENSE`](LICENSE).
