# Pullback Fisher geometry and activation steering

[Measured results](REPORT.md) · [Path records](results/paths.json) · [Steering records](results/steering.json) · [Prompts](prompts.py)

[Cloud paths, neutral steering and faulty probes](CLOUD.md) extends these experiments with C11 spectral interpolation, a directed gap penalty and rational and FP64 multiplicity-code decoders. The companion report includes the corruption sweep, live model measurements and reproduction commands.

We ask two questions. Can a path between two last-token residuals avoid a large change in the next-token distribution? Can a local intervention change a specified logit margin with less damage to other predictions? The measurements use the base [SmolLM2-135M checkpoint](https://huggingface.co/HuggingFaceTB/SmolLM2-135M/tree/93efa2f097d58c2a74874c7e644dbc9b0cee75a2) (Apache-2.0). The code here uses the repository MIT license. **WEIGHTS=0** in this repository.

## Findings

* Median absolute plane curvature was highest at block 14 (1.3141) and lowest at 26 (0.2341). Curvature changed sign across prompts at every depth. The largest mean loop defects were at blocks 2 and 6, where a few prompts had a large effect on the mean.
* Blocks 18, 22 and 29 passed the joint path criterion. At block 29 the paired length advantage over SLERP averaged only 0.10%. At blocks 2 and 6 the same syntax pair, “My friend can” and “My friend enjoys”, reversed the aggregate energy result under refinement despite improvements on the other 23 pairs. Both rows remain in the analysis.
* At a matched 0.5-logit gain, masked KL fell on 71 of 72 prompts against both baselines. Agreement and pronoun also improved mean neutral KL. Polarity raised it to 0.000667 from 0.000467 for SLERP. At equal norm the geodesic gained less margin than both baselines on agreement and polarity.
* The **single full-metric step** recovered 101.13%, 99.98% and 100.86% of the four-step masked KL saving. The diagonal and rank-one approximations never reached 95%. These results support a local metric correction at this budget. They provide little evidence for the extra integration steps. The largest full run used 831 MiB peak RSS.

## Reproduce

From the repository root, with Python 3.12, NumPy 2, SciPy and a C11 compiler, run the following offline. The sanitizer target uses Linux compiler flags.

```sh
make verify-fisher sanitize-fisher
OPENBLAS_NUM_THREADS=1 python3 -I -B fisher-geodesic/test_native.py --benchmark
```

The optional model run also needs the Hugging Face `tokenizers` library. The recorded run used NumPy 2.5.5, SciPy 1.18.1 and tokenizers 0.23.3. It runs on CPU with no framework device discovery. These commands download three pinned files into a new temporary directory, verify SHA-256 digests on load and write two reports outside the checkout. Run each panel separately to measure peak RSS.

```sh
set -eu
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=2
work=$(mktemp -d)
revision=93efa2f097d58c2a74874c7e644dbc9b0cee75a2
for file in config.json tokenizer.json model.safetensors; do
  curl -fsSL --retry 3 "https://huggingface.co/HuggingFaceTB/SmolLM2-135M/resolve/$revision/$file" -o "$work/$file"
done
for panel in paths steering; do
  python3 -I -B -W error fisher-geodesic/run.py "$work" "$panel" "$work/$panel.json"
done
rm -- "$work/model.safetensors" "$work/config.json" "$work/tokenizer.json"
printf 'Results saved in %s\n' "$work"
```

`python3 -I -B fisher-geodesic/report.py` renders the committed JSON as Markdown. Timing, RSS and floating-point roundoff depend on the host and BLAS. The offline tests recompute paired comparisons and budget errors from the saved rows and check report consistency. They also exercise the full measurement code on a deterministic three-block grouped-query decoder.

## Geometry

For a differentiable metric callback, [geometry.py](geometry.py) minimizes

\[
 E=\tfrac12\sum_i v_i^\top g(m_i)v_i,\qquad L=\sum_i\sqrt{v_i^\top g(m_i)v_i},
 \quad v_i=x_{i+1}-x_i,\quad m_i=(x_{i+1}+x_i)/2.
\]

The endpoint derivatives of one edge are $\pm g v + (v^\top\partial_j g\,v)_j/4$. Damped Newton uses a banded Hessian and an Armijo search. A second solver freezes the metric in the preconditioner and retains the full first variation. Its [C11 implementation](csrc/geodesic_relax.c) solves the fixed-endpoint system via successive edge momenta and small Cholesky factors. It also implements affine-logit Fisher relaxation and Schild's ladder. The ladder solves the diagonal midpoint and geodesic reflection stationarity equations independently. The shared library exists only during loading in a private temporary directory.

The sphere and upper half-plane checks start from straight coordinate segments. They integrate Levi-Civita transport by implicit midpoint and extrapolate both paths and transport at common nodes using 8, 16, 32, 64 and 128 edges. The accuracy below applies **after refinement**. The independent references use ambient great circles and solid angle, or orthogonal circles and signed angle deficit. The table shows maximum coordinate and absolute signed-angle errors with the C11 direction solver.

| Surface | Path | Loop angle error (rad) |
|---|---:|---:|
| Unit sphere | 1.16e-13 | 4.61e-13 |
| Upper half-plane | 4.69e-14 | 2.92e-14 |

An independent categorical covariance calculation on a nonlinear warp gives energies 0.235987 (geodesic), 0.243688 (line) and 0.289463 (spherical). Maximum absolute discrepancies from central differences were 1.56e-10 for the gradient and 3.20e-10 for the Christoffel symbols. [Native benchmark](results/native.json) throughput was 18,196 C11 versus 1,950 NumPy paths/s on a Core i9-11900H, including the ctypes call and excluding compilation. This measures six relaxation iterations with eight edges, four coordinates and 16 logits. Maximum path and ladder discrepancies were 1.39e-16 and 1.37e-14 respectively.

## What is measured on the Transformer

* **Intervention site.** The decoder expands one BF16 tensor at a time to float32. It uses tied embeddings, RMSNorm, rotary attention with nine query and three KV heads, and SwiGLU. Positions start at zero, without adding a BOS token. We patch the final token after a zero-based block, freeze earlier positions and recompute the patched token's own keys and values at every downstream block. Even the donor endpoint is evaluated with the source prefix. Block 29 includes only the final normalization and readout downstream.
* **Metric.** Let $h=h_0+\|h_0\|U x$ for orthonormal columns of $U$. The embedding $F(x)=(2\sqrt{p(h)},x)$ induces $g_{ij}=\operatorname{Cov}_p(\partial_i z,\partial_j z)+\delta_{ij}$. This fixes a ridge of one in relative coordinates, equivalent to $1/\|h_0\|^2$ per residual unit. The decoder propagates analytic first and mixed second directional derivatives through the suffix. Float64 reductions use all 49,152 logits. No dense residual Jacobian or full metric is formed.
* **Curvature.** The agreement and polarity training contrasts define an orthonormal plane at each source. With $B_{ij}$ the part of $F_{ij}$ orthogonal to the chart tangent, the Gauss equation gives $K=(\langle B_{11},B_{22}\rangle-\|B_{12}\|^2)/\det g$. We integrate the oriented orthonormal frame connection along a counterclockwise square of side 0.01 centered at the source, using Simpson quadrature and a second loop at half scale. The commutator defect is $2|\sin(\theta/2)|$ for a transported unit vector. Finite loops can average out sign changes. These are intrinsic curvatures of the chosen regularized slices. A small loop result cannot certify flatness in all 576 dimensions.
* **Paths.** The affine chart spans the source and donor, so both baselines belong to it. SLERP rotates the unit vectors and interpolates their radii linearly. The solver starts at the better eight-edge baseline and tries nine damped variational updates with per-pair backtracking. It keeps endpoints fixed. This finite budget gives approximate discrete geodesics with no global optimality claim. E16 splits each edge in half and multiplies the resulting energy by two to preserve time scaling. A reversal under refinement is evidence of quadrature sensitivity.
* **Barriers.** At each of seven interior times, the reference distribution is the linear mixture of the two endpoint distributions. JS and half the sum of both directed KLs compare the actual distribution with this mixture. Entropy spike is positive excess over linearly interpolated endpoint entropies. Excess NLL is the time-weighted loss on the two annotated next tokens minus their interpolated endpoint losses. All use natural logarithms. These proxies assess next-token behavior only.

## Steering controls

At block 26 the six directions come from the training mean difference, four principal components of centered training differences and the current residual, orthonormalized in that order. Each task uses a different training set. The three [held-out sets](holdout.py) probe number agreement, pronoun continuation and review polarity. The goal is to increase the target margin even when that conflicts with the natural continuation.

The original block 22 linear edit missed the 0.5-logit shift on five agreement examples. We used those three sets of 24 prompts for layer calibration and moved to block 26, where both baselines reached the target. The reported comparisons use 72 new prompts. The runner records failed calibration indices for each depth in `calibration_failures`. It rejects held-out runs with any absolute shift error at or above 0.0001 logits or relative displacement error at or above 1e-10.

* Linear adds the mean contrast. Spherical rotates toward that contrast at constant residual norm.
* Geodesic steering takes four local steps. At each point it recomputes $v$ proportional to $g^{-1}\nabla(z_{target}-z_{foil})$ and uses the second-order exponential approximation $x+t v-\tfrac12 t^2\Gamma(v,v)$. A directional second derivative supplies the connection contraction. Updating the objective direction makes this a controlled trajectory. It need not be one free geodesic.
* Shuffled cyclically permutes the rows and columns of the metric while keeping the objective gradient fixed. Gradient, diagonal, rank-one plus ridge, and one-step full-metric controls use straight rays from the original state. The latter controls isolate the benefit of access to the target and of repeated integration.
* The norm panel fixes the displacement at 5% of each initial residual norm. The shift panel calibrates each arm and prompt separately to a 0.5 logit margin gain, using a two-token readout for bisection and the full readout for verification. The sign of the linear and spherical steps follows the initial margin slope for this panel. Reversals appear in the report. Norm-matched edits use the original contrast orientation.
* Collateral KL is always from the original to the edited distribution, after separate normalization on the selected vocabulary. One support contains every token except target and foil. The other contains 20 held-out neutral next-token choices. This is a conditional comparison at the intervention position, without sampling a rollout. The efficiency statistic is the ratio of means.

### Record layout

`paths.json` lists rows in `PAIRS` order. Each `by_pair` row contains signed K, angle, half-scale angle and accepted updates, followed by energy, refined energy, length and peak JS for each of LERP, SLERP and geodesic in that order. `deviation` is the maximum distance from the corresponding LERP knot in relative coordinates. Each `steering.json` array `by_prompt` follows its task's held-out order and contains gain, masked KL, neutral KL and relative displacement. Records keep twelve significant digits. No activations, logits, token sequences or model parameters are needed for offline verification.
