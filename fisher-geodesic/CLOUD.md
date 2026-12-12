# Cloud paths, neutral steering and faulty probes

We ran the 30-block base [SmolLM2-135M](https://huggingface.co/HuggingFaceTB/SmolLM2-135M/tree/93efa2f097d58c2a74874c7e644dbc9b0cee75a2) on CPU using the [original protocol](README.md). The checkpoint, 24 endpoint pairs, 72 steering prompts, training contrasts and downstream suffix computations are unchanged. Each intervention replaces the last token after a zero-based block. We recomputed the Fisher and baseline arms alongside the new ones.

* **Steering passes on all three tasks.** At a 0.5 margin gain, the calibrated intervention lowered both KLs against linear, SLERP and Fisher. Polarity neutral KL fell from 0.000667 with Fisher to 0.000375.
* **Paths remain mixed.** Block 26 joined blocks 18, 22 and 29 in beating both baselines on energy, refined energy and all three prediction peaks.
* **Fault recovery depends on the error model.** At 25% injected spikes the packet fit reduced tangent and calibration errors by over 5,000× versus L2. Exact recovery passed throughout the unique radius. The wider proposed radius admits indistinguishable inputs.

## Cloud geometry

The finite SPD model uses the two-chain calculus from OpenAI's [Adelic comparison for tensors and Hodge filtrations, §2](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L2143-L2545) (`prop:cloud-lattice`, `lem:cloud-distance`, `lem:cloud-chains` and `thm:cloud-metric`). For Cholesky factors $L_A,L_C$, the heights $\xi$ are the logs of the singular values of $L_A^{-1}L_C$. Each height has mass $1/D$. Our distance uses the total squared height, so it is $\sqrt D$ times the law's RMS.

$$
F_{AC}(s)=D^{-1}\sum_j(\xi_j-s)_+,\quad
\Delta(C,A)=D F_{AC}(0),\quad
d(A,C)=\|\xi\|_2,\quad V(A)=\tfrac12\log\det A.
$$

If $U$ contains the left singular vectors, set $B=L_A U$. Lifting heights $h$ means forming $B\,\mathrm{diag}(\exp(2h))B^\top$. The segment uses $h=u\xi$. Join and meet use $\max(0,\xi)$ and $\min(0,\xi)$ in this pair's frame. These spectral envelopes implement the two-chain operations. Arbitrary SPD matrices in Loewner order do not form a lattice.

[NumPy](cloud_lattice.py) uses LAPACK SVD. The [C11 kernel](csrc/cloud_cat0.c) uses one-sided Jacobi rotations and supports dimensions 1–32. The [audit](results/cloud_kernel.json) uses 256 triples in each of five families in dimension six, at the midpoint and at a random fraction. It covers random covariances, anisotropic rescalings, independent rotations, commuting flags and rescaled flags. The largest condition number was $2.60\times10^{14}$.

The first two error columns show maximum positive violations of the squared CAT(0) inequality across 1,280 midpoints and across all 2,560 cases. The third covers the directed gap triangle. The next two show maximum absolute residuals for valuation and affine log-volume. The largest volume errors occurred on independently rotated matrices with condition number $10^6$. The two speed columns count independent geodesics per second on a Core i9-11900H, including the Python binding and excluding compilation. Rates are medians of five runs of five batches of 2,048.

| Kernel | Midpoint | All fractions | Directed triangle | Valuation | Affine volume | 2D/s | 6D/s |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| c11 | 2.13e-14 | 4.97e-14 | 0 | 3.46e-11 | 2.38e-11 | 3,798,596 | 269,106 |
| numpy | 4.26e-14 | 7.11e-14 | 0 | 2.04e-12 | 2.75e-11 | 567,940 | 116,514 |

## Activation paths

[The fitter](cloud_paths.py) works in the same relative source–donor plane as LERP and SLERP. For eight edges let $G_i$ be the full next-token Fisher plus the identity at edge midpoint $i$. Let $I_i$ be the SPD geodesic between endpoint metrics at the corresponding time. We minimize the regularized objective

$$
E(x)+\frac{1}{2\cdot8^2}\sum_{i=1}^8 d(G_i,I_i)^2 .
$$

We differentiate through $G_i$ via the suffix jets, initialize each arm at its better baseline and try nine damped updates with fixed endpoints. The ambient segment has constant speed and affine volume. A two-dimensional activation chart need not realize that segment. Its fitted paths have no CAT(0) guarantee, and the earlier curvature measurements concern a different, agreement–polarity slice.

E below is pure eight-edge Fisher energy. E16 splits each edge in two for an independent quadrature check. The three peaks use the seven interior knots and the same endpoint mixtures and labels as the [original panel](REPORT.md). Cloud MSE averages $d(G_i,I_i)^2$ and volume MAE averages $|V(G_i)-V(I_i)|$. Each row is the mean over 24 pairs. The [pair records](results/cloud_paths.json) use the seven numeric columns in table order.

| Block | Path | E | E16 | JS peak | Entropy spike | Excess NLL peak | Cloud MSE | Volume MAE |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | cloud | 0.076 | 0.13144 | 0.0090688 | 0.054539 | 0.14879 | 0.063076 | 0.050145 |
| 2 | geo | 0.075858 | 0.13166 | 0.0090624 | 0.054799 | 0.15207 | 0.066108 | 0.052205 |
| 2 | lerp | 0.11232 | 0.13935 | 0.0090678 | 0.050047 | 0.15746 | 0.063784 | 0.048953 |
| 2 | slerp | 0.16147 | 0.12665 | 0.0091816 | 0.03979 | 0.163 | 0.069233 | 0.046922 |
| 6 | cloud | 0.080592 | 0.12862 | 0.011116 | 0.053141 | 0.19423 | 0.057191 | 0.046518 |
| 6 | geo | 0.080396 | 0.12871 | 0.011165 | 0.053007 | 0.20731 | 0.062685 | 0.053655 |
| 6 | lerp | 0.094332 | 0.1234 | 0.0095342 | 0.061087 | 0.19268 | 0.070373 | 0.063812 |
| 6 | slerp | 0.13477 | 0.11506 | 0.0094309 | 0.047695 | 0.19844 | 0.07374 | 0.061502 |
| 10 | cloud | 0.1 | 0.11113 | 0.013011 | 0.081576 | 0.15218 | 0.083595 | 0.072173 |
| 10 | geo | 0.099694 | 0.11091 | 0.012937 | 0.082528 | 0.16921 | 0.091311 | 0.082867 |
| 10 | lerp | 0.11766 | 0.11977 | 0.01387 | 0.07836 | 0.19375 | 0.09226 | 0.089166 |
| 10 | slerp | 0.10767 | 0.11386 | 0.013732 | 0.078331 | 0.19422 | 0.089559 | 0.085527 |
| 14 | cloud | 0.10709 | 0.11233 | 0.012205 | 0.10361 | 0.16423 | 0.098901 | 0.092621 |
| 14 | geo | 0.10594 | 0.1135 | 0.011543 | 0.10449 | 0.15481 | 0.1168 | 0.10377 |
| 14 | lerp | 0.11718 | 0.12297 | 0.014358 | 0.10249 | 0.21406 | 0.083148 | 0.08374 |
| 14 | slerp | 0.11665 | 0.12005 | 0.014303 | 0.1007 | 0.22366 | 0.081317 | 0.080863 |
| 18 | cloud | 0.098424 | 0.09973 | 0.011052 | 0.10374 | 0.22015 | 0.088274 | 0.091412 |
| 18 | geo | 0.097535 | 0.10161 | 0.01041 | 0.10382 | 0.20845 | 0.10355 | 0.10308 |
| 18 | lerp | 0.11634 | 0.12064 | 0.013705 | 0.10569 | 0.29693 | 0.073277 | 0.078664 |
| 18 | slerp | 0.11546 | 0.11739 | 0.013624 | 0.10392 | 0.2967 | 0.070442 | 0.075533 |
| 22 | cloud | 0.094879 | 0.096904 | 0.009754 | 0.11973 | 0.29324 | 0.083017 | 0.10453 |
| 22 | geo | 0.093674 | 0.098137 | 0.0095777 | 0.12173 | 0.28812 | 0.094625 | 0.11459 |
| 22 | lerp | 0.11654 | 0.11665 | 0.013957 | 0.13051 | 0.38549 | 0.060486 | 0.087348 |
| 22 | slerp | 0.1154 | 0.11544 | 0.013825 | 0.12472 | 0.38471 | 0.05803 | 0.083951 |
| 26 | cloud | 0.1837 | 0.18704 | 0.021329 | 0.28268 | 0.49112 | 0.22112 | 0.22748 |
| 26 | geo | 0.18253 | 0.18661 | 0.020957 | 0.29819 | 0.48701 | 0.23889 | 0.24249 |
| 26 | lerp | 0.21503 | 0.21497 | 0.024688 | 0.31427 | 0.5577 | 0.18588 | 0.2069 |
| 26 | slerp | 0.21241 | 0.21222 | 0.02401 | 0.29814 | 0.54672 | 0.17937 | 0.19868 |
| 29 | cloud | 0.2293 | 0.22982 | 0.048589 | 0.33998 | 0.91005 | 0.077207 | 0.11474 |
| 29 | geo | 0.22894 | 0.22975 | 0.048569 | 0.34008 | 0.91036 | 0.087279 | 0.12525 |
| 29 | lerp | 0.2377 | 0.23746 | 0.049105 | 0.34436 | 0.92373 | 0.083927 | 0.12388 |
| 29 | slerp | 0.23745 | 0.23715 | 0.049189 | 0.34228 | 0.91728 | 0.078862 | 0.12338 |

**The cloud fit adds one joint win.** It beats LERP and SLERP on all five original measures at blocks 18, 22, 26 and 29. At block 26 the entropy spike falls from 0.29819 for Fisher to 0.28268, below SLERP's 0.29814, even though E16 rises slightly versus Fisher. Blocks 2 and 6 still trail the better baseline on E16 and entropy. Blocks 10 and 14 still trail on entropy. Compared with Fisher, the fit reduces cloud MSE and volume error at every depth, E16 at five depths and entropy spike at seven. Better alignment in cloud space does not reliably lower prediction barriers.

## Steering after block 26

The [steering solver](cloud_steering.py) targets a gain of 0.5 in the target-minus-foil logit margin. It uses the original six-coordinate chart and the conditional masked KL, excluding the two labels. On the 20 neutral continuations let $p$ be their initial conditional distribution and $\delta$ the change in logits centered under $p$. The neutral cloud has precision $\mathrm{diag}(p)$ on these centered displacements. Adjoining the displacement adds $\delta\delta^\top$ to the covariance. Whitening gives $u=\sqrt p\odot\delta$ and the rank-one identity

$$
\Delta(I+uu^\top,I)=\tfrac12\log(1+u^\top u).
$$

The solver minimizes masked KL plus $\mu\Delta$. It uses the exact objective gradient, the current task Fisher and the baseline-weighted neutral Jacobian covariance scaled by $\mu/(1+u^\top u)$, with unit damping. Each of five local quadratic steps linearizes the margin constraint and caps relative displacement per step at 0.05. Bisection along the resulting ray matches the gain. Full-readout errors at or above $10^{-4}$ reject the run. This is a local search without a global optimality guarantee.

**cloud** uses the weight in parentheses. On each task's 24 separate layer-calibration prompts we tried $\mu\in\{0.25,0.5,1,2,4\}$. For each KL we divided the mean by the smaller of the linear and SLERP means, then minimized the larger ratio across the two KLs. Ties favor smaller weights. **fixed** uses $\mu=2$ and appears separately when that differs from the selected weight. **masked** uses $\mu=0$. **geo** is the original four-step Fisher intervention. A joint win requires both mean KLs strictly below both linear and SLERP at matched gain. The [prompt records](results/cloud_steering.json) store gain, masked KL, neutral KL, relative norm and directed gap in holdout order.

| Task | Arm | Masked KL | Neutral KL | Gap | Relative norm | Max gain error | Joint |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| agreement | cloud (0.25) | 0.000819662 | 8.3629e-05 | 8.34173e-05 | 0.0101379 | 1.72e-05 | WIN |
| agreement | fixed | 0.00084784 | 5.00044e-05 | 4.99318e-05 | 0.011135 | 1.91e-05 | WIN |
| agreement | masked | 0.000817489 | 0.000104999 | 0.000104687 | 0.00987841 | 2.29e-05 | WIN |
| agreement | geo | 0.000833258 | 0.000132874 | 0.000132271 | 0.0088008 | 1.53e-05 | WIN |
| agreement | linear | 0.000868562 | 0.000160662 | 0.000159712 | 0.00827641 | 1.72e-05 | – |
| agreement | slerp | 0.000869464 | 0.000160965 | 0.000160015 | 0.00826965 | 1.53e-05 | – |
| pronoun | cloud (0.25) | 0.00144979 | 6.04979e-05 | 6.02326e-05 | 0.0173418 | 8.58e-06 | WIN |
| pronoun | fixed | 0.00146933 | 3.7507e-05 | 3.73937e-05 | 0.0171521 | 8.58e-06 | WIN |
| pronoun | masked | 0.00144836 | 7.26981e-05 | 7.23473e-05 | 0.0174679 | 7.63e-06 | WIN |
| pronoun | geo | 0.00149356 | 8.51111e-05 | 8.47457e-05 | 0.0165282 | 7.63e-06 | WIN |
| pronoun | linear | 0.00187853 | 0.000132891 | 0.000133839 | 0.0180563 | 9.54e-06 | – |
| pronoun | slerp | 0.00187636 | 0.000135317 | 0.0001363 | 0.0180443 | 1.43e-05 | – |
| polarity | cloud (1) | 0.00467908 | 0.000374844 | 0.000376528 | 0.0318764 | 1.34e-05 | WIN |
| polarity | fixed | 0.00478545 | 0.000300448 | 0.000301831 | 0.0317193 | 1.14e-05 | WIN |
| polarity | masked | 0.00456254 | 0.000740593 | 0.000742761 | 0.0328906 | 1.53e-05 | mixed |
| polarity | geo | 0.0047075 | 0.000666585 | 0.000668438 | 0.0290252 | 1.34e-05 | mixed |
| polarity | linear | 0.00564709 | 0.000467456 | 0.000470189 | 0.0269803 | 1.14e-05 | – |
| polarity | slerp | 0.00562115 | 0.000466502 | 0.000469146 | 0.026698 | 1.14e-05 | – |

**All three tasks pass with either the calibrated penalty or a fixed weight of two.** The calibrated polarity edit costs 16.8% less masked KL and 19.6% less neutral KL than SLERP. Versus Fisher, the reductions are 0.6% and 43.8%. Removing the penalty lowers polarity masked KL further, but pushes neutral KL to 0.000741. The neutral gain therefore comes with a measurable trade-off against the masked-only optimizer. The calibrated edit also uses a larger relative norm than Fisher on each task.

Neutral KL uses the same continuation support as the penalty. The prompts are held out, but the vocabulary is shared. At small displacements the gap and conditional neutral KL agree to second order. This experiment measures preservation on that support. It does not test unseen continuations or generated rollouts.

## Multiplicity-three packet recovery

OpenAI's [The abc conjecture, §“Packets of jets and robust decoding”](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L2312-L2625) uses common coefficient tests and packet functionals (`decoder:packets` and `decoder:robust`). We adapt the Kopparty–Saraf–Yekhanin multiplicity-code idea to a scalar probe curve. The tensor decoder in that section has different hypotheses.

At node $t_i$ the [decoder](ksy_packets.py) tests monomials against $y_i=(f,f',f''/2)$. For a polynomial of degree at most $k$ and up to $e$ bad nodes it solves the Hermite Welch–Berlekamp equations

$$
Q(t_i+h)\equiv E(t_i+h)(y_{i0}+y_{i1}h+y_{i2}h^2)\pmod{h^3}.
$$

The monic locator has degree $3e$ so it can vanish to order three on each bad packet. The numerator has degree at most $k+3e$. We divide and verify whole packets. The rational implementation uses exact fractions. FP64 uses a rescaled least-squares solve and refits the inliers. Outside the unique radius the exact routine searches the small grid for a singleton list and rejects ambiguity. The value-only Reed–Solomon (RS) control has the same extension. With five values it cannot determine even a clean degree-six polynomial.

**The adversarial gate fails at $r_4=\lfloor(3m-k-1)/4\rfloor$.** The guaranteed radius for arbitrary whole-packet faults is $r_6=\lfloor(3m-k-1)/6\rfloor$. For example, at nodes 0 through 4 the polynomials $1+t^4$ and $1+t^4+t^3$ share their full packet at zero. Take the first polynomial at nodes 1 and 2 and the second at nodes 3 and 4. Either source explains the received data with two faults. The decoder returns an ambiguity error.

[The sweep](results/packets.json) uses 16 seeded trials per cell, equispaced nodes on $[-1,1]$, signed coefficients of magnitude 1–9 divided by three and additive signed integer spikes of magnitude 10–99 on all three components of each chosen node. Each cell lists successful trials for **1, 2, 3, 4, 5** faulty nodes in order. Exact and RS require coefficient equality. FP64 requires maximum absolute coefficient error at most $10^{-7}$. A dash marks an unsupported FP Welch–Berlekamp radius. C11 minimizes trimmed packet residuals. L2 and Huber fit all Hermite rows. Splice is a separate attack with one trial per cell using packets from a competing polynomial with as many common triple roots as possible.

| m | k | r₆ | r₄ | Exact | FP WB | C11 | RS | L2 | Huber | Splice |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | 4 | 1 | 2 | 16 16 16 0 0 | 16 – – – – | 16 16 16 0 0 | 0 0 0 0 0 | 0 0 0 0 0 | 12 1 0 0 0 | 1 0 0 0 0 |
| 5 | 6 | 1 | 2 | 16 16 0 0 0 | 16 – – – – | 16 16 0 0 0 | 0 0 0 0 0 | 0 0 0 0 0 | 5 0 0 0 0 | 1 0 0 0 0 |
| 5 | 8 | 1 | 1 | 16 0 0 0 0 | 16 – – – – | 16 0 0 0 0 | 0 0 0 0 0 | 0 0 0 0 0 | 2 0 0 0 0 | 1 0 0 0 0 |
| 7 | 4 | 2 | 4 | 16 16 16 16 16 | 16 16 – – – | 16 16 16 16 16 | 16 0 0 0 0 | 0 0 0 0 0 | 14 7 1 0 0 | 1 1 0 0 0 |
| 7 | 6 | 2 | 3 | 16 16 16 16 0 | 16 16 – – – | 16 16 16 16 0 | 0 0 0 0 0 | 0 0 0 0 0 | 12 5 1 0 0 | 1 1 0 0 0 |
| 7 | 8 | 2 | 3 | 16 16 16 0 0 | 16 16 – – – | 16 16 16 0 0 | 0 0 0 0 0 | 0 0 0 0 0 | 12 0 0 0 0 | 1 1 0 0 0 |
| 9 | 4 | 3 | 5 | 16 16 16 16 16 | 16 16 16 – – | 16 16 16 16 16 | 16 16 15 0 0 | 0 0 0 0 0 | 14 13 5 0 0 | 1 1 1 0 0 |
| 9 | 6 | 3 | 5 | 16 16 16 16 16 | 16 16 16 – – | 16 16 16 16 16 | 16 0 0 0 0 | 0 0 0 0 0 | 14 5 4 0 0 | 1 1 1 0 0 |
| 9 | 8 | 3 | 4 | 16 16 16 16 16 | 16 16 16 – – | 16 16 16 16 16 | 0 0 0 0 0 | 0 0 0 0 0 | 11 3 0 0 0 | 1 1 1 0 0 |

Through $r_6$ the rational decoder, FP Welch–Berlekamp and C11 each recovered 288/288 spike trials. RS recovered 79, L2 zero and Huber 138. L2 already failed on all 144 single-fault trials. Through $r_4$ the rational and C11 fits recovered 464/464 spike trials, but the rational decoder recovered only 18/29 splices. All 11 ambiguous cases were outside $r_6$.

## Corrupted SmolLM2 evaluations

[Live probes](probes.py) hold the initial direction fixed before corruption. In chart coordinates $x(t)=0.2t\,\mathrm{unit}(G^{-1}\nabla m)$ for $t\in[-0.25,0.25]$, where $m$ is the target margin and $G$ is the regularized full Fisher. This spans ±5% of the initial residual norm. `Decoder.suffix` propagates `Jets(1, second=True)` along the ray. At randomly selected nodes we multiply the target logit and both derivatives by ten before taking the margin. This simulates faulty evaluations with a clean initial direction. It does not measure recovery from a persistent damaged head.

These nonlinear margins have approximation error even on clean data. **ksy** uses [C11 trimmed Hermite regression](csrc/ksy_packets.c) on degree-six polynomials. It knows how many packets to discard and searches for the best retained subset by incremental Givens QR. **l2** fits the same scaled packet rows without trimming. **fd** interpolates the central three values for odd grids and four for even grids. The first two fits rescale the parameter to $[-1,1]$, including derivative units. All methods see identical faults.

Each surrogate solves $\hat m(t)-\hat m(0)=0.5$ for its first nonnegative root in the window. Missing roots use the least absolute residual on the window. Clean replays score the result. Curve, value, slope, curvature, step and gain error are mean absolute errors over 72 prompts. Curve error uses 32 disjoint bin midpoints. Value and derivatives use the clean jet at zero. Step error uses the clean bisection root. Gain and both KLs use the edited model at the predicted step. The last column gives the fraction of missing roots. The [records](results/probes.json) give per-task and per-prompt results, seeds and fault indices.

| Faults | Fit | Curve | Value | Slope | Curvature | Step | Gain error | Gain | Masked KL | Neutral KL | No root |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0/8 | ksy | 9.7869e-05 | 2.9569e-05 | 0.0030802 | 0.0267 | 1.0564e-05 | 0.00011354 | 0.50007 | 0.0023421 | 0.00029057 | 0 |
| 0/8 | l2 | 9.7869e-05 | 2.9569e-05 | 0.0030802 | 0.0267 | 1.0564e-05 | 0.00011354 | 0.50007 | 0.0023421 | 0.00029057 | 0 |
| 0/8 | fd | 0.00352 | 0.00010365 | 0.00021748 | 0.18074 | 1.9106e-05 | 0.00016411 | 0.49993 | 0.0023415 | 0.00029051 | 0 |
| 2/10 | ksy | 0.00011352 | 9.0737e-05 | 0.0030607 | 0.02569 | 1.0544e-05 | 0.00011252 | 0.50007 | 0.0023422 | 0.00029058 | 0 |
| 2/10 | l2 | 32.147 | 32.18 | 35.099 | 169.34 | 0.07387 | 0.39517 | 0.10612 | 0.00013339 | 1.7306e-05 | 0.30556 |
| 2/10 | fd | 684.14 | 36.925 | 1269.7 | 14201 | 0.045753 | 0.27842 | 0.31648 | 0.0014816 | 0.00021723 | 0.013889 |
| 2/8 | ksy | 0.00012191 | 4.3958e-05 | 0.001877 | 0.026731 | 7.5114e-06 | 7.8321e-05 | 0.50004 | 0.0023421 | 0.00029057 | 0 |
| 2/8 | l2 | 40.052 | 40.517 | 39.768 | 221.28 | 0.078797 | 0.41797 | 0.082029 | 7.004e-05 | 7.2629e-06 | 0.41667 |
| 2/8 | fd | 379.89 | 51.267 | 1067.5 | 11245 | 0.062521 | 0.344 | 0.24811 | 0.00085669 | 0.00010839 | 0.055556 |
| 3/9 | ksy | 0.00022674 | 6.9753e-05 | 0.0016015 | 0.029821 | 6.0854e-06 | 6.0906e-05 | 0.50003 | 0.0023422 | 0.00029057 | 0 |
| 3/9 | l2 | 53.142 | 53.451 | 53.131 | 194.25 | 0.080156 | 0.42607 | 0.093276 | 0.00012562 | 1.3664e-05 | 0.40278 |
| 3/9 | fd | 366.75 | 62.361 | 562.82 | 38478 | 0.060326 | 0.33092 | 0.16941 | 0.00078256 | 9.2001e-05 | 0.30556 |

**The live 10× gate passes.** At 25% corruption, trimming reduced slope MAE from 39.768 to 0.001877 (21,188×), step MAE from 0.078797 to 0.00000751 (10,490×) and absolute gain error from 0.41797 to 0.0000783 (5,337×). The largest packet residuals identified the injected nodes on all 72 prompts at each nonzero fault rate. Gross spikes are easy to distinguish here. These ratios depend on the known fault count and this particular spike model. On clean probes the centered stencil had smaller slope error. Under corruption the lower KLs for L2 and finite differences accompany much smaller achieved gains, so they cannot establish a matched-gain advantage.

## Reproduce

Use the [pinned download and CPU environment](README.md#reproduce). Run the following from the repository root, with `work` pointing to the digest-checked checkpoint directory, before removing the three downloaded files. Only the last loop requires the checkpoint.

```sh
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=2
make verify-fisher sanitize-fisher
python3 -I -B fisher-geodesic/report_cloud.py
python3 -I -B fisher-geodesic/bench_cloud.py > "$work/cloud_kernel.json"
python3 -I -B fisher-geodesic/bench_packets.py "$work/packets.json"
for panel in cloud_paths cloud_steering probes; do
  python3 -I -B -W error fisher-geodesic/run_cloud.py "$work" "$panel" "$work/$panel.json"
done
```

Linux peak RSS was 767.27 MiB for paths, 820.16 MiB for steering and 763.63 MiB for probes. No checkpoints or activation arrays are included.
