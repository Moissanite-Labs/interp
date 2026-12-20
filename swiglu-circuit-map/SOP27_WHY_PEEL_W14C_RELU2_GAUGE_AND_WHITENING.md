# W14-C · Which symmetries survive rounding?

[Probe](scripts/probe_w14c_relu2_gauge_and_whitening.py) · [Machine results](w14c_results.json) · [R4 receipt](RECEIPT_W14C.md) · [W14-A](SOP27_WHY_PEEL_W14A_UNEMBED_SCALPEL_AND_Q_INVERSION.md) · [W13-B](REPORT_W13B_MODDED_NANOGPT_AND_SPEEDRUN.md) · [W13-D](REPORT_W13D_PRIME_INTELLECT_SPEEDRUN.md)

**Shared scales create the opportunity.** On the Zipf ReLU² block, cubic balancing cut group-16 relative squared error from 0.452 to 0.0198. It improved only two of nine real ReLU² slices under that quantizer. With independent up-row and down-column scales the entire rounded function is invariant. Selecting a weight gauge on addition helped tensor rounding on seven of nine ReLU² subtraction panels and all nine SwiGLU panels.

**Sign and feedback answer different questions.** Every active ReLU² coefficient is positive. A falling positive coefficient can still oppose an attention update. At Q20 the value term on the seven corrected prompts was −1.426 and the gate offset +0.678. A route-index check uncovered an error in the saved W14-A focus trace.

**A flat spectrum gives no rotation certificate.** On 63 matrices the median Hadamard/row error ratio moved from 0.848 to 0.965 after polar projection. Individual polar ratios spanned 0.642–1.365. Group-16 won on all 63 polar slices. The median cost of replacing the matrix by its matched polar factor was itself 0.421 of native output energy.

## T1 · Scope, provenance and controls

The guarded probe checks the W14-A source and result hashes, runs its pinned decoder chain and verifies all model, config, tokenizer and tokenizer-config digests. B and I are Qwen2.5 1.5B base and instruct, Q is 0.5B base. CPU FP32 runs the native decoder and interventions. FP64 evaluates the small operators, SVDs, inner products, reductions and KL, with exact rational controls. All 213 native next-token argmaxes match the earlier digit panel. No sampling, training or network access.

- The 71 prompts are the W14-A digit arithmetic panel with trailing space. Each prefix contributes once per prompt even when the decoder shares its computation. ADD has 36 rows. The 32 disjoint SUB rows exclude 4−2, 6−3 and 8−4. All 71 enter the descriptive totals. ADD alone fits the Schur rounding metric, covariance-aware map and held-out gauge selection.
- **E1** uses the leading 128 rows and columns of up, gate and down at layers 0, 12, 23 and the first 128 coordinates of the real post-attention normalized MLP input at the answer boundary. It recomputes both nonlinearities on the same restricted block. Gate weights stay fixed. The counterfactual has no training. Synthetic blocks share Gaussian inputs and underlying matrices, with independently shuffled rank⁻⁰·⁸⁵ up rows and down columns. Each matrix has Frobenius norm √128 in both the Zipf and polar arms. Seed 2101403. Synthetic calibration/test split 64/64.
- **E2** uses every feedforward neuron and every residual coordinate at layers 0, 11, 20, 23. It records both the answer boundary and positions 0–3. Input projections use the normalized MLP input. The attention difference experiment separately uses the actual residual update.
- **E3** uses the leading 128 × 128 of seven projections at layers 0, 11, 23. Each covariance uses its own native projection input at the answer boundary, including the mixed attention values for o and full native gated activations for down. Bias stays fixed. Relative errors normalize by the energy of the bias-free slice. KL edits just that slice in the full network at every position and propagates through the live suffix.
- These contiguous slices make exact decompositions fast. They do not sample all heads or neurons uniformly. Layer 23 is Q's last layer and an interior layer of B/I. We define the tested Cathedral endpoints as **0 and 23** across models and mark the synthetic block protected. This is an experimental precision schedule.

### Quantizer definitions

RTN uses a symmetric peak divided by 7 at four bits or 15 at five, nearest integer with ties to even, zero for an all-zero group. Row shares one step per matrix output. Channel pairs an up row with a separately scaled down **column**. Group-16 uses contiguous input groups in each row of both matrices. Had applies one seeded signed Walsh–Hadamard matrix on the right, rounds by row and rotates back. ActRow quantizes post-activation coefficients by token and ActChannel by feature across tokens, both with clean weights.

Cat5 is the [W7-B endpoint rule](scripts/probe_w7b_swiglu_and_muon_peel.py) with row RTN. Dyadic4 and dyadicCat5 implement a compact [dyadic Schur](bench_t4_siliglimmer_dyadic_pcwsc.py) control, respectively all four bits and the tested endpoint rule. Fold each input column by the power of two just below or equal to the square root of its activation-peak/weight-peak ratio, dividing the corresponding activation by the same factor. Use a tiny floor for empty channels. In folded coordinates take the second moment H plus 0.15 times its mean diagonal on the diagonal. Round block B of 16 columns, then update the unrounded suffix S by

$$W_S \leftarrow W_S+(W_B-Q_B)H_{BS}H_{SS}^{-1}.$$

This solves the conditional quadratic minimum for a continuous suffix. The code solves the linear system and unfolds after rounding. It uses no production scale refit, packed kernel or metadata budget. Grouping costs scales and endpoint precision costs extra bits. Schur errors are coupled, so only realized errors and their actual linear terms are reported there.

## T2 · E1, the exact orbit and the output metric

Write $U=W_{\rm up}$, $D=W_{\rm down}$, $z=Ux$, $b=\phi(z)$, $y=Db$. For degree $k=1$, $\phi_j(t)=s_jt$ with fixed $s=\mathrm{SiLU}(W_{\rm gate}x)$. For $k=2$, $\phi_j(t)=t_+^2$. Positive diagonal $C$ gives $\phi(Cz)=C^kb$, hence $(CU,DC^{-k})$ preserves y. With actual quantizer residuals on those two matrices define

$$E=C^{-1}\Delta U,\quad F=\Delta D\,C^k,\quad t=Ex,\quad J=\operatorname{diag}(\phi'_j(z_j)),\quad r=\phi(z+t)-b-Jt.$$

The exact perturbation and its first-order part are

$$L=DJt+Fb,\qquad \Delta y=L+Dr+F(Jt+r).$$

Here $r=0$ in SwiGLU. For ReLU² use $r_j=(z_j+t_j)_+^2-(z_j)_+^2-2(z_j)_+t_j$ even when the quantizer crosses zero. The derivative exists at zero. The residual is bounded by $t_j^2$ by Lipschitz continuity of the derivative. The JSON records crossings, linear energy, finite energy and remainder energy separately. Energies need not add because the vectors interact.

**Rational witness.** With scalar preactivation 3/5, down −4/7, scale 7/3 and fixed linear gate −2/3, the two clean outputs are 8/35 and −36/175. Enumerating both signs of each unit-step error and dividing the linear second moment by 12 gives 32/180075 and 108/300125 for the uniform model. All four finite residuals per operator close exactly. Maximum FP64 squared relative closure error across synthetic and real trials was $1.20\times10^{-26}$ or less. The clean orbit drift was below $1.12\times10^{-30}$ in the same units.

### Static balance and the functional optimum

Let $u_j=\|U_{j:}\|_\infty$, $d_j=\|D_{:j}\|_\infty$, both positive. Differentiating $u_j^2 c_j^2+d_j^2 c_j^{-2k}$ gives the unique minimum

$$c_j^{2k+2}=k d_j^2/u_j^2,\qquad c_j=(\sqrt{k}\,d_j/u_j)^{1/(k+1)}.$$

Half is the SwiGLU minimum. Cubic includes the factor $2^{1/6}$ for ReLU². A dead weight pair needs separate handling if one norm vanishes.

For independent centered uniform errors of full widths $\delta^u_{ji},\delta^d_{oj}$ in scaled coordinates, conditional on the steps and input, cross terms have zero expectation. Averaging over input rows gives

$$A_{ji}=\|D_{:j}\|_2^2\,\mathbb E_x[\phi'_j(z_j)^2 x_i^2],\qquad B_j=\mathbb E_x[b_j^2],$$
$$\mathbb E\|L\|^2=\tfrac1{12}\sum_{ji}A_{ji}(\delta^u_{ji}/c_j)^2+\tfrac1{12}\sum_{oj}B_j(\delta^d_{oj}c_j^k)^2.$$

This is the exact output Jacobian quadratic under the noise model. The squared-error Hessian at zero residual is twice the Jacobian Gram. For arbitrary correlated errors the full quadratic, including cross terms, applies. Deterministic rounding does not obey the independent-noise premise. The probe reports energies divided by $\mathbb E\|y\|^2$ and saves that denominator.

**Channel cancellation is exact at finite step.** The widths scale as $c_j u_j/q$ and $c_j^{-k}d_j/q$. Both powers cancel. In fact $Q(\alpha w)=\alpha Q(w)$ for a positive homogeneous scale and consistent ties. The implementation factors these scales before rounding and independently checks direct dyadic commutation. Down-row RTN breaks that argument because its peak spans channels. With activation-only noise replace the quadratic by $\sum_j\|D_{:j}\|^2\mathbb E[(\delta^a_j/c_j^k)^2]/12$. A token-wide step couples channels, a per-feature step cancels. Mixed channel groups, rotations and scale-dependent Schur compensation must each be analyzed in their actual coordinates.

**Exact tensor optimum.** With the same bit depth on both tensors fix $\max_j u_jc_j=1$ by common rescaling. Put $T=\max_j d_j/c_j^k$, $A_j=\sum_i A_{ji}$, and let m be the output dimension. Up to a common factor the objective is $\sum_j A_j/c_j^2+m B_j T^2 c_j^{2k}$. Feasibility requires $T\ge T_0=\max_j d_j u_j^k$. Reducing T to $T_0$ and raising each c to at least $(d_j/T_0)^{1/k}$ never increases either term. The channel attaining $T_0$ pins both maxima. Thus

$$c_j=\operatorname{clip}\left[(A_j/(k m B_j T_0^2))^{1/(2k+2)},\ (d_j/T_0)^{1/k},\ 1/u_j\right].$$

When both coefficients vanish any feasible value works. **Opt** is this continuous optimum using the descriptive panel. **Best** is the exact minimum of realized MSE over the seven tested vectors for each quantizer and cell. The discontinuous global RTN optimum over all positive vectors remains open.

## T3 · E1, measured output error

All entries through Best are medians of nine relative squared errors, one per model × layer. Dyad rounds the appropriate static scale to the nearest power of two. Down equalizes down-column peaks with $c_j=d_j^{1/k}$. Act equalizes live feature peaks using $c_j=\max_x|b_j|^{-1/k}$ on the full panel, leaving dead features alone. Both Opt and Act use evaluation activations. For a separate transfer test, minimize realized ADD error over Base, Half, Cubic, Dyad and Down, keeping the first tie. SUB/base is the median paired held-out ratio of that selection to Base. Wins counts strict improvements beyond relative $10^{-10}$. ActChannel is a descriptive panel-calibrated invariant control.

### SwiGLU


| Mode | Base | Half | Cubic | Opt | Dyad | Down | Act | Best | SUB/base | Wins |
|---|---|---|---|---|---|---|---|---|---|---|
| channel | 0.03136 | 0.03136 | 0.03136 | 0.03136 | 0.03136 | 0.03136 | 0.03136 | 0.03136 | 1 | 0 |
| row | 0.02977 | 0.03166 | 0.0328 | 0.02896 | 0.03035 | 0.02909 | 0.0501 | 0.02717 | 0.9747 | 6 |
| tensor | 0.09119 | 0.06962 | 0.06812 | 0.05372 | 0.08981 | 0.08963 | 1 | 0.05233 | 0.6703 | 9 |
| group16 | 0.01326 | 0.01485 | 0.0159 | 0.01239 | 0.01326 | 0.01598 | 0.01884 | 0.01239 | 1 | 2 |
| had | 0.02482 | 0.02404 | 0.02798 | 0.02263 | 0.02482 | 0.02711 | 0.02174 | 0.02103 | 1 | 4 |
| cat5 | 0.006093 | 0.005701 | 0.0069 | 0.005663 | 0.006093 | 0.006301 | 0.0145 | 0.005303 | 0.8968 | 6 |
| dyadic4 | 0.003703 | 0.003842 | 0.004059 | 0.003952 | 0.003703 | 0.003885 | 0.004404 | 0.003395 | 0.9281 | 6 |
| dyadicCat5 | 0.001651 | 0.001214 | 0.001225 | 0.001042 | 0.001746 | 0.0009235 | 0.001086 | 0.0008938 | 0.8612 | 7 |
| actRow | 0.02952 | 0.03186 | 0.02922 | 0.02104 | 0.02952 | 0.03971 | 0.005319 | 0.005319 | 1 | 3 |
| actChannel | 0.005485 | 0.005485 | 0.005485 | 0.005485 | 0.005485 | 0.005485 | 0.005485 | 0.005485 | 1 | 0 |

### ReLU²


| Mode | Base | Half | Cubic | Opt | Dyad | Down | Act | Best | SUB/base | Wins |
|---|---|---|---|---|---|---|---|---|---|---|
| channel | 0.03142 | 0.03142 | 0.03142 | 0.03142 | 0.03142 | 0.03142 | 0.03142 | 0.03142 | 1 | 0 |
| row | 0.03537 | 0.03772 | 0.03269 | 0.02912 | 0.03537 | 0.03087 | 0.5493 | 0.02912 | 0.9341 | 6 |
| tensor | 0.09807 | 0.07619 | 0.08526 | 0.09346 | 0.09807 | 0.06649 | 1 | 0.06649 | 0.704 | 7 |
| group16 | 0.01534 | 0.0181 | 0.0171 | 0.0169 | 0.01538 | 0.01547 | 0.2925 | 0.01339 | 1 | 4 |
| had | 0.03286 | 0.03547 | 0.03051 | 0.03063 | 0.03286 | 0.03545 | 0.9437 | 0.02648 | 1 | 2 |
| cat5 | 0.008871 | 0.009326 | 0.008334 | 0.0093 | 0.008871 | 0.008651 | 0.3603 | 0.007442 | 0.9141 | 6 |
| dyadic4 | 0.003406 | 0.002678 | 0.003064 | 0.004497 | 0.003414 | 0.003597 | 0.00531 | 0.002648 | 0.8688 | 5 |
| dyadicCat5 | 0.001683 | 0.001857 | 0.001784 | 0.001948 | 0.001683 | 0.001692 | 0.002223 | 0.001683 | 0.93 | 5 |
| actRow | 0.03494 | 0.03505 | 0.03404 | 0.0137 | 0.03494 | 0.0337 | 0.00417 | 0.00417 | 1 | 4 |
| actChannel | 0.004423 | 0.004423 | 0.004423 | 0.004423 | 0.004423 | 0.004423 | 0.004423 | 0.004423 | 1 | 0 |

On real ReLU² blocks Cubic improved row rounding in 7/9 cells and group-16 in 2/9. On SwiGLU, Half improved row rounding in 1/9. Shared scales permit gains and losses. ADD selection with dyadicCat5 transferred to 7/9 SwiGLU and 5/9 ReLU² cells. The median selected group-16 ratio was one for both. Equalizing activations helped ActRow in 9/9 for each operator, while the median tensor weight error reached 1 under that same gauge.

### Independent noise versus actual rounding

Ch, T and G denote channel, tensor and group-16. N is the uniform prediction, L the realized first-order energy, F the actual finite error. Medians are taken separately. SwiGLU comes first.


| Scale | Ch-N | Ch-L | Ch-F | T-N | T-L | T-F | G-N | G-L | G-F |
|---|---|---|---|---|---|---|---|---|---|
| base | 0.0293 | 0.03196 | 0.03136 | 0.07845 | 0.08753 | 0.09119 | 0.01502 | 0.01332 | 0.01326 |
| half | 0.0293 | 0.03196 | 0.03136 | 0.06379 | 0.07199 | 0.06962 | 0.01532 | 0.01468 | 0.01485 |
| cubic | 0.0293 | 0.03196 | 0.03136 | 0.06328 | 0.06837 | 0.06812 | 0.01521 | 0.01613 | 0.0159 |
| optimal | 0.0293 | 0.03196 | 0.03136 | 0.05333 | 0.05331 | 0.05372 | 0.01402 | 0.01253 | 0.01239 |
| down | 0.0293 | 0.03196 | 0.03136 | 0.1007 | 0.08817 | 0.08963 | 0.0162 | 0.016 | 0.01598 |

ReLU² follows. Tensor Opt beats Half on expected noise (0.0683 vs 0.0820) but loses on finite RTN (0.0935 vs 0.0762). Even the realized linear ordering reverses. This isolates a failure of the noise model before nonlinear remainder effects.


| Scale | Ch-N | Ch-L | Ch-F | T-N | T-L | T-F | G-N | G-L | G-F |
|---|---|---|---|---|---|---|---|---|---|
| base | 0.03814 | 0.03171 | 0.03142 | 0.08383 | 0.08977 | 0.09807 | 0.01964 | 0.01575 | 0.01534 |
| half | 0.03814 | 0.03171 | 0.03142 | 0.08203 | 0.07236 | 0.07619 | 0.02075 | 0.01728 | 0.0181 |
| cubic | 0.03814 | 0.03171 | 0.03142 | 0.07114 | 0.08178 | 0.08526 | 0.01989 | 0.0168 | 0.0171 |
| optimal | 0.03814 | 0.03171 | 0.03142 | 0.06832 | 0.08317 | 0.09346 | 0.01797 | 0.01669 | 0.0169 |
| down | 0.03814 | 0.03171 | 0.03142 | 0.07775 | 0.06557 | 0.06649 | 0.02052 | 0.0153 | 0.01547 |

### Synthetic controls

Same error units, one draw each. C5 is protected row RTN, DC5 protected dyadic Schur, Act token-wide activation RTN. The Zipf block strongly favors the appropriate static exponent over the other for tensor rounding in both operators. The matched polar control largely removes that gap. The independent-channel column remains fixed throughout.


| Family | Op | Gauge | Ch | Tensor | Row | Had | G16 | C5 | DC5 | Act |
|---|---|---|---|---|---|---|---|---|---|---|
| polar | sq | base | 0.03147 | 0.06198 | 0.03123 | 0.03266 | 0.01724 | 0.007009 | 0.004248 | 0.02208 |
| polar | sq | half | 0.03147 | 0.05814 | 0.03454 | 0.03424 | 0.01847 | 0.007397 | 0.004537 | 0.0249 |
| polar | sq | cubic | 0.03147 | 0.04798 | 0.03205 | 0.03216 | 0.01796 | 0.006952 | 0.003999 | 0.02324 |
| polar | sq | optimal | 0.03147 | 0.04745 | 0.03103 | 0.03206 | 0.01695 | 0.006974 | 0.005367 | 0.02019 |
| polar | swi | base | 0.02722 | 0.0525 | 0.02724 | 0.02745 | 0.01453 | 0.006016 | 0.004058 | 0.04048 |
| polar | swi | half | 0.02722 | 0.0435 | 0.02714 | 0.02822 | 0.01468 | 0.005864 | 0.004243 | 0.04216 |
| polar | swi | cubic | 0.02722 | 0.04247 | 0.02676 | 0.0277 | 0.01447 | 0.005856 | 0.004623 | 0.04128 |
| polar | swi | optimal | 0.02722 | 0.04222 | 0.02712 | 0.02769 | 0.01437 | 0.005872 | 0.004465 | 0.03781 |
| zipf | sq | base | 0.046 | 1.006 | 0.7981 | 0.3392 | 0.4517 | 0.454 | 0.003307 | 0.01568 |
| zipf | sq | half | 0.046 | 0.1305 | 0.04018 | 0.02317 | 0.02097 | 0.009383 | 0.0046 | 0.005339 |
| zipf | sq | cubic | 0.046 | 0.06892 | 0.03137 | 0.02278 | 0.0198 | 0.00708 | 0.002934 | 0.003148 |
| zipf | sq | optimal | 0.046 | 0.06908 | 0.03106 | 0.0228 | 0.01978 | 0.00697 | 0.004343 | 0.002936 |
| zipf | swi | base | 0.03264 | 0.9268 | 0.2518 | 0.08213 | 0.08493 | 0.1212 | 0.00489 | 0.2252 |
| zipf | swi | half | 0.03264 | 0.0866 | 0.0296 | 0.01714 | 0.01017 | 0.006056 | 0.002711 | 0.01622 |
| zipf | swi | cubic | 0.03264 | 0.2641 | 0.04829 | 0.0187 | 0.01466 | 0.009924 | 0.002408 | 0.02817 |
| zipf | swi | optimal | 0.03264 | 0.08723 | 0.02963 | 0.01703 | 0.01014 | 0.006259 | 0.003122 | 0.01571 |

## T2–T3 · E2, coefficient signs versus changes in coefficients

For each token let $p_j=D_{:j}^{\top}x$, $c_j=D_{:j}b_j$. The signed projection is $s_j=p_j b_j$. Define

$$R=\frac{\sum_x\|\sum_j c_j\|^2}{\sum_{x,j}\|c_j\|^2}=1+\frac{2\sum_x\sum_{i<j}c_i^\top c_j}{\sum_{x,j}\|c_j\|^2}.$$

Below one means net destructive pair interactions. This differs from being opposed to x. The JSON also stores the mean of per-token ratios, signed counts or fractions and magnitude sums. Readout results below give R, percentages of all sites with positive or negative projection, and percentages of tokens with negative total projection (Net−). Remaining sites are zero. The last three percentages are negative SwiGLU gates, values and products. V is also the square block's preactivation.


| Cell | Swi-R | Sq-R | Swi+ | Swi− | SwiNet− | Sq+ | Sq− | SqNet− | Gate− | V− | Product− |
|---|---|---|---|---|---|---|---|---|---|---|---|
| B0 | 1.288 | 1.062 | 46.9 | 53.1 | 0.0 | 27.7 | 22.4 | 0.0 | 77.4 | 49.9 | 49.8 |
| B11 | 1.368 | 1.404 | 43.0 | 57.0 | 100.0 | 30.3 | 20.1 | 0.0 | 80.8 | 49.6 | 50.4 |
| B20 | 1.237 | 1.083 | 45.8 | 54.2 | 100.0 | 26.5 | 23.5 | 0.0 | 72.9 | 50.1 | 49.8 |
| B23 | 1.027 | 1.071 | 49.0 | 51.0 | 60.6 | 25.0 | 24.8 | 100.0 | 79.8 | 50.2 | 49.6 |
| I0 | 1.281 | 1.065 | 46.7 | 53.3 | 0.0 | 28.0 | 22.2 | 0.0 | 77.8 | 49.8 | 49.9 |
| I11 | 1.457 | 1.355 | 43.3 | 56.7 | 100.0 | 30.3 | 20.2 | 0.0 | 79.8 | 49.5 | 50.3 |
| I20 | 1.237 | 1.087 | 45.7 | 54.3 | 98.6 | 26.4 | 23.5 | 0.0 | 72.8 | 50.1 | 49.8 |
| I23 | 1.001 | 1.066 | 48.9 | 51.1 | 63.4 | 25.0 | 24.8 | 98.6 | 79.1 | 50.2 | 49.7 |
| Q0 | 2.338 | 0.9069 | 50.3 | 49.7 | 0.0 | 25.0 | 25.4 | 0.0 | 71.6 | 49.6 | 51.6 |
| Q11 | 1.123 | 1.173 | 45.7 | 54.3 | 100.0 | 26.5 | 23.6 | 0.0 | 75.8 | 49.9 | 50.1 |
| Q20 | 1.176 | 1.147 | 50.1 | 49.9 | 15.5 | 24.8 | 25.6 | 94.4 | 77.5 | 49.6 | 50.1 |
| Q23 | 1.46 | 0.9664 | 49.9 | 50.1 | 100.0 | 24.9 | 25.5 | 0.0 | 87.7 | 49.6 | 50.1 |

**Cone theorem.** $b_j=(z_j)_+^2\ge0$ and $\partial b/\partial z=2\operatorname{diag}(z_+)\succeq0$ everywhere, including zero. This is the closed orthant, with many exact zeros. $s_j<0$ iff $z_j>0$ and $p_j<0$. The probe checks that equivalence site by site. Negative scalar coefficients and negative ReLU² gate derivatives are both impossible. The full Jacobian $D\,2\operatorname{diag}(z_+)U$ need not be symmetric or PSD. Even in one dimension $U=1,D=-1,x=1$ gives derivative −2. Static weight vectors define the cone, while x selects active rays and their projections.

**SwiGLU sign accounting.** Split the negative mass $\sum(-s_j)_+$ by the signs of gate then value. For ++ and −−, opposition requires $p_j<0$ (Cone). For +− and −+, opposition requires $p_j>0$. Flipping a negative value to its magnitude at fixed gate reverses the local sign whenever the contribution is nonzero. V− includes both +− and −−, so V− and Cone overlap. The four cells form the disjoint accounting. A split of all opposition into only negative value and static cone would miss gate-only flips and double-count double negatives.

Across the four layers, pooling actual negative mass at readout, V− accounts for **52.24%, 52.53%, 53.06%** in B, I, Q. Cone contributes **48.05%, 47.85%, 45.93%**. On the four prefix positions the respective V− shares are 50.09%, 50.22%, 52.49% and Cone shares 49.55%, 49.41%, 47.19%. This sign convention depends on the stored value/down orientations. Jointly negating one SwiGLU value row and down column preserves the function and can change this accounting.

### Finite opposition and the Q bridge

For the residual before attention r and attention update a, let $(s_0,v_0)$ and $(s_1,v_1)$ be SiLU gates and values after the MLP's normalization at r and r+a. The W14-A coefficient is

$$g=\frac{a^\top D}{\|a\|^2}\left[\frac{s_1+s_0}{2}\odot(v_1-v_0)+\frac{v_1+v_0}{2}\odot(s_1-s_0)\right],\quad q=\min(g,0)a.$$

The two terms are the exact order-averaged value and gate differences. For the square block the finite coefficient difference can be negative even with both coefficients positive. For example $U=D=1$, moving from 2 to 1 changes the coefficient by −3. To get negative feedback against a positive update take $U=-1,D=1,r=-2,a=1$. The same drop now has negative projection onto a. PSD of the internal diagonal forbids neither effect.

The first six numeric columns are readout negative-mass percentages. The remainder uses 284 prefix observations per layer. Hits counts negative SwiGLU gains, Gain and Value sum g and its value component on those hits. SqFall measures the percentage of negative projected square-difference mass coming from decreasing coefficients over all prefix sites.


| Cell | ++ | +− | −+ | −− | V− | Cone | Hits | Gain | Value | SqFall |
|---|---|---|---|---|---|---|---|---|---|---|
| B0 | 6.7 | 7.5 | 43.2 | 42.6 | 50.1 | 49.3 | 73 | -11.03 | -1.688 | 70.4 |
| B11 | 6.7 | 7.6 | 43.0 | 42.6 | 50.3 | 49.4 | 284 | -165.9 | -121.5 | 30.0 |
| B20 | 19.7 | 23.3 | 28.8 | 28.1 | 51.4 | 47.9 | 213 | -90.68 | -90.44 | 29.9 |
| B23 | 22.7 | 28.8 | 23.6 | 24.8 | 53.6 | 47.5 | 284 | -39.4 | -33.83 | 36.6 |
| I0 | 6.5 | 7.6 | 43.1 | 42.9 | 50.4 | 49.3 | 73 | -11.97 | -2.13 | 70.9 |
| I11 | 7.0 | 7.7 | 42.6 | 42.7 | 50.4 | 49.7 | 284 | -166 | -122.1 | 29.7 |
| I20 | 19.7 | 22.9 | 29.1 | 28.2 | 51.1 | 48.0 | 213 | -95.08 | -94.35 | 29.9 |
| I23 | 22.8 | 29.9 | 23.1 | 24.3 | 54.2 | 47.0 | 284 | -39.72 | -34.07 | 36.9 |
| Q0 | 20.9 | 14.6 | 31.7 | 32.8 | 47.4 | 53.7 | 108 | -75.21 | 13.91 | 70.2 |
| Q11 | 10.9 | 14.2 | 38.6 | 36.3 | 50.5 | 47.2 | 284 | -186.4 | -152.2 | 30.1 |
| Q20 | 24.9 | 23.6 | 26.1 | 25.4 | 49.0 | 50.3 | 211 | -7.122 | -13.46 | 33.8 |
| Q23 | 31.2 | 42.7 | 13.6 | 12.6 | 55.2 | 43.8 | 150 | -126.4 | -136.2 | 82.7 |

**Trace correction.** The [W14-A source](scripts/probe_w14a_unembed_scalpel_and_q_inversion.py) saves focus coefficients from `path[FOCUS,:4]`. Those indices address trie nodes. The actual prompts require `path[end[FOCUS],:4]`. The two routes differ at 27/28 positions. Replaying the former reproduced the stored gain, gate and value traces within $1.72\times10^{-6}$ maximum absolute difference. Both routes and discrepancies are retained. The earlier answer-level comparison uses prompt-indexed output rows separately. This audit does not rerun all-layer deletion or attribute the seven corrections to one layer.

| Correct Q focus | Hits / 28 | Gain | Value | Gate | Square hits / 28 |
|---|---|---|---|---|---|
| 0 | 11 | −9.066 | +1.395 | −10.461 | 0 |
| 11 | 28 | −18.522 | −15.021 | −3.502 | 0 |
| 20 | 21 | −0.747 | −1.426 | +0.678 | 28 |
| 23 | 17 | −12.919 | −14.005 | +1.086 | 14 |

The value contribution can exceed the net gain in magnitude or have the opposite sign. A value-sign prevalence near one half therefore says little about the size of the finite value response.

## T2–T3 · E3, the whitening obstruction

For $W=U\operatorname{diag}(\sigma)V^\top$, $H=\mathbb E[xx^\top]$ (uncentered) and $w_i=v_i^\top H v_i$, the exact distortion of a singular-value replacement t is

$$\mathcal E(E;H)=\operatorname{tr}(EHE^\top)=\mathbb E\|Ex\|^2,\qquad
\frac{\mathcal E(W_t-W;H)}{\mathcal E(W;H)}
=\frac{\sum_i w_i(t_i-\sigma_i)^2}{\sum_i w_i\sigma_i^2}.$$

Orthogonality of the output singular vectors removes the cross terms. The probe checks this identity against direct forwards. For a general edit zero error is equivalent to $EH^{1/2}=0$. For this spectral edit, every changed singular direction must have zero input power. The best common radius is $\sum_i w_i\sigma_i/\sum_i w_i$, with irreducible weighted variance. A radius mismatch adds the squared distance to that optimum times total power. Unit whitening can therefore fail on scale alone. Matched polar preserves Frobenius norm with $r=\sqrt{\sum_i\sigma_i^2/128}$, yet still discards variation in active directions.

Report Align $=\sum_i w_i\sigma_i^2/(r^2\operatorname{tr}H)$, the ratio to isotropic input of equal power. V1 is squared overlap of leading right singular and covariance eigenvectors. V4 is the squared Frobenius overlap of the leading four-dimensional bases divided by four. Power is the fraction of input power on those four singular directions. Align ranges from 0.0517 to 2.778. Large leading-direction alignment is **not necessary** for large whitening error. For example o has median Align 0.685 and polar error 0.861. Increasing small active singular values can be costly too.

### Covariance-aware control and live KL

Raw is unchanged, White uses unit singular values, Polar uses r. Aware permits less movement in high-power directions. With $P=rUV^\top$, calibration covariance $H_A=L\operatorname{diag}(\lambda)L^\top$ on ADD, set $\tau=\operatorname{tr}(H_A)/128$ and

$$M=W+(P-W)L\operatorname{diag}(f)L^\top,\qquad
f_i=0\ \text{on the top four},\quad f_i=\tau/(\lambda_i+\tau)\ \text{elsewhere}.$$

This minimizes $\mathcal E(M-W;H_A)+\tau\|M-P\|_F^2$ subject to preserving the top four input directions. The implementation checks their residual. This map generally changes the singular bases. It is allowed to remain closer to W, so the comparison does not establish a win at equal spectral flatness.

White, Polar and Aware columns give median relative output distortion across nine matrices per role, each followed by disjoint SUB distortion and median four-prompt mean KL in nats. Raw is identically zero on all three metrics. The full-vocabulary KL is $D_{\rm KL}(p_{\rm native}\|p_{\rm edit})$ at the trailing space of 2 + 3, 7 + 1, 4 − 1 and 9 − 2. Each independent branch applies a single slice delta at all six tokens. Unedited branch replay gave zero KL. The two addition prompts participate in calibration. SUB columns use the separate 32-row panel for direct errors.


| Role | Align | V1 | V4 | Power | White | SUB | KL | Polar | SUB | KL | Aware | SUB | KL |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| q | 0.968 | 0.0008533 | 0.02139 | 0.03275 | 7.71 | 7.591 | 8.74e-05 | 0.5812 | 0.5928 | 6.412e-07 | 0.02055 | 0.03807 | 1.538e-07 |
| k | 1.054 | 0.004235 | 0.02774 | 0.02122 | 5.802 | 5.758 | 0.0008326 | 0.4882 | 0.4973 | 2.332e-05 | 0.02382 | 0.04383 | 1.054e-05 |
| v | 1.105 | 0.00383 | 0.0283 | 0.03342 | 7.618 | 7.46 | 0.002557 | 0.5131 | 0.5054 | 0.0004845 | 0.01447 | 0.02807 | 6.103e-05 |
| o | 0.6848 | 0.00218 | 0.04891 | 0.01575 | 18.63 | 17.94 | 0.004004 | 0.8607 | 0.8138 | 0.0002162 | 0.009603 | 0.01754 | 1.286e-05 |
| gate | 1.146 | 0.02544 | 0.03776 | 0.064 | 4.621 | 4.749 | 7.897e-05 | 0.3446 | 0.3677 | 1.083e-05 | 0.01621 | 0.03262 | 1.838e-06 |
| up | 1.115 | 0.008686 | 0.02802 | 0.05691 | 4.807 | 4.947 | 0.0003371 | 0.2549 | 0.2556 | 5.78e-06 | 0.01619 | 0.03129 | 1.56e-06 |
| down | 0.9795 | 0.008464 | 0.02662 | 0.03496 | 7 | 7.091 | 0.0004432 | 0.3376 | 0.3434 | 7.958e-06 | 0.006644 | 0.00797 | 2.85e-06 |
| all | 1.054 | 0.005215 | 0.03129 | 0.03496 | 7 | 7.091 | 0.0003371 | 0.4207 | 0.4302 | 2.332e-05 | 0.01584 | 0.0293 | 2.85e-06 |

Aware had lower native and SUB distortion than Polar in 63/63 and lower mean KL in 55/63. KL has a long tail. Across all cells mean KL was 0.1995, 0.004090 and 0.001379 for White, Polar and Aware. Q11 v reached **8.497** for White and **0.04832** for Polar. Its Aware KL was **0.05291**, an explicit reversal. Output energy is a local metric. The downstream network and softmax can suppress or magnify it.

### Quantization around each map

Relative and SUB divide the quantization error by the corresponding mapped output energy. Weight is relative squared Frobenius error. Total compares the rounded map with native W, including map bias and the error cross term. Ratio is the median paired Relative/row, with extrema and wins across 63 matrices. These are activation-weighted PTQ errors. The KL experiment above edits unquantized maps.


| Map | PTQ | Relative | SUB | Weight | Total | Ratio | Min | Max | Wins |
|---|---|---|---|---|---|---|---|---|---|
| raw | row | 0.01487 | 0.01478 | 0.01582 | 0.01487 | 1 | 1 | 1 | 0 |
| raw | had | 0.01294 | 0.0125 | 0.01381 | 0.01294 | 0.8476 | 0.2109 | 1.658 | 47 |
| raw | group16 | 0.00747 | 0.007392 | 0.007788 | 0.00747 | 0.487 | 0.2151 | 0.7502 | 63 |
| raw | cat5 | 0.004467 | 0.004638 | 0.003825 | 0.004467 | 0.2587 | 0.1637 | 1 | 42 |
| raw | dyadic4 | 0.001335 | 0.001893 | 0.02123 | 0.001335 | 0.0642 | 0.0007678 | 0.2065 | 63 |
| raw | dyadicCat5 | 0.0004309 | 0.0005945 | 0.009822 | 0.0004309 | 0.03146 | 0.0001824 | 0.1639 | 63 |
| white | row | 0.01471 | 0.01449 | 0.01435 | 7.223 | 1 | 1 | 1 | 0 |
| white | had | 0.01395 | 0.01391 | 0.01372 | 7.19 | 0.9647 | 0.6425 | 1.365 | 42 |
| white | group16 | 0.00725 | 0.007241 | 0.007388 | 7.223 | 0.4945 | 0.2469 | 0.6747 | 63 |
| white | cat5 | 0.003451 | 0.003438 | 0.003263 | 7.223 | 0.2457 | 0.1542 | 1 | 42 |
| white | dyadic4 | 0.001199 | 0.00172 | 0.02719 | 7.073 | 0.08321 | 0.0008776 | 0.2308 | 63 |
| white | dyadicCat5 | 0.0004489 | 0.0006665 | 0.01389 | 7.063 | 0.03199 | 0.0001968 | 0.1371 | 63 |
| polar | row | 0.01471 | 0.01449 | 0.01435 | 0.4301 | 1 | 1 | 1 | 0 |
| polar | had | 0.01395 | 0.01391 | 0.01372 | 0.4351 | 0.9647 | 0.6425 | 1.365 | 42 |
| polar | group16 | 0.00725 | 0.007241 | 0.007388 | 0.4371 | 0.4945 | 0.2469 | 0.6747 | 63 |
| polar | cat5 | 0.003451 | 0.003438 | 0.003263 | 0.4301 | 0.2457 | 0.1542 | 1 | 42 |
| polar | dyadic4 | 0.001341 | 0.002004 | 0.02552 | 0.4194 | 0.08663 | 0.0008571 | 0.2546 | 63 |
| polar | dyadicCat5 | 0.0004946 | 0.0007002 | 0.01291 | 0.4194 | 0.03408 | 0.0002165 | 0.1266 | 63 |
| aware | row | 0.01436 | 0.01436 | 0.01454 | 0.03603 | 1 | 1 | 1 | 0 |
| aware | had | 0.01395 | 0.01379 | 0.01374 | 0.0338 | 0.9001 | 0.6436 | 1.369 | 43 |
| aware | group16 | 0.0072 | 0.007259 | 0.007402 | 0.02693 | 0.4974 | 0.3752 | 0.683 | 63 |
| aware | cat5 | 0.003485 | 0.003481 | 0.003334 | 0.03055 | 0.2137 | 0.1418 | 1 | 42 |
| aware | dyadic4 | 0.001426 | 0.002106 | 0.0254 | 0.01679 | 0.08348 | 0.0007818 | 0.2323 | 63 |
| aware | dyadicCat5 | 0.0004948 | 0.0007116 | 0.01264 | 0.01679 | 0.03246 | 0.0001635 | 0.1222 | 63 |

**The exact rotation criterion.** For mapped matrix M and orthogonal R, put $E_R=Q(MR)R^\top-M$ and $E_I=Q(M)-M$. Hadamard improves the metric exactly when

$$\operatorname{tr}\{H(E_R^\top E_R-E_I^\top E_I)\}<0.$$

Equality is blindness for this input distribution. Equality for every covariance requires identical error Gram matrices. In a centered independent row-noise model, rotation leaves the row noise isotropic after undoing R, so expected distortion is $\operatorname{tr}(H)\sum_i\|(MR)_{i:}\|_\infty^2/(12q^2)$. Equal summed squared peaks then suffice. Right-invariant ensembles also give equal expected error for isotropic inputs. Neither condition follows merely from flat singular values. In these slices the median rotated/unrotated squared-peak sum changed from **0.842 raw to 0.937 polar**, consistent with less room to improve. Realized rounding also depends on grid alignment and error direction. B23 v changed from a 0.211 ratio to 1.365, while polar Q0 o retained a 0.642 ratio.

**Exact counterexample.** The orthogonal matrix with rows (3,−4)/5 and (4,3)/5 incurs row four-bit squared error $2/1225$. Multiplication by the normalized order-two Hadamard gives absolute row ratios 1:7, exactly representable. Applying the same involution to that rotated matrix reverses the result. Both spectra are flat. The FP64 witness gives 0.00163265 and $3.08\times10^{-32}$.

Group-16 weakly reduces every local peak versus row RTN. Under independent uniform errors its expected weighted error cannot rise since each coordinate variance multiplies a nonnegative covariance diagonal. Endpoint five-bit noise has factor $(7/15)^2$ under the same model. Neither argument promises pointwise deterministic dominance. Here Cat5 won on all 42 protected slices and tied the 21 interior slices for both raw and polar. The all-four-bit dyadic control shows that the calibrated Schur improvement survives without endpoint bits, even while its weight-space error can rise. No quantizer here removes the polar map's own bias.

## T4 · Certificate ledger

| Claim | T1 baseline | T2 discriminator | T3 evidence | T4 |
|---|---|---|---|---|
| Positive orbit and static exponents | Frozen gate, positive scales | Homogeneity and static derivative | Rational and FP64 closure | CERTIFIED_BEDROCK |
| Independent-channel scaling improves ideal RTN | Up rows, down columns | Homogeneous peak cancels | All seven gauges tie, including activation-channel control | FALSE_BEDROCK_SUSPECT |
| Tensor noise minimum | Fixed common bit depth | Feasible peak bound and clipped solution | Checked against every candidate | CERTIFIED_BEDROCK |
| Cubic always wins actual ReLU² PTQ | Same weights and prompts | Realized finite loss | Only 2/9 group-16 improvements | FALSE_BEDROCK_SUSPECT |
| Shared-scale transfer on this panel | ADD selection, SUB evaluation | Paired tensor error | 9/9 SwiGLU and 7/9 ReLU² wins | CERTIFIED_BEDROCK |
| Continuous global optimum of deterministic rounding, model-level speed or quality gain | Seven tested vectors, slice PTQ | Need global search or deployed model | No such certificate here | OPEN_BOUNDARY |
| Square activation has fixed coefficient sign | Same input and down matrix | Diagonal PSD and projection equivalence | Every tested site passes | CERTIFIED_BEDROCK |
| PSD forbids negative finite feedback or implies PSD full Jacobian | Input change | Falling coefficients and untied maps | Scalar counterexample and prefix mass | FALSE_BEDROCK_SUSPECT |
| Negative value prevalence measures W14-A mediation | Static sign versus finite difference | Double negatives and gate offset | Q20 value exceeds net magnitude | FALSE_BEDROCK_SUSPECT |
| Saved focus routes identify those seven prompts | W14-A trie | Node versus prompt index | 27/28 different, legacy replay closes | FALSE_BEDROCK_SUSPECT |
| One layer causes the seven corrections | Native focus panel | Needs live selective interventions | Local coefficients alone | OPEN_BOUNDARY |
| Spectral obstruction and matched-radius distortion | Native covariance | Weighted singular residual | 63 identity checks, median 0.421 | CERTIFIED_BEDROCK |
| Flat spectrum forces rotation blindness | Orthogonal control | Error Gram test | Exact two-way counterexample and polar spread | FALSE_BEDROCK_SUSPECT |
| Group-16 and dyadicCat5 beat row on these polar slices | Common mapped target | Weighted squared error | 63/63 each, differing scale and bit costs | CERTIFIED_BEDROCK |
| Prime Intellect loss mechanism and transfer to optimizer training | W13-D surrogate, W13-B/W7-B PTQ | Requires controlled training and held-out loss | Frozen-weight slice replacement only | OPEN_BOUNDARY |

[W13-D](REPORT_W13D_PRIME_INTELLECT_SPEEDRUN.md) labels 3.28684 → 3.28895 as training loss in the shown run. This probe cannot resolve the validation-loss wording or causally explain the speedrun. The historical 0.01441 versus 0.01439 is a KL observation on trained Muon-shell weights. Orthogonalizing optimizer updates does not make the final weights exactly polar. The present operator tests show why spectral flatness alone is inadequate as a quality objective.

### Reproduction

From the campaign directory run the following in Bash. Keep each JSON before the next pass. The hashes and measured times are in the [receipt](RECEIPT_W14C.md).

```bash
set -e
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1
guard="$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py"
probe=scripts/probe_w14c_relu2_gauge_and_whitening.py
dest=$(mktemp -d "$HOME/.cache/w14c.XXXXXXXX")
for flags in '-I -B' '-I -O -B' '-I -B -W error'; do
  time python3 -I -B "$guard" --exec --min-mem-gib 12 -- \
    ${PYTHON:-python3} $flags "$probe"
  cp w14c_results.json "$dest/$flags.json"
  cmp "$dest/-I -B.json" w14c_results.json
done
cmp "$dest/-I -O -B.json" "$dest/-I -B -W error.json"
sha256sum "$dest"/*.json "$probe" w14c_results.json
```
