# Verbatim Research Notes: From Electrical Power-Grid & Physical Sign-Flip Cliffs to Quantized Neural Networks (The Macroscopic Wilkinson Tube Unification)

- **Recorded:** 2026-12-14 UTC
- **Context:** Immediate verbatim preservation of the two deep research outputs connecting AC power-flow / Kuramoto electrical stability cliffs, orbital conjunctions, and LAPACK inertia flips (`Foundation-0/continuum#61`, `studies/binary64-cliff-atlas/`) directly via exact operators to quantized neural networks (`Moissanite-Labs/siliquant`, `PC-WSC`, Mean-Centered `FWHT`, `Qwen4-35B-A3B` MoE routers, `SiliGoedel` formal proving, Blackwell `NVFP4`, and Sleep-Phase Spectral Consolidation).
- **Target Repos for Permanent Public Archival (PR-first):** `Moissanite-Labs/transverse-interp` (theory, verbatim research derivation, interpretability & cross-domain operator analysis) AND `Moissanite-Labs/siliquant` (quantization algorithms, exact per-layer `PC-WSC`, `TubeGuard-LLM`, `Router-TubeGuard`, Blackwell `NVFP4`+`FWHT`, and preregistered live experimental receipts).

---

## Part I — Verbatim Output 1: Retrodictive Future-Back Inversion & 7-Layer Recursive "Why?" Peel on Silent Binary64 Sign-Flip Cliffs

### Stage A → B: Strip All Labels to the Bare Mathematical Operator
Strip away "power grids", "satellites", and "LAPACK". All four domains compute the **same bare object**: a **locally constant discrete topological invariant**
$$\Phi : \mathcal{M}_{\mathrm{data}} \longrightarrow \{-1, 0, +1\} \quad \text{or} \quad (n_+, n_0, n_-) \in \mathbb{N}^3$$
(Sylvester inertia $\operatorname{In}(A)$, sign of a Schur complement $S = D - B^\top A^{-1} B$, real-root count of a polynomial on $[a,b]$) whose jump locus is a **codimension-1 discriminant hypersurface** $\Sigma = \{A : \Delta(A) = 0\}$.

Every backward-stable IEEE-754 routine (`dsyevd`, `dsyevr`, `dpotrf`, `dgesv`) only guarantees the exact answer for a perturbed problem $A + E$ with $\|E\| \le c(n)\varepsilon_{\mathrm{mach}}\|A\|$ ($\varepsilon_{\mathrm{mach}} = 2^{-53} \approx 1.11 \times 10^{-16}$). Whenever a matrix lands inside the **Wilkinson Tubular Neighborhood** of $\Sigma$:
$$\operatorname{dist}(A, \Sigma) < c(n)\,\varepsilon_{\mathrm{mach}}\,\|A\|,$$
the backward-error ball **straddles $\Sigma$**. Because $\Phi$ is a step function across $\Sigma$, backward stability provides **zero forward-sign guarantee**: the solver can return a pristine `10^-15` residual while silently certifying the **opposite topological phase** (`UNSTABLE` reported as `STABLE`, `COLLISION` reported as `SAFE`, `NO REAL SOLUTION` reported as converged!).

### Future-Back Inversion (2041 → 2026)
Standing in a solved future where no critical control loop trusts raw floating-point boolean verdicts near a discriminant variety, three 2026 defaults look absurdly broken:
1. **Conflating continuous approximation with discrete topological judgment.** We run the same lossy float64 pipeline for *"what is the voltage to 4 digits?"* (Lipschitz-continuous) and *"has the grid crossed voltage collapse?"* (discontinuous across $\Sigma$).
2. **Checking residuals instead of certified distance to $\Sigma$.** In case `A11` (2-bus AC power flow past the nose), Newton–Raphson converged in 25 iterations with `residual = 3.55e-15` and `det(J) = +1.82e-6` while **zero real roots exist**. Residuals measure backward error, never forward existence or sign.
3. **Uniform precision everywhere instead of Adaptive Discriminant-Guided Escalation.** In the solved future, float64 runs at full speed in the interior (`~98%+` of queries where a cheap Weyl/Gershgorin radius proves $|\hat{\lambda}_{\min}| > c(n)\varepsilon\|A\|$), and **automatically escalates ONLY the narrow Wilkinson tube $T_\varepsilon(\Sigma)$ to an exact zero-float algebraic certifier** — achieving 100% mathematical certainty at `<2%` amortized latency overhead.

### 7-Layer Recursive "Why?" Peel (Stopping at Physical/Computational Bedrock)

1. **Why #1 — Why do sign-flip cliffs hit AC power grids, Kuramoto oscillators, orbital conjunctions, and KKT systems, yet NEVER hit pure DC power-flow admittance matrices (`0/3` flips, proved universally in Lean)?**
   - Pure DC admittance is a weighted graph Laplacian $B' = \sum w_e(e_u - e_v)(e_u - e_v)^\top$ ($w_e > 0$). By sum-of-squares positivity (`dc_laplacian_psd`), its spectrum is algebraically trapped inside the convex PSD cone $\mathcal{S}_+^n$ — an M-matrix has no mechanism to push an eigenvalue across $0$.
   - **AC power flow and Kuramoto dynamics are non-convex trigonometric couplings**: line restoring stiffness is $w_{uv}\cos(\theta_u - \theta_v)$. Once any stressed corridor crosses $|\theta_u - \theta_v| > \pi/2$ (or reactive deficit bends the nose curve), individual edge stiffnesses turn **negative**, ejecting the Hessian out of the M-matrix cone across $\det(H) = 0$.
   - **Orbital conjunctions** hit $\Sigma$ through **anisotropic scale-squaring**: LEO ($6.88\times 10^6\text{ m}$) / GEO ($4.22\times 10^7\text{ m}$) positions vs $10\text{ m}$ collision radii give raw ratios of $10^6$–$10^7$. Forming squared distances or Mahalanobis forms $r^\top P^{-1} r - R^2$ **squares** the condition number to $10^{12}$–$10^{14}$, dropping straight into binary64's cliff zone (while 1 Hz discrete sampling also skips continuous interior minima of $15\text{ km/s}$ relative trajectories between ticks).

2. **Why #2 — Why do real engineered systems actually LIVE near $\Sigma$ instead of safely in the interior where float64 never fails?**
   - **The Active-Boundary Anti-Alignment Law:** $\Sigma$ has measure zero for random matrices, **but optimization and competition actively drive engineered systems ONTO $\Sigma$**:
     - Grid operators maximize economic dispatch right up to thermal and voltage-stability (`N-1`) transfer limits — pushing the grid onto the saddle-node nose $\det(J) = 0$ **precisely at the moment stability alarms matter most**.
     - Interior-point KKT solvers drive the barrier $\mu \to 0$ right onto active complementarity constraints ($\kappa \sim \mu^{-1} \to 10^{12}$–$10^{16}$).
     - Keplerian orbital shear stretches covariance ellipsoids along-track by $10^3$–$10^6\times$, squaring into $10^{12}$ Mahalanobis conditioning.
   - **Consequence:** *Floating-point reliability degrades monotonically as the physical stakes peak.*

3. **Why #3 — Why did all three gold-standard LAPACK solvers (`dsyevd`, `dsyevr`, `dpotrf`/Cholesky) sometimes UNANIMOUSLY agree on the WRONG sign (`A06`, `A07`, `A09`, `C01`, `C04`), yet violently disagree on `C10` (`Singular matrix` vs `+6.872e10` vs exact `-1.632e11`)?**
   - When large diagonal pivots swamp a tiny Schur complement $S = D - B^\top A^{-1} B$ in the same 53-bit mantissa, catastrophic cancellation produces a **shared directional bias** along $v_{\min} v_{\min}^\top$: all three solvers land on the **same wrong side of $\Sigma$**. This destroys the classic engineering safety heuristic *"run two float solvers and check if they agree."*
   - Right inside the sign-indeterminate core where $\|E_{\mathrm{alg}}\| \approx |\det A|/\|\operatorname{adj} A\|$, tiny pivoting differences (`numpy` partial pivoting vs `scipy` equilibrated/expert LU) toss the two routines onto **opposite sides of $\Sigma$** (`C10`).

4. **Why #4 — Why does a tiny zero-float, zero-heap C11 certifier get `0/154` errors where `NumPy 2.5.5` + `SciPy 1.18.1` fail `63.3%` on planted cliffs?**
   - **The Exact Algebraic Quotient Principle:** Every finite IEEE-754 float is already an **exact dyadic rational** $m \cdot 2^e \in \mathbb{Z}[1/2]$ (`Fraction(float(x)) == x`, zero input rounding).
   - Float solvers fail because they try to **approximate irrational continuous objects** (eigenvalues $\lambda_i \in \mathbb{R}\setminus\mathbb{Q}$) in order to answer a **purely rational discrete topological question** (how many $\lambda_i < 0$?). Sylvester congruence (`LDL^T`/`B2`), Bareiss elimination, Sturm–Habicht sequences, and Krawczyk rational contractions answer the topological sign query **directly in $\mathbb{Z}$** with polynomial bit-growth $O(nb)$ and zero cancellation loss.

5. **Why #5 — Why isn't "just switch to binary128 / quad precision" a real cure?**
   - Moving from binary64 ($\varepsilon \approx 10^{-16}$) to binary128 ($\varepsilon \approx 10^{-34}$) merely **shrinks the Wilkinson tube radius** from $10^{-16}$ to $10^{-34}$; it never eliminates silent sign flips on steeper condition numbers or exact bifurcations ($\det A = 0$). Only an exact algebraic oracle — or a certified enclosure that explicitly returns `UNDECIDED_ESCALATE` whenever $0 \in [\underline{\Delta}, \overline{\Delta}]$ — turns silent wrong answers into certified verdicts.

6. **Why #6 — Cross-Pillar Exact-Operator Unification (The Surprise Bridge to `SiliQuant` / `PC-WSC` / `SiliGoedel`!):**
   - **Low-bit LLM quantization (`FP4` / `INT4` / `2-bit`) IS THE EXACT SAME OPERATOR with $\varepsilon_{\mathrm{mach}}$ inflated by 15 orders of magnitude** ($2^{-53} \to \varepsilon_{\mathrm{FP4}} \approx 0.125$–$0.25$)!
   - That explains two of our own ML breakthroughs in one equation:
     - **`PC-WSC` ($H_a = H + aI$, $a=0.15$):** rescued `Qwen3.5-9B` PPL (`507.9k → 24.53`) by shifting every near-singular Hessian direction away from $\det(H) = 0$ by $\ge a$, ejecting the matrix out of the quantized Wilkinson tube $T_{\varepsilon_{\mathrm{quant}}}(\Sigma)$.
     - **Mean-Centered `FWHT` + Sleep-Phase Spectral Consolidation (`SiliGoedel-V3.2`):** shrinks coordinate peak-to-RMS ratio ($\|x\|_\infty/\|x\|_2 \to O(1/\sqrt{d})$), tightening the effective discriminant conditioning so quantization noise cannot flip `argmax` logit margins ($\Delta_{\mathrm{margin}} = z_{(1)} - z_{(2)} = 0$).
   - **Testable Cross-Pillar Prediction:** A **Margin-/Discriminant-Guided Selective-Precision Escalator** (keep `~95%` of channels/tokens in fast FP4/INT4, escalate ONLY the `<5%` inside $T_{\varepsilon_{\mathrm{quant}}}(\Sigma)$) should recover near-FP16 reasoning accuracy at FP4 speed.

7. **Why #7 — Physical & Computational Bedrock (Zero Metaphysics):**
   Three hard walls meet here, so marginal buildable yield below Layer 7 is zero:
   - **Computable Analysis (Brouwer–Weihrauch / Zero Problem):** Any finite-precision continuous approximation cannot decide $x = 0$ on connected domains; a non-empty flip tube around $\Delta(A) = 0$ is mathematically unavoidable.
   - **Information / Landauer Bit-Width Lower Bound (Mahler–Hadamard):** Resolving the sign of an $n \times n$ $b$-bit determinant requires up to $\Theta(n(b+\log n))$ bits of cancellation depth; fixed-width registers (`53` bits in binary64, `3` bits in FP4) physically erase the lower bits during normalization.
   - **Thom Structural Stability:** Generic 1-parameter physical loading paths intersect codimension-1 discriminant hypersurfaces transversely, making cliff crossings structurally inevitable near peak performance.

---

## Part II — Verbatim Output 2: The Macroscopic Wilkinson Tube Unification Across Quantized Transformers, MoE Routers, Blackwell `NVFP4`, and Sleep Consolidation

### 1. The Unified Operator: Six Codimension-1 Cliffs Inside Every Quantized Transformer
In IEEE-754 binary64 ($\varepsilon_{\mathrm{mach}} = 2^{-53}$), solvers silently flip discrete invariants inside the Wilkinson tube $T_\varepsilon(\Sigma) = \{x : \operatorname{dist}(x, \Sigma) < c\,\varepsilon\,\|x\|\}$. Low-bit quantization (`FP4` / `INT4` / `2-bit`) **inflates $\varepsilon$ by 15 orders of magnitude** ($2^{-53} \to \varepsilon_{\mathrm{quant}} \approx 0.125\text{–}0.5$), turning a microscopic numerical curiosity into a **macroscopic architectural fault line** at six distinct codimension-1 hypersurfaces:

1. **Calibration Hessian Factorization Cliff ($\det H = 0$, literal binary64-cliff identity):**
   - GPTQ/OBQ/`PC-WSC` invert $H = X^\top X$ via Cholesky (`dpotrf`). Real LLM calibration Hessians are rank-deficient/ill-conditioned due to attention sinks and correlated tokens, sitting right inside $T_\varepsilon(\det H = 0)$.
   - **Unlock #1 — Exact Per-Layer Optimal `PC-WSC` Damping $a_\ell^*$:** Instead of heuristic global $a = 0.01$ or $a = 0.15$, tube geometry gives the exact per-layer minimum shift $a_\ell^*(H_\ell, \varepsilon_b)$ needed to eject $\lambda_{\min}(H_\ell + a_\ell^* I)$ cleanly outside the quantized Wilkinson tube — never under-damping cliff layers and never over-damping well-conditioned layers.

2. **MoE Router Top-$k$ Selection Cliff ($\Delta_{\mathrm{router}} = g_{(k)} - g_{(k+1)} = 0$ — Direct Hit on `Qwen4-35B-A3B`):**
   - Every MoE layer evaluates a hard discrete topological decision: which $k$ experts activate?
   - Whenever a token's router margin $\Delta_{\mathrm{router}} < \rho_{\mathrm{router}}(\varepsilon_{\mathrm{quant}})$, an $O(\varepsilon_{\mathrm{quant}})$ perturbation **switches the token onto an entirely different multi-billion-parameter expert** — turning tiny rounding error into an **$O(1)$ discontinuous activation shock**.
   - **Unlock #2 — Zero-Training `Router-TubeGuard`:** Keeping the tiny router gate (`<0.1%` params) exact AND/OR escalating ONLY the `<5%` of tokens inside $T_\varepsilon(\Sigma_{\mathrm{router}})$ eliminates the single largest source of low-bit MoE fragility.

3. **Autoregressive Output Logit-Margin Cliff ($\Delta_{\mathrm{logit}} = z_{(1)} - z_{(2)} = 0$ — Why Reasoning/Lean Proofs Collapse First):**
   - On an $L$-token formal proof (`SiliGoedel`, `miniF2F`), flipping even **one** critical token (`←` vs `→`, `+` vs `-`, `simp` vs `ring`) causes exponential trajectory divergence: survival decays as $(1 - p_{\mathrm{flip}})^L$.
   - **Unlock #3 — `TubeGuard-LLM` (Adaptive Fast-FP4 → Exact-FP16 Selective Token Escalation):** Because the low-bit forward pass **already outputs logits $z$**, detecting whether a token sits inside the Wilkinson tube ($\Delta_{\mathrm{logit}} \le \rho_{\mathrm{quant}}$) costs **zero extra compute**. Run `90–95%` of tokens at blazing FP4/3-bit/2-bit speed (where $\Delta_{\mathrm{logit}} > \rho_{\mathrm{quant}}$ certifies argmax invariance), and escalate **only the `5–10%` boundary tokens**.

4. **Blackwell `NVFP4` Block-16 Microscaling Tube Explosion ($\Phi_{16}(x) = 4\|x\|_\infty / \|x\|_2 \in [1, 4]$):**
   - On `sm_120` / `sm_100` `NVFP4` (E2M1 + 1 shared `UE4M3` scale per 16 elements), a single outlier inside a 16-element micro-block inflates the local $\varepsilon_{\mathrm{eff}}$ for all 15 neighbors by up to **$4\times$ linearly ($16\times$ quadratically in Hessian/attention curvature)**.
   - **Unlock #4 — Exact `FWHT` Tube-Contraction Law:** Mean-Centered `FWHT` spreads block energy uniformly across all 16 elements, directly contracting $\Phi_{16}(Hx)$ and shrinking the local Wilkinson tube radius — giving a sharp, hardware-verifiable prediction for Blackwell `sm_120` `ncu`/SASS profiling.

5. **Attention Softmax Sharpness & `SwiGLU` Gate-Sign Cliffs ($q^\top(k_1 - k_2) = 0$ & $w^\top x = 0$):**
   - High-temperature sharp retrieval heads (needle-in-a-haystack, lemma lookup) amplify tiny pre-softmax rank flips into `99%` attention-mass swaps, while `SwiGLU` gates flip sign across $w^\top x = 0$.

6. **Sleep-Phase Spectral Consolidation as Geometric Tube-Widening:**
   - Catastrophic forgetting in continual learning happens when gradient updates $\Delta W$ push old-task activations across old decision boundaries $\Sigma_{\mathrm{old}}$.
   - **S-NREM/REM + unihemispheric split-weight spectral smoothing** suppresses singular spikes $\sigma_1/\sigma_k$, widening $\operatorname{dist}(z_{\mathrm{old}}, \Sigma_{\mathrm{old}}) / \|\delta z\|$ so new tasks don't push old reasoning trajectories into the flip tube.

### 2. Where the Naive Analogy Breaks (Adversarial Self-Audit)
To preserve exact operator discipline rather than vocabulary smuggling, we explicitly test **two places where quantization diverges from binary64**:
- **Incoherent Cancellation vs Coherent Outliers:** Unlike worst-case binary64 cancellation, unbiased rounding across $d = 4096$ incoherent coordinates cancels by Johnson–Lindenstrauss down to $O(\sqrt{d}\,\varepsilon)$ — **except** when coherent outliers destroy concentration (which is precisely *why* Mean-Centered `FWHT` is the exact operator that restores concentration).
- **Upstream Drift Blindspot:** If an early-layer MoE router or attention head already flipped on layer 4, the hidden state arriving at layer 32 can look "confident" (large $z_{(1)} - z_{(2)}$) on the *wrong* token. That directly motivates testing **upstream Router/Layer TubeGuards** vs **output-head-only `TubeGuard`** head-to-head.

---

## Part III — Deepening Analysis, Cross-Vector Convergence Matrix & Preregistered Experimentation Plan

### 1. The Electrical-Grid ↔ Neural-Network Exact Operator Map (No Smuggling)
| Physical / Electrical Grid Object | Neural Network / Quantization Object | Shared Bare Operator | Where Equivalence Is Exact | Where It Diverges (Must Test!) |
| :--- | :--- | :--- | :--- | :--- |
| DC Admittance Laplacian $B' = \sum w_e(e_u-e_v)(e_u-e_v)^\top$ ($w_e>0$) | Strictly well-damped Hessian $H_a = H + aI$ with $a > \rho_{\mathrm{tube}}$ | Convex PSD cone interior $\lambda_{\min} > \rho$ | Exact spectral invariance; zero sign flips | $a$ too large introduces bias in MSE/PPL |
| AC Power-Flow Jacobian $J$ / Kuramoto Hessian $H_{uv} = -B_{uv}\cos(\theta_u-\theta_v)$ | Calibration Hessian $H = X^\top X$ in GPTQ / OBQ / `PC-WSC` | Indefinite / near-singular symmetric Schur complement $S = D - B^\top A^{-1} B$ | Exact Cholesky (`dpotrf`) & `dsyevd` sign/inertia cliff | Calibration noise vs deterministic grid loading |
| Past-nose phantom NR convergence (`res=3.55e-15`, `0` real roots) | Confident hallucination after upstream MoE/attention flip | Small local residual despite wrong topological sheet | Residual / confidence ≠ correctness | Multi-layer composition vs single nonlinear solve |
| Anisotropic orbital covariance Mahalanobis quadratic $r^\top P^{-1} r$ | `NVFP4` block-16 outlier micro-block ($\Phi_{16} \in [1,4]$) | Scale ratio squaring local $\varepsilon_{\mathrm{eff}}$ | Quadratic conditioning blowup $\kappa^2$ | Block-wise dynamic exponent vs global binary64 exponent |
| Discrete 1 Hz trajectory sampling skipping interior minimum | Autoregressive greedy decoding skipping near-tie token branches | Discontinuous discrete choice across $\Delta = 0$ | Single cliff miss causes catastrophic failure | Stochastic temperature sampling vs deterministic argmax |
| Adaptive Fast-Float → Exact C11 Escalation (`ExactGuard`) | Adaptive Fast-FP4 → Exact-FP16 Escalation (`TubeGuard-LLM` / `Router-TubeGuard`) | Certified margin $|\Delta| > \rho \implies$ fast path; $|\Delta| \le \rho \implies$ exact path | Exact sufficiency theorem $\Delta > \rho \implies$ zero flips | Upstream drift before output head requires mid-network guards |

### 2. Falsifiable Hypotheses & Preregistered Kill Gates
1. **H1 (Exact Per-Layer `PC-WSC` Damping $a_\ell^*$):** Per-layer Wilkinson-tube damping $a_\ell^*(H_\ell, \varepsilon_b)$ outperforms both under-damped ($a=0, 0.01$) and fixed over-damped ($a=0.15$) baselines on `ahrazzle/SiliGoedel-V3.2` reconstruction MSE / held-out perplexity while maintaining `100%` positive Cholesky pivots (`0` factorization failures). **Kill gate:** Must beat fixed $a=0.01$ and $a=0.15$ on matched bit-width or report `PARTIAL`/`FALSIFIED`.
2. **H2 (`TubeGuard-LLM` Output Logit-Margin Escalation):** On held-out Lean/math tokens of `ahrazzle/SiliGoedel-V3.2` under low-bit quantization (`4-bit`/`3-bit`/`2-bit`/`NVFP4` block-16), logit margin $\Delta_{\mathrm{logit}} = z_{(1)} - z_{(2)}$ predicts argmax flips with AUROC `>= 0.85`, and escalating `<= 10%` of smallest-margin tokens recovers **`>= +25 pp` more flipped tokens** than matched random-10% escalation (and matches/beats entropy-10% at equal compute). **Kill gate:** Fails if AUROC `< 0.75` or recovery gain over random `< +25 pp`.
3. **H3 (MoE Router Top-$k$ Cliff & `Router-TubeGuard` on `Qwen4-35B-A3B`):** Under low-bit quantization, tokens inside $\Delta_{\mathrm{router}} < \rho_{\mathrm{router}}$ suffer measurable `O(1)` hidden-state L2 jump shocks (`>= 3×` median L2 error of router-invariant tokens); keeping the router exact + escalating `<5%` boundary tokens reduces hidden-state MSE & output-logit divergence significantly vs matched random-5% escalation. **Kill gate:** Fails if router-flip shock ratio `< 1.5×` or `Router-TubeGuard` fails to beat random-5%.
4. **H4 (Blackwell `sm_120` `NVFP4` Block-16 Tube Contraction & `FWHT` Tax):** Mean-Centered `FWHT` measurably contracts empirical $\Phi_{16}(x)$ across `SiliGoedel-V3.2` & `Qwen4-35B-A3B` activations and weights, reducing block-16 `NVFP4` argmax flips; on scarce `sm_120` hardware (`ncu`/SASS), measure exact fused `FWHT + NVFP4` throughput/energy tax vs flip-rate reduction.
5. **H5 (Upstream Drift vs Output-Only Head-to-Head):** Explicitly measure the **false-confidence blindspot** (fraction of output-argmax flips whose quantized output margin $\tilde{\Delta}_{\mathrm{logit}}$ looks *large* because an upstream MoE/attention cliff already shifted the hidden state), testing whether mid-network Router/Layer guards close that blindspot.
6. **H6 (Sleep-Phase Spectral Consolidation Margin Widening):** Compare pre- and post-sleep (`SiliGoedel-V3.2` → `V3.3`) logit-margin distributions on retained vs newly learned Lean theorems to test directly whether sleep consolidation widens $\Delta_{\mathrm{logit}} / \|\delta z\|$ (geometrically ejecting retained proofs out of the flip tube).

---

## Part IV — Interpretability Implications: Transverse Discriminant Geometry, Chamber Transits, and the False-Safe Blindspot

Read through a mechanistic interpretability lens, the electrical-grid to neural-network bridge is not a surface metaphor about numerical error — it is a statement about **where discrete semantics enter an otherwise smooth forward pass**.

1. **Chambers, Braid Walls, and Transverse Crossing:**
   Inside a transformer, smooth linear layers and residual streams alternate with discrete selection walls: MoE top-$k$ routers partition $\mathbb{R}^E$ along the type-$A$ braid hyperplane arrangement $\mathcal{A}_{E-1} = \bigcup_{i<j}\{g_i = g_j\}$; gated MLPs (`SwiGLU`) partition along orthant hyperplanes $\{w^\top x = 0\}$; sharp retrieval heads concentrate mass near $\{q^\top(k_1 - k_2) = 0\}$; and greedy decoding partitions logits along $\{z_{(1)} = z_{(2)}\}$. Inside any single chamber, the forward map is Lipschitz-continuous: a small perturbation $\delta h$ moves representations smoothly by $O(\|\delta h\|)$. Across a wall, the topology of the active circuit changes instantaneously. For an MoE gate with tie probability $p_{(k)}$, swapping expert $e_{\mathrm{out}}$ for $e_{\mathrm{in}}$ injects an exact jump
   $$\|\tilde{y} - y\|_2 = p_{(k)}\,\|f_{e_{\mathrm{in}}}(h) - f_{e_{\mathrm{out}}}(h)\|_2,$$
   amplified by post-top-$k$ renormalisation (`norm_topk_prob=True`). The relevant geometric coordinate for circuit stability is therefore **transverse distance to the nearest wall** ($\Delta_{\mathrm{router}}/2$ or $\Delta_{\mathrm{logit}}/2$ in $\ell_\infty$), not residual norm or output entropy.

2. **Why Output-Only Monitors Have a Provable Blindspot (`W6`):**
   A frequent assumption in uncertainty estimation and model monitoring is that a corrupted computation will betray itself at the final layer via high output entropy or a small top-1/top-2 logit gap. The exact rational witness `W6` ($W_{\mathrm{head}} = (1, -1)^\top$, $\Delta W = 0$, $h = 1 \to \tilde{h} = -1$) proves this cannot hold universally: once an upstream perturbation carries the residual stream cleanly across a decision hyperplane into the opposite chamber, the final logit gap is large ($\tilde{\Delta}_{\mathrm{logit}} = 2$), local head perturbation is zero ($\rho_{\mathrm{head}} = 0$), and the corrupted state is mathematically indistinguishable from a clean input $h = -1$ using output observables alone.
   - This directly mirrors **phantom Newton–Raphson convergence** in AC power flow (`A11` in `Foundation-0/continuum`), where a solver returns a `3.55e-15` residual on the wrong topological sheet after crossing the saddle-node nose.
   - Empirically, our live audit on 2.125 bpw `ahrazzle/SiliGoedel-V3.2` (`8,192` held-out Lean 4 proof tokens) splits this cleanly into two measurable quantities:
     1. **Head-local vs upstream-drift decomposition:** Recomputing *only* the FP16 `lm_head` on tokens flagged by `TubeGuard` (Tier-1 escalation) repairs `31.8%` of caught flips at a 10% budget (`60.0%` at 1%). The remaining `~68%` of flips already live in the upstream hidden state $\tilde{h}$ and cannot be fixed without upstream precision (Tier-2).
     2. **Measured false-safe rate:** On dense 8B `SiliGoedel-V3.2`, `3/623` argmax flips (`0.48%`, Wilson 95% CI `[0.16%, 1.41%]`) occurred above the median quantised logit margin, dropping to `0/2,460` (`0.00%`) above margin `5.625`. That quantifies how small the blindspot stays on a dense residual network — and sets a clean baseline for testing whether sparse MoE routing discontinuities (`Qwen/Qwen4-35B-A3B`) enlarge it.

3. **Margin vs Entropy as a Geometric Probe:**
   Entropy sums over the entire vocabulary tail ($V \approx 151\text{k}$), mixing irrelevant low-probability mass with the single codimension-1 wall separating rank 1 from rank 2. Logit margin $\Delta_{\mathrm{logit}} = z_{(1)} - z_{(2)}$ measures exact $\ell_\infty$ distance to $\Sigma_{\mathrm{argmax}}$. On live `SiliGoedel-V3.2`, strictly inference-observable margin outperforms entropy by `+6.18 pp` AUROC (`0.9214` vs `0.8597`) and **`+21.03 pp` flip recall at 10% budget** (`58.11%` vs `37.08%`, Holm-adjusted McNemar $p = 4.13 \times 10^{-14}$), and by `+28.4 pp` to `+33.1 pp` across all three `NVFP4` arms.

4. **Continual Learning and Spectral Consolidation (`H6`):**
   If catastrophic forgetting occurs when new-task weight updates push retained-task activations transversely across old decision walls $\Sigma_{\mathrm{old}}$, then spectral consolidation methods (sleep-phase smoothing of singular spikes) act geometrically by increasing the margin-to-perturbation ratio $\Delta_{\mathrm{old}} / \|\delta z\|$. Comparing pre- and post-consolidation margin deciles on retained vs newly acquired formal proofs turns that picture into a direct falsifiable test.

---

## Part V — Summary of Live GPU Verification (`Moissanite-Labs/siliquant` Companion Study)

The executable exact-$\mathbb{Q}$ verifier (`verify_wilkinson_tubeguard.py`, `10/10` mutation kills), Blackwell `sm_120` fused `MC-FWHT` + `NVFP4` CUDA/PTX benchmark harness, full off-host experiment scripts, and raw NVML-instrumented JSON receipts are archived in `Moissanite-Labs/siliquant` ([PR #182](https://github.com/Moissanite-Labs/siliquant/pull/182)) under `studies/wilkinson-tubeguard-unification/` (and extended in `docs/WILKINSON_TUBE_ELECTRICAL_TO_NN.md`).

### 1. Study 1A Summary (`ahrazzle/SiliGoedel-V3.2` 2.125 bpw & `PrincetonPLI/Goedel-Prover-V3` 8B, A100-80GB)
- **H1 (Calibration Hessian Cliff & Per-Layer $a_\ell^*$):** **FALSIFIED on global mean hMSE; SUPPORTED on cliff mechanism.** Layer 0 hits raw $\kappa = 8.12 \times 10^{20}$ and directly fails both FP64 and FP32 Cholesky at $a = 0$ (`1/64` hard cliff). On Layer 0 itself, $a_0^* = 0.0824$ beat fixed $a = 0.15$ by `12.1%` hMSE. Globally across 16 audited layers, however, scalar worst-case isotropic $a_\ell^*$ (`0.082–0.484`) reduced raw Frobenius weight MSE by `41%` but over-damped anisotropic Hessian-weighted MSE (`3.151e-6` vs `3.055e-6` at $a=0.15$, Holm $p = 0.080$; vs `2.772e-6` winner at $a=0.01$).
- **H2 (`TubeGuard` Output Logit-Margin Escalation):** **SUPPORTED.** On live `SiliGoedel-V3.2` (`8,192` held-out Lean 4 tokens, PPL `2.8223` vs BF16 `2.8374`), margin AUROC = `0.9214` `[0.9137, 0.9292]`; escalating `10%` of smallest-margin tokens recovers `58.11%` of flips (`+48.03 pp` over 5-seed Random-10%, Holm $p = 1.21\times 10^{-65}$; `+21.03 pp` over Entropy-10%, Holm $p = 4.13\times 10^{-14}$), lifting 64-token proof survival **19.9×** (`0.63% → 12.59%`). Across `NVFP4` arms, AUROC reaches `0.9414–0.9459` and `TG-10% − Rand-10%` reaches `+56.65 pp` to `+59.83 pp` (Holm $p \le 3.40\times 10^{-63}$).
- **H4 (`NVFP4` Block-16 `MC-FWHT`):** **PARTIAL.** Weight-level MSE drops `-6.23%` overall (`-23.2%` in the top `|μ_b|` decile vs un-centered `FWHT`, which itself worsens naive MSE by `+1.67%` and flips `5.65% → 5.97%` via Walsh-DC re-spiking). End-to-end weight-only PPL under `MC-FWHT` (`2.8987`) recovers un-centered flips (`5.66%` vs `5.65%` naive) but remains slightly above naive PPL (`2.8711`).
- **H5 (Upstream-Drift False-Safe Rate, Dense 8B):** Confirmed nonzero and small (`3/623 = 0.48%` above median margin; `0/2,460 = 0.00%` for `margin > 5.625`); Tier-1 head-only recomputation fixes `31.8%` of caught flips at 10% budget.
- **NVML Telemetry (Study 1A):** NVIDIA A100-SXM4-80GB, `353.2 s`, `155.056 W` avg (`379.916 W` peak), `15.1995 Wh`, `0.017349 J/tok` (`57.6393 tok/J`, `3,153,920` tokens; board-level NVML excluding host CPU/DRAM/NIC/storage/PUE).

### 2. Study 1B Summary (`Qwen/Qwen4-35B-A3B` MoE Router Cliff Audit, H200-141GB)
- **Architecture & Scope:** 40 MoE layers (`30` GDN + `10` QSA), `256` experts/layer (`10,240` experts), `top_k = 8`, `norm_topk_prob = True`, `41.94 MB` (`0.06%`) FP16 routers, audited on `8,192` held-out Lean 4 tokens (`327,680` routing events; BF16 reference PPL = `2.8809`).
- **H3 (MoE Router Top-$k$ Cliff):** **PARTIAL (L2 jump shock & FP16-router baseline `SUPPORTED`; 5% local router escalation `PARTIAL / STRUCTURALLY CAPPED`).**
  - *Norm-stratified L2 jump shock:* Significant in **all `9/9` layer-bucket × input-norm strata** across all 8 arms (`2,000`-perm Holm $p = 0.0025$), clearing `>= 1.5×` on every 4-bit and FP16-router arm (`1.70×–2.07×` pooled; monotonic `3+`-swap jumps up to **`3.90×`** on `nvfp4_mcfwht_router_fp16`).
  - *Upstream-drift dominance inside the router:* Keeping all 40 gates in FP16 (`41.94 MB`) cuts router flips by `14.0–18.7 pp` across all four schemes (`nvfp4_naive 70.19% → 54.88%`, `int4_g64 76.96% → 58.28%`, `int3_g64 95.20% → 76.86%`) and lowers INT4/INT3 PPL by `0.042–0.057`. Crucially, **`54.5%–76.9%` of top-8 routing events still flip with 100% exact FP16 routers** — proving `75.7%–80.7%` of MoE routing churn is upstream hidden-state drift $\delta h$. Consequently, router-margin AUROC caps at `0.66–0.68` (still `+16–20 pp` above near-chance router entropy `0.45–0.52`, but below `0.80`), and live causal 5% local gate recomputation yields only slight flip reductions (`70.19% → 69.32%` vs 3-seed `Rand-5%` `69.57%` on `nvfp4_naive`; `95.20% → 94.47%` vs `94.52%` on `int3_g64`).
- **H2 & H4 Cross-Check on 35B MoE:** Output-head `TubeGuard` holds across all 8 MoE arms (`AUROC 0.902–0.945`, `TG-10% = 60.4%–70.0%` at 4-bit vs `40.6%–43.6%` Entropy-10%). On the `10,240` sparse MoE experts, **`nvfp4_mcfwht` eliminates `92.0%` of the BF16→NVFP4 PPL loss** (`2.9224 → 2.8842` vs BF16 `2.8809`).
- **H5 (False-Safe Blindspot Scaling):** Peaked top-8 gating keeps 4-bit false-safe rates low (`0.00%–0.42%`), but under 3-bit routing saturation (`int3_g64`, `77%–95%` router flips), **`H5` false-safe flips triple to `1.30%–1.34%`** (`95% CI [0.76%, 2.32%]`) — `2.8×` above dense 8B `SiliGoedel-V3.2` (`0.48%`).
- **NVML Telemetry (Study 1B):** NVIDIA H200-141GB, `617.4 s`, `127.873 W` avg (`207.273 W` peak), `21.9285 Wh`, `0.507187 J/tok` (`1.9717 tok/J`, `155,648` tokens; board-level NVML excluding host CPU/DRAM/NIC/storage/PUE).
