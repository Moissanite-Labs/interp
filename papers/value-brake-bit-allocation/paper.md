# The Radial Blind Spot in RMSNorm Transformers: From Value Brakes to Bit Allocation

**Ahraz Arifuddin** · Moissanite Labs · December 2026

*Version 3.*

## Abstract

Allocating bits by steering sensitivity gave higher quantisation loss than uniform precision on two Transformer checkpoints. Final RMSNorm suppresses length changes more than direction changes, guiding a 2-bit clipping rule that cut KL divergence by 5.58% and 5.71% against a diagonal activation baseline. On Qwen2.5-1.5B Base and Instruct, restoring live final-layer Value reversed 33 and 27 steering wins across 150 directed swaps per checkpoint. Uniform Gate and Value precision gave the lowest prose KL among tested allocations at both 3 and 4 bits per weight. For clipping, TANG_KRON combines within-block activation second moments with row weights derived from RMSNorm and the softmax Fisher. In a CPU simulation on the final down projection alone, held-out KL was 0.116443 and 0.118210 over 766 prose positions. Round-to-nearest incurred 5.30 and 5.38 times as much KL. Arithmetic totals matched FP32 at 140/142 and 141/142. For interpretability, we prove that each token's winning set is an interval, possibly empty, along a fixed final-Value interpolation. The proof also covers affine residual paths in modded-nanogpt with a fixed readout. A separate suite checks the algebra with 345 exact rational tests. Training gains and packed inference costs remain unmeasured.

## 1. Introduction

If freezing a branch changes which word a Transformer predicts, should that branch get more bits? In the last SwiGLU block, restoring the live Value pathway consistently pulled lost steering targets back to their source answers. Yet allocating precision according to the late-layer interventions gave higher held-out KL divergence than reversing the schedule.

A freeze replaces a signal. Quantising a weight changes the signal by an amount that depends on its input. At the final down projection, we can follow this error through RMSNorm and the vocabulary head to the output distribution. The derivative of RMSNorm before its learned gain attenuates the radial component. Only in the zero-epsilon limit at a nonzero state does that component disappear.

For the final down projection at 2 bits with round-to-nearest, the tangential share of output error energy was 99.75% on Base and 99.78% on Instruct. Even within that plane, two errors of equal length can move probability mass by different amounts. This motivates a clipping objective that combines the correlations between input columns with the sensitivity of the readout to each output row.

ChainSearch [chainsearch2026] reports that reasoning correctness is linearly decodable from activations (end-of-trace test AUROC ≈ 0.94) while additive steering improves outcomes inconsistently; we use it as an external comparator, verify its exact combinatorial core independently (Appendix B), and do not replicate its probe or claim its failure mechanism.

The Platonic Representation Hypothesis concerns convergence across models [platonicrep2024]. The JEPA result gives agreement up to rotation under assumptions on the model and the positive pairs [jepa_prh2026]. Plato's Key tests whether a rotation and a global scale let a recipient use a donor's hidden state [platoskey2026]. Our fingerprinting controls in Appendix A compare representations on fixed inputs, a question related to behavioural fingerprinting [muat2026]. They do not test donor substitution.

GPTQ [frantar2022gptq] uses calibration data to minimise reconstruction error during quantisation. The qfnx trellis quantiser [lxe_qfnx2026] promotes `down_proj` from a specified layer onward. That implementation motivates testing late down projections but does not isolate the effect of promotion. The q4x implementation uses group clipping with different quantiser geometry [lxe_q4x2026]. A calibration catalogue distinguishes routed down inputs from shared gate and up inputs [lxe_inference_opt2026].

The gated feed-forward block uses SwiGLU [shazeer2020glu]. The readout analysis draws on information geometry [amari_nagaoka2000], the Sherman-Morrison and Woodbury identities [sherman_morrison1950, woodbury1950] and regularisation [tikhonov1963].

The four-corner interventions isolate the final Value brake and penultimate amplifier (§4). With a fixed gate and readout, endpoint token IDs bound the number of steering wins throughout the interpolation (§5). We derive the allocation criterion and readout differential in §6, test the allocation and clipping rules in §7 and §8 and examine which assumptions hold for NanoGPT in §9. Section 10 separates measured effects from proposed tests.

## 2. Checkpoints, panels and interventions

### 2.1 Checkpoints and evaluation panels

The main steering and quantisation experiments use Qwen2.5-1.5B Base (B, revision `8faed761d45a263340a0528343f099c05c9a4323`) and Qwen2.5-1.5B-Instruct (I, revision `989aa7980e4cf806f80c7fef2b1adb7bc71aa306`) [qwen25family2024]. Both have 28 layers (indexed from zero, L0-L27), hidden width 1536, MLP width 8960, tied embeddings, vocabulary 151,936, and final RMSNorm epsilon $10^{-6}$.

Evaluation is CPU FP32 on stored weights with eager attention, six threads, one inter-op thread and deterministic algorithms; weight simulation writes dequantised floats, so no packed-memory or GPU timing inference is drawn anywhere in this paper.

The prose panel is 12 authored test passages giving 766 adjacent unpadded next-token pairs, pooled by token; calibration uses four disjoint texts. No chat template or special tokens are applied. Let $p$ be the checkpoint's FP32 teacher distribution, $q$ a variant's, and $y$ the observed token.

We report KL as mean $D_{\mathrm{KL}}(p\Vert q)$, NLL as mean $-\log q_y$, PPL as $\exp(\mathrm{NLL})$, and ΔNLL as variant minus FP32, all in natural logs. Diagnostics are the mean raw logit norm $\operatorname{mean}\|z\|_2$, mean entropy $H(q)$, mean maximum probability, and top-1 agreement (the fraction of positions where teacher and variant unrestricted argmax IDs match).

The arithmetic panel has, in each of two formats (digit and spoken word), 36 positive ordered ADD pairs with sum 2-9 and 35 SUB pairs with $3\le a\le 9$, $1\le b<a$; all 71 pairs appear twice, giving 142 scored prompts. The word format carries two demonstrations; the digit format ends in a space after the equals sign; the driver checks a one-token answer suffix.

Hits count unrestricted final-position top IDs, and the margin is the mean true logit minus the strongest other logit (distinct from the swap contrast of §2.2). FP32 panel counts in digit ADD, digit SUB, word ADD, word SUB order are (34, 35, 36, 35) for B and (35, 35, 36, 35) for I.

### 2.2 The steering edit

Layers are indexed from zero throughout. At the last token after the MLP of L23 we take 36 digit ADD states $H$ with positive operands summing to 2-9. For the two concatenated operand one-hot matrices $X$ we compute the residual $(I-XX^{+})(H-\bar H)$, average residuals by sum $k$ to get centroids $\mu_k$, and inject $\mu_{\rm target}-\mu_{\rm source}$ into the corresponding word SUB recipient at the same site.

The word format uses two demonstrations. We retain $3\le a\le 9$, $1\le b<a$, $a\ne 2b$, $a-b\in\{2,\ldots,8\}$, giving 25 owners with six other answers each: 150 directed swaps per checkpoint, same design for B and I. Native prefix keys and values stay fixed.

Scoring is the unrestricted argmax against the **spaced** target word, so a steering "win" can be a deliberately wrong arithmetic answer; we keep these counts separate from clean accuracy everywhere.

Let $R$ be 10 digit, 10 spaced and 10 bare number-word head rows, $p$ the orthogonal projection of the edit into their row span and $n$ its complement. Numeric QR (diagonal guard $10^{-9}$) gives rank 30 in 1,536 dimensions for $R$ and rank 60 for the vertically stacked $[R;R\Gamma]$ on both checkpoints, against a full vocabulary head of 151,936 rows.

Raw orthogonality guarantees $Rn=0$ only in exact projection; it need not give $R\Gamma n=0$ or invisibility after the suffix. The pooled energy ratios $\sum\|p\|^2/\sum\|p+n\|^2$ are 0.260033 (B) and 0.256722 (I).

### 2.3 The quantiser

Within each contiguous row group of 128 weights, let $c=(\max w+\min w)/2$, $r=(\max w-\min w)/2$, $\ell=c-\alpha r$, $u=c+\alpha r$, $K=2^b-1$, $s=\max((u-\ell)/K,10^{-30})$ and $\zeta=-\ell/s$. The quantiser is

$$Q_{b,\alpha}(w)=s\left[\operatorname{clip}_{[0,K]}\!\left(\operatorname{round}(w/s+\zeta)\right)-\zeta\right],$$

with a real zero point and nearest rounding, ties to even. For Gate and Value branches $\alpha=1$; only indicated matrices are modified (Gate = `gate_proj`, Value = `up_proj`). In the equal-bit allocation experiment the budget is nominal code bits across the eight equal-size Gate/Value matrices at L24-L27, excluding metadata.

The proposed schedule SURG assigns $(G,V)=(4,2)$ on L24 and L26 and $(2,4)$ on L25 and L27; INV reverses it.

For the final down projection only L27 `down_proj` changes: one common $\alpha$ for each of 70 contiguous 128-column blocks across all 1536 rows, with separate affine scales per row group. Grids are 3L and 2L (3 and 2 bits, $\alpha\in\{0.65,\ldots,1.00\}$ step 0.05, 8 choices) and 2X (2 bits, $\alpha\in\{0.35,\ldots,1.00\}$ step 0.05, 14 choices); no finer spacing or extended 3-bit grid exists.

Five selection rules choose per-block $\alpha$ by minimising a block loss, first minimising grid value wins: RTN fixes $\alpha=1$; FROB minimises Frobenius error; RAW minimises the raw embedding Gram loss; GAIN the gain-weighted Gram loss; ACT the activation-weighted calibration loss (exact forms in §6.2). PPL and KL are evaluated only after assembling all blocks; neither selects the per-block alphas.

Identical bit width and identical vectors of 70 selected scales trigger score reuse, so coincident rows in Table 9 are the same assembled matrix measured once.

Archived verification covers FP32 replay from after L23 and L26 (hidden states and logits, prose and arithmetic) plus a down-only shortcut check against layer replay; it is not an independent full forward comparison for every condition, and we claim no more than that.

## 3. Directional controls: two steering hypotheses

### 3.1 Component sufficiency

The first hypothesis is that both components of the edit, output-aligned and orthogonal, are necessary for the steering effect. At native norm, the full edit wins 30 (B) and 48 (I) of 150 swaps; the original parallel component alone and the original perpendicular component alone win 0 each.

But rescaling the parallel component to the full edit's norm per swap wins 70 (B) and 93 (I), while the perpendicular component rescaled to full norm still wins 0. At matched energy the parallel component alone exceeds the full-edit count. The perpendicular control shows that direction matters at the same norm.

| Input edit (wins out of 150) | B | I |
|--|--:|--:|
| Clean (no edit) | 0 | 0 |
| Full edit | 30 | 48 |
| Original parallel component | 0 | 0 |
| Original perpendicular component | 0 | 0 |
| Parallel rescaled to full norm per swap | 70 | 93 |
| Perpendicular rescaled to full norm per swap | 0 | 0 |
| Parallel plus random perpendicular | 0 | 1 |
| Random parallel plus perpendicular | 0 | 0 |

Table 1. Steering wins by edit composition, separate counts per checkpoint with explicit denominators. Each random control uses one fixed draw.

The parallel component wins increasingly often at the five sampled gains (Table 2), while the perpendicular component produces far fewer wins.

| Gain | 0.5 | 1.0 | 1.5 | 2.0 | 3.0 |
|--|--:|--:|--:|--:|--:|
| Parallel, B | 0 | 0 | 18 | 76 | 127 |
| Parallel, I | 0 | 0 | 29 | 102 | 130 |
| Perpendicular, B | 0 | 0 | 1 | 8 | 29 |
| Perpendicular, I | 0 | 0 | 3 | 14 | 34 |

Table 2. Wins out of 150 at five gain values, per checkpoint and component.

For the target-minus-original-word logit gap $m$, define the input contrast $J=m(p+n)-m(p)-m(n)+m(0)$, also a log-odds contrast at unit temperature. The full-edit run gives $J=+2.818$ (B) and $+3.988$ (I) nats, with per-case signs positive on 149/150 (B) and 150/150 (I) swaps in the swap-level run (means $+2.818160$ and $+3.987947$; the pooled control field agrees to three decimals).

This $J$ is an input-side contrast and differs from the branch-side interaction $X$ of §4.1; we keep them separate. Full and matched-parallel successes overlap in 26 (B) and 44 (I) cases, and four full-only wins in each checkpoint survive that comparison. Whether any component crosses a SiLU knee is not established by these counts, and we do not claim a unique knee anywhere in this paper.

### 3.2 The cross-route confound

A second self-audit tempers the routing story. For each residual input we compute the mean word margin with forced parallel-Gate/perpendicular-Value trajectories minus the mean with perpendicular-Gate/parallel-Value trajectories at L24-L27, and divide the gap on clean residual input by the gap on full input.

The clean fraction is 98.93% (B) and 98.37% (I): the externally supplied branch trajectories themselves carry edit information. This ratio measures a confound in a synthetic intervention; it cannot isolate a natural mediator, and it cannot establish that the perpendicular component crossed a SiLU knee.

### 3.3 Decodability does not imply steerability

ChainSearch [chainsearch2026] fine-tunes a 3-million-parameter transformer on a countdown-style multiset arithmetic task and reports end-of-trace test AUROC ≈ 0.94 for reasoning correctness, with inconsistent improvement under the additive steering they tested. We do not replicate their probe or identify its failure mechanism; a simple logical counterexample suffices.

A downstream decision may ignore a coordinate that copies an already-computed correctness signal: a probe of that coordinate can be perfect while an intervention on the copy leaves the decision unchanged. High decodability plus failed steering is therefore not a paradox and not evidence for any specific circuit; a copied signal is sufficient to produce this pattern.

Appendix B verifies the comparator's exact combinatorial core (reachability, a witness, and a raw construction count) separately from its external AUROC, which we take as reported.

## 4. Four corners and the final Value brake

### 4.1 Four-corner ablation

Holding the input edit fixed, we replace each branch's output at each late layer with clean-trajectory values. Let $M_{gv}$ be the mean final target-word minus source-word logit with clean (0) or live (1) post-SiLU Gate and up-projection Value; all other computation stays live.

Define Gate effects $G_0=M_{10}-M_{00}$, $G_1=M_{11}-M_{01}$, Value effects $V_0=M_{01}-M_{00}$, $V_1=M_{11}-M_{10}$, and interaction $X=M_{11}-M_{10}-M_{01}+M_{00}=G_1-G_0=V_1-V_0$. Table 3 gives all cells at three decimals, computed from unrounded margins.

| Layer | Model | $G_0$ | $G_1$ | $V_0$ | $V_1$ | $X$ |
|--|--|--:|--:|--:|--:|--:|
| L24 | B | +1.772 | +2.143 | −0.286 | +0.085 | +0.371 |
| L24 | I | +2.524 | +2.886 | −0.374 | −0.012 | +0.362 |
| L25 | B | −0.625 | +1.384 | −1.351 | +0.658 | +2.009 |
| L25 | I | −1.161 | +1.495 | −1.782 | +0.875 | +2.656 |
| L26 | B | +1.542 | +2.463 | −0.116 | +0.806 | +0.921 |
| L26 | I | +2.289 | +3.455 | −0.196 | +0.970 | +1.166 |
| L27 | B | −1.239 | +0.623 | −4.120 | −2.259 | +1.861 |
| L27 | I | −0.850 | +1.589 | −4.901 | −2.462 | +2.439 |

Table 3. Four-corner Gate/Value ablation of late SwiGLU blocks, mean final word margin in nats, separate rows per checkpoint.

Three readings matter. At L25 the MLP freeze looks dispensable by win count (28 B and 50 I, versus 30 and 48 live under the edit), yet both isolated restorations reduce the mean margin ($G_0,V_0<0$) while both conditional effects reverse ($G_1,V_1>0$): a positive mean interaction alone does not prove XOR, so we test the ID patterns directly.

Using the four top-ID vectors, opposite diagonals repeat two different IDs for 1/150 B swaps (index 129) and 5/150 I swaps (indices 59, 79, 83, 93, 98), not "1/5 of swaps".

For those labels an additive per-label score would force $d_{00}+d_{11}=d_{01}+d_{10}$; the winning diagonal gives two nonnegative and two nonpositive differences, and under a fixed total priority at least one diagonal must be strict, a contradiction. This rejects an additive score explanation of these ID patterns in ideal arithmetic, without locating the nonlinearity.

At L26, live Value helps when Gate is live ($V_1=+0.806$ B, $+0.970$ I): Value is not universally a brake. At L27, Value strongly brakes in both Gate contexts while Gate flips sign between them; there is no fixed-sign theorem for restoring a gate.

### 4.2 The amplifier and the brake

Freezing the penultimate MLP (L26) alone collapses wins from 30/48 to 1 (B) and 3 (I) out of 150, and cuts the log-odds interaction from $+2.818$ to $+0.771$ (B) and from $+3.988$ to $+1.171$ (I), reductions of 72.6% and 70.6%. These are intervention contrasts: the perturbations remove signal and slope as well as adaptation, and the reductions cannot be summed as percentages of unique mediation.

Freezing the final layer's Value pathway gives 63 (B) and 75 (I) wins; freezing the whole final MLP gives 63 and 78. The ratios to live are 2.100 and 1.5625 for Value, 2.100 and 1.625 for MLP; only B more than doubles. Nothing here implies a quantisation gain: a freeze is not a low-bit approximation, and no precision claim follows from any freeze result in this section.

Restoring live final Value removes 33 (B) and 27 (I) target wins, adds zero in each model, and yields the original spaced word on all 60 losses. These are token IDs, and we hold the claim to what the IDs certify.

Among the lost cases the target has the lower ID in 14 (B) and 7 (I) swaps and the source has the lower ID in 19 (B) and 20 (I); under first-index tie breaking the higher-ID winner must beat the lower-ID rival strictly, but the other endpoint can tie. No per-case strict endpoint margin certificate exists in the interpolation vectors, so we do not claim one.

The actual-head diagnostics show the brake is an active pull-back rather than entropy softening: live minus frozen target logit is −0.866 (B) and −1.340 (I), source logit +1.393 and +1.122, and mean entropy moves 0.793 → 0.596 (B) and 0.511 → 0.474 (I) nats. A changed top ID excludes uniform positive rescaling as the sole operation; the mean entropy decrease need not hold on every loss.

Freezing all late Gates gives 0 and 0 wins versus 35 and 42 when freezing all late Values.

### 4.3 Coordinate freezes

Freezing selected final-Value coordinates to their paired clean values (all Gates live) separates static from per-case rules. The static ranking is descending $|[(\bar E_{\rm word}-\bar E_{\rm digit})W_d]_j|$; the per-case oracle order is ascending $s(g)_j(v_{\rm live}-v_{\rm clean})_j[(E_t-E_s)W_d]_j$, a raw-head label-informed score that omits the final norm and gain.

| Order | $k$ | B hits /150 | I hits /150 |
|--|--:|--:|--:|
| Live | 0 | 30 | 48 |
| Static | 64 | 33 | 51 |
| Random, three fixed seeds | 64 | 30, 30, 30 | 47, 48, 48 |
| Dynamic oracle | 1 | 51 | 71 |
| Dynamic oracle | 4 | 66 | 79 |
| Dynamic oracle | 64 | 74 | 85 |
| Dynamic oracle | 1024 | 84 | 94 |
| All coordinates | 8960 | 63 | 75 |

Table 4. Final-Value coordinate freezes. The static rule gains three wins in each checkpoint and exceeds all three random counts; three draws cannot demonstrate equivalence, so we report the counts as they are. The top-64 rule fails to recover most of the all-freeze change. An oracle subset beating the all-freeze result supports heterogeneous contributions under this intervention; neither distinct helper circuits nor the impossibility of any static sparse set follows, and the oracle ranking is a diagnostic, not a deployable circuit.

### 4.4 Depth check

On the 24-layer same-family Base checkpoint (Q, injection after MLP20) we change the answer alphabet, keeping ADD as donor and SUB as recipient, and count both directions out of 150 each.

| Q intervention | Digit ADD → word SUB | Word ADD → digit SUB |
|--|--:|--:|
| Full edit | 3 | 119 |
| MLP22 frozen | 1 | 104 |
| Value23 frozen | 9 | 127 |

Table 5. Depth-check win counts out of 150 per direction. The forward scores are 1/150 and 9/150; the 104 and 127 belong to the reverse direction and are not forward denominators. On B and I the reverse direction moves from 111 to 122 (B) and 104 to 116 (I) wins out of 150 when the final Value is frozen. With only three forward baseline wins, this is limited same-family support for the motif; across-family and isolated-gate causality remain open.

## 5. Winner intervals under a fixed final Value interpolation

**Theorem 1 (Winner intervals under final Value interpolation).** Work in exact real arithmetic at one token. Fix the final post-attention residual $y\in\mathbb R^d$, the live post-SiLU Gate $s$, the clean and live Value vectors $v_0,v_1$, and the down projection $D$. Let $h_0=y+D(s\odot v_0)$, $u=D(s\odot(v_1-v_0))$, and $h(t)=h_0+tu$ for $t\in[0,1]$. The finite-vocabulary readout is

$$z(t)=E\Gamma h(t)/\rho(t),\qquad \rho(t)=\sqrt{\varepsilon+\|h(t)\|^2/d},\qquad \varepsilon>0,$$

with fixed diagonal gain $\Gamma$, fixed head $E$, and no token-dependent output bias or further logit transformation. Break ties by a fixed total priority order. For any tokens $i,j$,

$$z_i(t)-z_j(t)=\frac{a_{ij}+b_{ij}t}{\sqrt{q+2ct+kt^2}},\quad (a_{ij},b_{ij})=(E_i-E_j)\Gamma[h_0\ \ u],$$

where $E_i$ is row $i$, $q=\varepsilon+\|h_0\|^2/d$, $c=h_0^\top u/d$, and $k=\|u\|^2/d$. For each token the set of parameters selecting it is an interval, possibly empty, a singleton, or all of $[0,1]$, with either endpoint included or excluded as the comparisons require.

*Proof.* Linearity of $D$ with $s$ fixed gives the stated residual for $v(t)=(1-t)v_0+tv_1$. Expanding $\rho^2$ gives the quadratic, which is at least $\varepsilon$ even if the residual vanishes. Subtracting head rows gives the numerator. Token $i$ wins exactly when $a_{ij}+b_{ij}t>0$ for every rival with priority over $i$ and $a_{ij}+b_{ij}t\ge 0$ for every lower-priority rival. Each comparison defines a half-line, the empty set or the whole line; if $b_{ij}=0$ the constant comparison includes the case of a permanent tie. Intersect these convex sets with $[0,1]$. When $u=0$ all logits are constant. Dividing the logits at any $t$ by a common positive temperature, or adding a common scalar, preserves every comparison and tie. □

With zero epsilon one must separately require $h(t)\ne 0$ throughout; a token-dependent post-normalisation bias would add $(b_i-b_j)\rho(t)$ to the sign test; a changing Gate or interpolation upstream of another nonlinear layer is not covered. For a fixed pair with strictly reversed endpoint signs the unique tie is $t_{\ast}=-a_{ij}/b_{ij}\in(0,1)$.

If target wins first and source wins last under fixed priority, their pairwise numerator goes from nonnegative to nonpositive with at least one strict inequality, so the unique tie can also sit at an endpoint. A third token may preempt the pair before that tie, and a target loss to an unspecified rival need not produce a source crossing.

**Endpoint corollary.** Let $A,B'$ be the target-win index sets at $t=0$ and $t=1$, and let $C_{\ast}$ contain swaps losing at both ends to **different** top IDs. A common winner persists by the theorem, including a common non-target winner, so $A\cap B'\subseteq W(t)\subseteq A\cup B'\cup C_{\ast}$ at every $t$. No aggregate monotonicity follows. This proves the count bounds from endpoint IDs without new forwards.

**Cached five-point readout check.** The archived check builds native states, replays clean and edited suffixes, constructs $h_0,u$ once per case and evaluates five final heads at $t\in\{0,0.25,0.5,0.75,1\}$; there is no separate transformer traversal per interpolation point, and the endpoint corollary alone is forward-free. Endpoint token-ID vectors agree elementwise with the archived freeze and full controls.

| Model | $t{=}0$ | $.25$ | $.50$ | $.75$ | $1$ | Shared | Candidates | Pointwise bound | Interior only |
|--|--:|--:|--:|--:|--:|--:|--:|--|--|
| B | 63 | 53 | 46 | 38 | 30 | 30 | 9 | [30, 72] | none sampled |
| I | 75 | 70 | 67 | 58 | 48 | 48 | 10 | [48, 85] | 55 at $.50$ |

Table 6. Five-point Value-interpolation win counts out of 150, with the endpoint-corollary bounds. All shared endpoint wins persist at the three interior points; there are zero shared interior losses and zero win-loss-win sequences.

One Instruct swap (index 55, zero-based owner 51, prompt "seven minus two equals", source five, target three) wins only at the sampled midpoint: its top IDs across the five points are [11627, 11627, 2326, 4236, 4236], nine, nine, **three**, five, five with leading spaces, a sampled target pattern of 00100 inside the ten predicted candidate indices.

No interior-only win falls outside the predicted sets, and no Base case shows one. A single positive sample does not give the interval's exact edges or width. These are observed floating-point grid results, consistent with the exact theorem; they cannot certify every real $t$, and the theorem's tie and arithmetic assumptions are stated separately above.

![Figure 1: With the same steering edit, freezing MLP26 reduces target wins and freezing final Value increases them. All shared endpoint wins persist on the five-point grid. One Instruct case selects the target only at the sampled midpoint. The interval theorem constrains individual winners and permits this pattern.](figures/fig_01.svg)

## 6. Conditional theory for precision allocation

### 6.1 Proposition 1: bit-allocation convexity barrier

**Proposition 1 (Bit-allocation convexity barrier).** Consider two blocks of $N$ scalar weights each and a fixed code budget $2Nb$, ignoring scale and offset overhead. Suppose the errors $e_i$ have mean zero, $\mathbb E[e_1e_2^\top]=0$ and $\mathbb E[e_ie_i^\top]=C_i2^{-2b_i}I_N$, with $C_i>0$ independent of the chosen bit widths. Use a fixed local quadratic loss model with positive semidefinite Hessian $H$, and define $S_i=C_i\operatorname{tr}(H_{ii})/2$. If $b-1,b,b+1$ are admissible, moving from $(b,b)$ to $(b+1,b-1)$ improves expected quadratic loss exactly when $S_1>4S_2$. For $S_1=S_2>0$ the loss ratio is $17/8$. For $C_1=C_2$ the total error variance ratio is also $17/8$.

*Proof.* In the model $L(w+e)-L(w)=g^\top e+e^\top He/2$, the linear term and the cross-block terms vanish in expectation. Taking traces leaves $S_1 2^{-2b_1}+S_2 2^{-2b_2}$. Factoring out $2^{-2b}$, the change is $\tfrac14 S_1+4S_2-(S_1+S_2)=\tfrac34(4S_2-S_1)$. This proves the strict inequality and gives equality at $S_1=4S_2$. For equal positive sensitivities the ratio is $(2^{-2}+2^2)/2=17/8=2.125$. For variance alone replace $S_i$ by $NC_i$. More generally $b_i\mapsto 2^{-2b_i}$ is strictly convex, so equal positive sensitivities give a unique equal-budget minimum at the uniform allocation. □

The assumptions are an explicit model of quantisation damage, and a high-rate variance law is especially uncertain at two bits, with clipping, data-dependent scales and a finite test distribution. If $S_2>0$ the criterion is $S_1/S_2>4$; at $S_2=0$ use the inequality itself; if both vanish there is a tie and no ratio.

A uniform roundoff model with step $\Delta_i=c_i2^{-b_i}$ would give $C_i=c_i^2/12$, but the actual step uses $2^b-1$ and data-dependent extrema, and unequal dynamic ranges affect $C_i$. Equal loss sensitivities alone do not imply equal unweighted variances.

Bias, correlation and higher-order terms can change the comparison; for a genuinely smooth loss the stated expectation describes its quadratic surrogate, with a Taylor remainder outside that model. The proposition says nothing about the discontinuous indicator of a correct argmax.

We also reject a cross-metric threshold test that a previous draft of this study entertained. The measured isolated KL growth from 3 to 2 bits is 5.526798 and 8.504669 on B Gate and Value, 7.072447 and 6.309307 on I; mean absolute arithmetic margin-shift growth is 2.349597, 1.491341, 2.282983 and 1.300939 in that order.

Ratios of those growth factors (2.352232, 5.702699, 3.097898, 4.849811) compare two different metrics, and there is no $17/8$ threshold on that quotient: the barrier compares two allocations under the same loss. The observed isolated Gate/Value KL ratios at 3 and 2 bits are 1.155948 and 0.751198 (B), 0.604498 and 0.677614 (I); they vary with width, so they do not identify a constant $S_G/S_V$.

The measured loss of G4_V2 is consistent with a convex cost of low precision; the study does not identify the cause as a measured 4:1 threshold, and no measured sensitivity establishes why a split lost.

Using isolated 2-bit KL as a sensitivity proxy tests the exchange criterion against the measured allocation orderings. Reading $S_i$ from the isolated 2-bit damage gives $S_G<S_V<4S_G$ on both checkpoints, which the strict convexity of $2^{-2b}$ turns into the predicted allocation order G3_V3 < G2_V4 < G4_V2.

The measured prose KL is 0.045284 < 0.174501 < 0.233961 on B and 0.047536 < 0.141395 < 0.209909 on I, so all six predicted pairwise orderings hold. The exchange threshold of four compares two allocations under one loss. It supplies no bound on the ratio of KL between quantisers.

### 6.2 Proposition 2: final-layer logit metric and gain-weighted Gram surrogate

**Proposition 2 (Final-layer logit metric and gain-weighted Gram form).** Fix the post-attention residual $y$ and the MLP product activation $a$ for each token. Only the last down projection $W$ changes. Let $x=y+Wa$, $e=\Delta W a$, $A=E\Gamma$, $\rho(x)=(\varepsilon+x^\top x/d)^{1/2}$ with $\varepsilon>0$, $z=Ax/\rho(x)$, and $p=\operatorname{softmax}(z)$. The numerator changes by $\Delta n=Ae$. The actual logits change by

$$\delta z=\frac{Ae}{\rho(x+e)}+Ax\left(\frac1{\rho(x+e)}-\frac1{\rho(x)}\right).$$

Set $J_x=\rho(x)^{-1}I-\frac{xx^\top}{d\rho(x)^3}$ and $F_p=\operatorname{diag}(p)-pp^\top$. For a fixed token as $e\to0$,

$$D_{\mathrm{KL}}\bigl(p\Vert\operatorname{softmax}(z+\delta z)\bigr)=\tfrac12 e^\top J_x^\top A^\top F_p A J_x e+O(\|e\|^3).$$

For a fixed perturbation matrix over a finite token population let $\Sigma_a=\mathbb E[aa^\top]$. The unnormalised squared logit-numerator error satisfies exactly

$$\mathbb E\|\Delta n\|_2^2=\operatorname{tr}(\Delta W^\top G_{E\Gamma}\Delta W\Sigma_a),\qquad G_{E\Gamma}=A^\top A=\Gamma E^\top E\Gamma.$$

*Proof.* Subtract the two normalised readouts. Differentiating $x/\rho(x)$ in direction $e$ gives $J_xe$, so $\delta z=AJ_xe+O(\|e\|^2)$. For $\psi(z)=\log\sum_i\exp z_i$, the divergence equals $\psi(z+\delta z)-\psi(z)-p^\top\delta z$. The gradient is $p$ and the Hessian is $F_p$. Taylor expansion cancels the linear term, and substitution gives the claimed remainder since $\varepsilon>0$ and the vocabulary is finite. Finally $\|A\Delta Wa\|^2=a^\top\Delta W^\top A^\top A\Delta Wa$; move $aa^\top$ inside the trace and average. The real diagonal gain is symmetric, giving the stated Gram matrix. □

The activation quantity is a second moment, not a covariance: with $\mu=\mathbb E a$ the true covariance of the numerator change is $A\Delta W(\Sigma_a-\mu\mu^\top)\Delta W^\top A^\top$, and for normalised logits the mean must also be subtracted.

In column-major vectorisation the averaged KL Hessian is $\mathbb E[aa^\top\otimes(J_x^\top A^\top F_pAJ_x)]$, which follows from $e=(a^\top\otimes I_d)\operatorname{vec}(\Delta W)$; the token-dependent metric cannot generally be pulled out.

A constant frozen RMS divisor $\rho_0$ and a Euclidean logit penalty give the trace above divided by $\rho_0^2$; replacing the Fisher by a scalar Euclidean weight is a separate approximation. Even for a uniform teacher $F_p=(I-\mathbf 1\mathbf 1^\top/V)/V$, $F_p$ projects away common shifts, while an uncentred Gram penalty charges those shifts.

Generally $0\preceq F_p\preceq I$ since its quadratic form is a categorical variance, so the Euclidean norm bounds the quadratic form for the same normalised perturbation; it gives no automatic KL ordering of the numerator proxies.

The implemented block objectives, with $B=Q_{b,\alpha}(W_j)-W_j$ and $A_i$ the scalar calibration mean of $a_i^2$ over all unmasked tokens in the four calibration passages (the driver uses the input embedding Gram; tied heads justify the same $E$), are:

$$\begin{aligned}L_{\rm FROB}(B)&=\operatorname{tr}(B^\top B),\\ L_{\rm RAW}(B)&=\operatorname{tr}(B^\top E^\top E B),\\ L_{\rm GAIN}(B)&=\operatorname{tr}(B^\top G_{E\Gamma} B),\\ L_{\rm ACT}(B)&=\operatorname{tr}\!\left(B^\top G_{E\Gamma} B\operatorname{diag}(A_i\!:\!i\in j)\right).\end{aligned}$$

ACT uses the **squared** activation RMS and drops within-block and across-block off-diagonal terms; dropping the across-block terms alone suffices for separability. GAIN assumes an identity second moment. RTN has no minimisation.

None of these procedures optimises true test KL, teacher entropy or observed-token NLL, and the 2-bit results should be read as measurements far outside any guaranteed small-error regime.

On clipping: ignoring the numerical scale floor, reducing $\alpha$ decreases the in-range step $2\alpha r/(2^b-1)$, reducing the high-rate model's in-range rounding variance (approximately step squared over 12), while the squared saturation error beyond the interval is $(|w-c|-\alpha r)_+^2$ per clipped weight; the midpoint need not be zero.

For random errors $e$ and fixed positive semidefinite metric $M$, centring gives the exact identity $\mathbb E[e^\top Me]=\operatorname{tr}(M\operatorname{Cov}e)+(\mathbb E e)^\top M(\mathbb E e)$. Deterministic clipping can introduce systematic error and cross-coordinate dependence, and it need not shrink every logit norm: $\|z+\delta z\|^2-\|z\|^2=2z^\top\delta z+\|\delta z\|^2$ has no forced sign.

We therefore cite the observed mean norm shifts separately rather than deriving them.

### 6.3 The RMSNorm Jacobian as a Woodbury-Tikhonov resolvent

With $\rho=\rho(x)$ and $\varepsilon>0$, applying the Sherman-Morrison identity at $u=v=x/\sqrt{d\varepsilon}$ gives the exact resolvent form

$$J_x=\rho^{-1}\left(I_d+\frac{xx^\top}{d\varepsilon}\right)^{-1}=\rho^{-1}\left(I_d-\frac{xx^\top}{d\rho^2}\right),$$

valid for all $x$ and all $\varepsilon>0$. For $x\ne0$ the tangential eigenvalue is $1/\rho$ with multiplicity $d-1$, and the radial eigenvalue is $\varepsilon/\rho^3$. At $x=0$ all eigenvalues coincide. The determinant is $\varepsilon/\rho^{d+2}$.

The matrix inside the inverse is a rank-one update of the identity for $x\ne0$, as in the Woodbury-Tikhonov construction [interp_companion2026]. The Jacobian itself has full rank at positive epsilon. The learned gain is included in $A$.

Before the gain, $J_x$ attenuates radial amplitude relative to the tangent by $\varepsilon/\rho^2$, giving a squared suppression of $(\varepsilon/\rho^2)^2$. For nonzero $x$ as $\varepsilon\to0$, $J_x$ tends to $\rho^{-1}(I_d-xx^\top/\|x\|^2)$, with $\rho=\|x\|/\sqrt d$. In this limit the Jacobian annihilates the radial direction.

The softmax Fisher retains its geometry. With $u=\sqrt p$ and $p_i>0$, it is the exact congruence

$$F_p=\operatorname{diag}(u)(I_V-uu^\top)\operatorname{diag}(u),\qquad \operatorname{In}(F_p)=(V-1,0,1),$$

where the inertia counts positive, negative and zero eigenvalues. The Hellinger map $p\mapsto 2\sqrt p$ is an isometry onto the positive orthant of the sphere of radius 2, since $\sum_i dp_i^2/p_i=4\sum_i du_i^2$. The Fisher metric on the probability simplex has sectional curvature $1/4$ for $V\ge3$. This describes the distribution manifold. It does not assign a common sensitivity or curvature to the residual directions perpendicular to $x$.

RMSNorm therefore suppresses radial error before the head, while the Fisher continues to measure directional change in the output distribution. For equal-length perturbations the local KL ratio also depends on how the head and Fisher weight each direction. If the tangent induces only a common logit shift, its quadratic KL vanishes and that ratio is undefined.

Replacing the activation second moment $\Sigma_a$ by its diagonal can reverse the full Kronecker risk ranking. An exact rational witness gives diagonal risks 232 and 288 for two perturbations, whose full risks are 400 and 376, respectively.

A Frobenius-optimal clipping scale minimises weight error in its grid, while the KL quadratic form depends on $J_x^\top A^\top F_p A J_x$. Even an exact interior MSE minimum gives no general KL ordering.

For a symbolic counterexample, take two nonzero, Frobenius-orthogonal error matrices $B_0,B_1$ with $B_1a=0$. Suppose $B_0a$ changes the distribution at every positive scale. This holds, for instance, at $x=0$ when $AB_0a$ has unequal entries. Along $B(t)=(1-t)B_0+tB_1$, squared weight error is $(1-t)^2\|B_0\|_F^2+t^2\|B_1\|_F^2$. Its unique minimum lies strictly between the endpoints, where KL is positive. At $t=1$ KL vanishes. This argument compares weight errors in general. The measured reductions by factors of 4.87 and 5.07 in §7.3 concern a particular clipping grid.

The exact NLL identity in §7.4 likewise accounts for the perplexity inversion through the difference between the sample-label logit shift and the teacher-weighted shift. The operator verification contains 345 exact rational checks with zero floating-point operations [quant_pr207]. Together these identities and obstructions motivate the coupled objective in §8.

## 7. The failed prescription: allocation results

All tables in this section report both checkpoints with explicit denominators; comparisons use unrounded values and tables round once for display. Hits are out of 142 throughout.

### 7.1 Isolated branches

| Model | Branch | KL | NLL | PPL | Hits | Margin |
|--|--|--:|--:|--:|--:|--:|
| B | FP32 | 0.000000 | 3.399017 | 29.934664 | 140 | 2.864609 |
| B | G3 | 0.031137 | 3.421583 | 30.617848 | 139 | 2.918222 |
| B | V3 | 0.026936 | 3.429707 | 30.867584 | 139 | 2.915103 |
| B | G2 | 0.172089 | 3.556758 | 35.049378 | 137 | 2.484095 |
| B | V2 | 0.229086 | 3.578602 | 35.823409 | 140 | 3.015759 |
| I | FP32 | 0.000000 | 3.443505 | 31.296459 | 141 | 4.146789 |
| I | G3 | 0.019622 | 3.447255 | 31.414029 | 141 | 4.193209 |
| I | V3 | 0.032460 | 3.473586 | 32.252205 | 140 | 4.060156 |
| I | G2 | 0.138774 | 3.582680 | 35.969822 | 140 | 3.933708 |
| I | V2 | 0.204798 | 3.608237 | 36.900956 | 140 | 3.860751 |

Table 7. Isolated Gate and Value quantisation at L24-L27; the other branch stays at FP32. Hits out of 142.

Only B flips the isolated KL ranking with width: at 3 bits Gate loses to Value on B KL (both 139 hits), while on I Gate wins on KL and by one arithmetic hit; at 2 bits Value incurs higher KL than Gate on both models, but B has the opposite ordering on hits (137 Gate, 140 Value) and margins (2.484095 vs 3.015759), while I ties 140 each and favours Gate on margin.

B at 3 bits also has lower Gate PPL even though Gate KL is higher. All isolated errors are in digit ADD. This is a metric-dependent ranking with partial replication; an across-model double dissociation is unsupported.

### 7.2 Equal-bit allocations

| Model | bpw | Allocation | KL | NLL | PPL | Hits | Margin |
|--|--:|--|--:|--:|--:|--:|--:|
| B | 3.0 | G3_V3 | 0.045284 | 3.430056 | 30.878379 | 136 | 2.993154 |
| B | 3.0 | G4_V2 | 0.233961 | 3.586599 | 36.111069 | 139 | 3.037679 |
| B | 3.0 | G2_V4 | 0.174501 | 3.562379 | 35.246951 | 130 | 2.494766 |
| B | 3.0 | SURG | 0.218051 | 3.618702 | 37.289140 | 138 | 3.046991 |
| B | 3.0 | INV | 0.191754 | 3.528506 | 34.073022 | 139 | 2.645340 |
| B | 4.0 | G4_V4 | 0.009827 | 3.408971 | 30.234127 | 140 | 2.830869 |
| B | 4.0 | G5_V3 | 0.032065 | 3.433733 | 30.992130 | 139 | 2.919905 |
| B | 4.0 | G3_V5 | 0.021776 | 3.408492 | 30.219628 | 139 | 3.009849 |
| I | 3.0 | G3_V3 | 0.047536 | 3.467976 | 32.071756 | 139 | 4.112687 |
| I | 3.0 | G4_V2 | 0.209909 | 3.615225 | 37.159714 | 139 | 3.882593 |
| I | 3.0 | G2_V4 | 0.141395 | 3.592952 | 36.341184 | 136 | 3.796485 |
| I | 3.0 | SURG | 0.189505 | 3.640705 | 38.118697 | 139 | 3.921842 |
| I | 3.0 | INV | 0.158566 | 3.563416 | 35.283526 | 140 | 3.784483 |
| I | 4.0 | G4_V4 | 0.010085 | 3.457655 | 31.742467 | 140 | 4.012655 |
| I | 4.0 | G5_V3 | 0.041795 | 3.479473 | 32.442629 | 140 | 4.058600 |
| I | 4.0 | G3_V5 | 0.019930 | 3.448417 | 31.450563 | 141 | 4.228727 |

Table 8. Gate and Value allocations at L24-L27; the budget covers the two branches only. Hits out of 142.

Uniform allocation minimises prose KL at both budgets on both checkpoints: at 3.0 bpw the increasing KL order is G3_V3, G2_V4, INV, SURG, G4_V2 on both models, and at 4.0 bpw it is G4_V4, G3_V5, G5_V3 on both.

Using the unrounded means, INV beats SURG by 0.026296 (B) and 0.030939 (I) nats KL and by one arithmetic answer on each, and INV also has lower mean margin than SURG on both. G4_V2 versus G3_V3 gains three hits on B and none on I; G2_V4 is worst on hits (130, 136); the worst PPL is SURG's.

At 4.0 bpw G3_V5 has the lowest PPL in both checkpoints, with one fewer B hit but one more I hit than G4_V4. The word panels are perfect throughout this experiment (a ceiling effect that caps what hit counts can show), and only B G2_V4 also loses a digit SUB answer.

A heuristic audit tempers any additivity reading. Writing $K_G(b),K_V(b)$ for isolated KL and $K_{ij}$ for paired KL, $K_{42}/(K_G(3)/4+K_V(2))$ equals 0.987719 (B) and 1.000981 (I), and $K_{24}/(K_G(2)+K_V(3)/4)$ equals 0.975832 (B) and 0.962598 (I); but the implied isolated 4-bit terms are unmeasured, and with two measured terms the analogous $K_{33}/(K_G(3)+K_V(3))$ is only 0.779774 (B) and 0.912717 (I).

Near-one ratios dominated by the 2-bit term cannot validate additivity; the measured paired ratios $K_{42}/K_{33}=5.166492$ (B), $4.415826$ (I) against $K_{24}/K_{33}=3.853456$, $2.974507$ are the comparison we actually trust.

![Figure 2: Uniform allocation minimises measured prose KL at 3 and 4 nominal bits per weight in both checkpoints. The inverse schedule beats the proposed schedule on KL and hit count. The Base arithmetic preference for isolated 2-bit Value becomes a tie on Instruct. The inset shows the separate quadratic error model and its one-bit transfer threshold.](figures/fig_02.svg)

### 7.3 Down-projection grids

| Model | Grid | Rule | Mean $\alpha$ | Floor | KL | NLL | PPL | Hits | Margin |
|--|--|--|--:|--:|--:|--:|--:|--:|--:|
| B | 3L | RTN | 1.000000 | 0 | 0.045774 | 3.403889 | 30.080872 | 139 | 2.975047 |
| B | 3L | FROB | 0.800000 | 0 | 0.033276 | 3.386844 | 29.572466 | 139 | 2.744399 |
| B | 3L | RAW | 0.788571 | 0 | 0.034378 | 3.392076 | 29.727615 | 140 | 2.702408 |
| B | 3L | GAIN | 0.790000 | 0 | 0.037206 | 3.387959 | 29.605466 | 140 | 2.760462 |
| B | 3L | ACT | 0.752857 | 8 | 0.050017 | 3.366580 | 28.979259 | 139 | 2.801638 |
| B | 2L | RTN | 1.000000 | 0 | 0.617648 | 3.792367 | 44.361268 | 116 | 2.191395 |
| B | 2L | FROB | 0.650000 | 70 | 0.152349 | 3.469808 | 32.130571 | 132 | 2.641144 |
| B | 2L | RAW | 0.650000 | 70 | 0.152349 | 3.469808 | 32.130571 | 132 | 2.641144 |
| B | 2L | GAIN | 0.650000 | 70 | 0.152349 | 3.469808 | 32.130571 | 132 | 2.641144 |
| B | 2L | ACT | 0.656429 | 63 | 0.147148 | 3.466899 | 32.037230 | 132 | 2.666602 |
| B | 2X | RTN | 1.000000 | 0 | 0.617648 | 3.792367 | 44.361268 | 116 | 2.191395 |
| B | 2X | FROB | 0.598571 | 0 | 0.126903 | 3.460420 | 31.830354 | 135 | 2.646878 |
| B | 2X | RAW | 0.573571 | 0 | 0.128649 | 3.465768 | 32.001019 | 137 | 2.926930 |
| B | 2X | GAIN | 0.582143 | 0 | 0.139866 | 3.473894 | 32.262143 | 137 | 2.823458 |
| B | 2X | ACT | 0.532143 | 0 | 0.167120 | 3.474131 | 32.269766 | 139 | 3.128315 |
| I | 3L | RTN | 1.000000 | 0 | 0.048614 | 3.446812 | 31.400137 | 140 | 4.158391 |
| I | 3L | FROB | 0.800000 | 0 | 0.035514 | 3.431152 | 30.912228 | 141 | 4.101117 |
| I | 3L | RAW | 0.793571 | 0 | 0.035860 | 3.437261 | 31.101657 | 141 | 3.951898 |
| I | 3L | GAIN | 0.792143 | 0 | 0.038712 | 3.431307 | 30.917029 | 141 | 4.123228 |
| I | 3L | ACT | 0.745714 | 10 | 0.046937 | 3.419032 | 30.539841 | 140 | 4.067071 |
| I | 2L | RTN | 1.000000 | 0 | 0.636181 | 3.842567 | 46.645050 | 133 | 3.096408 |
| I | 2L | FROB | 0.650000 | 70 | 0.149823 | 3.510411 | 33.462025 | 138 | 3.855366 |
| I | 2L | RAW | 0.650000 | 70 | 0.149823 | 3.510411 | 33.462025 | 138 | 3.855366 |
| I | 2L | GAIN | 0.650000 | 70 | 0.149823 | 3.510411 | 33.462025 | 138 | 3.855366 |
| I | 2L | ACT | 0.653571 | 66 | 0.154649 | 3.506457 | 33.329969 | 138 | 3.875586 |
| I | 2X | RTN | 1.000000 | 0 | 0.636181 | 3.842567 | 46.645050 | 133 | 3.096408 |
| I | 2X | FROB | 0.598571 | 0 | 0.139366 | 3.511050 | 33.483421 | 139 | 3.824563 |
| I | 2X | RAW | 0.575714 | 0 | 0.125357 | 3.505959 | 33.313391 | 139 | 3.911861 |
| I | 2X | GAIN | 0.579286 | 0 | 0.147132 | 3.517885 | 33.713066 | 139 | 3.938592 |
| I | 2X | ACT | 0.521429 | 1 | 0.153881 | 3.510092 | 33.451339 | 141 | 4.099474 |

Table 9. L27 down projection. Floor counts blocks choosing the grid minimum out of 70; coincident rows are the same assembled matrix with reused scores. Hits out of 142.

At 3L, FROB gives the lowest KL on both checkpoints with RAW and GAIN behind it; all three, and ACT, reduce PPL relative to FP32 on both, and ACT gives the lowest PPL of these methods while carrying the largest KL among the four optimised objectives on both. ACT's KL exceeds RTN on B and falls below RTN on I, a qualitative divergence between checkpoints.

At 2L, FROB, RAW and GAIN coincide at $\alpha=0.65$ on all 70 blocks of each checkpoint, yielding identical quantiser inputs and reused metrics; ACT pins 63 (B) and 66 (I) blocks. Extending to 2X separates the objectives: pairwise selection disagreements run 17-53 (B) and 15-54 (I) blocks per pair, and I ACT alone selects the new floor once, at zero-based block 2 (columns 256-383).

Among these four objectives the best observed KL shifts to FROB on B (0.126903) and RAW on I (0.125357), different winners by checkpoint, against RTN these are 4.8671× and 5.0750× smaller KL. Compared like with like, FROB's KL falls by 0.025446 (B) and 0.010458 (I) from 2L to 2X while I FROB's PPL rises slightly; ACT's KL rises 0.019972 on B and falls 0.000768 on I, with hits increasing 132 → 139 and 138 → 141.

In Table 9 only I matches its FP32 hit total, and the archive does not establish that the correct cases are identical. Every 2-bit variant in Table 9 has higher PPL than FP32.

![Figure 3: At 2 bits three objectives select the legacy minimum in all 70 blocks of each checkpoint. Extending the grid separates their selections. Among the original four objectives, Frobenius error gives the lowest extended-grid KL on Base and the raw embedding Gram gives the lowest on Instruct. Curves count selected block scales. Dots report the held-out KL of assembled matrices.](figures/fig_03.svg)

### 7.4 Diagnostics: damping without a temperature explanation

| Model | Grid | KL | ΔNLL | PPL | Norm | Entropy | Max $p$ | Agree |
|--|--|--:|--:|--:|--:|--:|--:|--:|
| B | FP32 | 0.000000 | 0.000000 | 29.934664 | 1420.527613 | 2.811810 | 0.400498 | 1.000000 |
| B | 3L | 0.050017 | −0.032437 | 28.979259 | 1343.057998 | 3.015806 | 0.371758 | 0.852480 |
| B | 2L | 0.147148 | 0.067882 | 32.037230 | 1309.734530 | 3.065850 | 0.366296 | 0.758486 |
| B | 2X | 0.167120 | 0.075114 | 32.269766 | 1221.339280 | 3.079611 | 0.366381 | 0.699739 |
| I | FP32 | 0.000000 | 0.000000 | 31.296459 | 1394.739813 | 2.779618 | 0.403391 | 1.000000 |
| I | 3L | 0.046937 | −0.024473 | 30.539841 | 1305.656941 | 3.015012 | 0.372975 | 0.869452 |
| I | 2L | 0.154649 | 0.062952 | 33.329969 | 1281.505653 | 3.113054 | 0.362185 | 0.729765 |
| I | 2X | 0.153881 | 0.066587 | 33.451339 | 1177.683725 | 3.105116 | 0.365120 | 0.710183 |

Table 10. ACT and FP32 on 766 prose positions. Norm is the mean raw logit norm; agreement compares top tokens against FP32.

The 3-bit ACT variant sits below FP32 perplexity on both checkpoints, and the obvious suspect is temperature: scaling logits by a positive factor below one softens nonuniform distributions and can lower sample NLL. The measurements rule an exact temperature-only explanation out.

On 3L ACT the mean raw norm changes by −5.4536% (B) and −6.3871% (I), entropy rises 7.2550% and 8.4686%, and mean max probability falls on both; on 2X ACT the norm changes −14.0221% and −15.5625% with entropy +9.5242% and +11.7102% and positive ΔNLL, and on I the entropy actually falls slightly between 2L and 2X despite further norm shrinkage.

Most decisively, 113/766 (B) and 100/766 (I) prose top IDs change at 3L ACT, computed as $766(1-\text{agreement})$; positive temperature scaling alone would preserve every argmax. A common logit offset changes the raw norm without changing probabilities, so norm shifts alone prove nothing either. For the exact NLL comparison, writing $q=\operatorname{softmax}(z+\delta)$, $p=\operatorname{softmax}(z)$,

$$-\log q_y+\log p_y=\log\sum_i p_i e^{\delta_i}-\delta_y=D_{\mathrm{KL}}(p\Vert q)+p^\top\delta-\delta_y.$$

The per-token observed label and the teacher expectation differ: the sample NLL falls when the average excess shift of the observed logit over the teacher-weighted shift exceeds the average KL. That identity explains how below-FP32 PPL is compatible with positive KL; it does not separate the contributions.

The measurements are consistent with average softening plus directional changes; they do not establish overconfidence, and they do not prove that more shrinkage causes the reversal.

Causal calibration claims would need centred logits, a positive temperature fit on calibration only, a temperature-only FP32 control and a norm-restored ACT variant evaluated on untouched passages, with the residual measured orthogonal to centred FP32 logits; we report the diagnostic without those claims.

![Figure 4: At 3 bits activation-weighted clipping lowers sample perplexity while moving both checkpoints away from their FP32 distributions. Lower mean logit norm and higher entropy accompany the change. At 2 bits both ACT variants exceed FP32 perplexity. Changed top tokens exclude an exact positive temperature rescaling.](figures/fig_04.svg)

## 8. Why the heuristic failed, and the operator that replaces it

The extended grid reveals a metric-dependent optimum (§7.3). Proposition 2 and the resolvent now specify the missing geometry: a weight perturbation is expensive to the extent that its induced activation error survives normalisation and moves probability mass. We test the radial suppression, the tangential risk of the actual quantisation error and clipping with a coupled input-output metric in that order.

### 8.1 Radial suppression and tangential dominance

For 96 held-out positions per checkpoint we measured radial and tangential perturbations of the final pre-RMSNorm stream $x$ at three matched-norm scales and three tangent draws. Across 864 ratios per model the medians are $9.22\times10^{-15}$ (B) and $-1.85\times10^{-14}$ (I). Both magnitudes lie at the float64 noise floor, far below the falsification gate of $0.1$.

The median linearised squared suppression $(\varepsilon/\rho^2)^2$ is $3.01\times10^{-16}$ (B) and $3.83\times10^{-16}$ (I). The data support the predicted near-annihilation at finite epsilon. The negative sign on I reflects numerical error in the estimated KL, and these measurements cannot resolve the predicted coefficient.

At round-to-nearest the radial energy fraction of the actual 2-bit L27 down-projection error is 0.0025 (B) and 0.0022 (I), with RTN KL 0.617648 and 0.636181. Across six common clipping scales the Pearson correlation of held-out KL with tangential Fisher-RMSNorm risk is 0.998 on each checkpoint, versus 0.136 and 0.093 with total output error energy.

Radial Fisher risk stays near zero across the sweep. The association is consistent with the reductions by factors of 4.87 and 5.07 in §7.3. Six common scales cannot establish why particular blockwise selections won. In particular, a clipping scale can reduce readout damage even when its unweighted output error grows.

![Figure 5: Matched-norm radial versus tangential perturbations of the final pre-RMSNorm stream give a KL ratio at the float64 floor (9.22e-15 on B, -1.85e-14 on I) against a predicted (eps/rho^2)^2 of about 3.01e-16 on B (3.83e-16 on I) and a falsification gate of 0.1. The actual 2-bit L27 down-projection error carries only 0.25% (B) and 0.22% (I) radial energy, so 99.75% and 99.78% of its energy is tangential.](figures/fig_05_radial_vs_tangential.svg)

### 8.2 Coupled tangential-Kronecker clipping (TANG_KRON)

We approximated the token-averaged KL Hessian using the full uncentred second moment $\Sigma_{a,j}$ of the input to each 128-column block $j$, and the mean diagonal of the output Fisher-RMSNorm metric as row weights $w$. For block error $B_j$, TANG_KRON minimises

$$L_{\rm TANG\_KRON}(B_j)=\operatorname{tr}(B_j^\top\operatorname{diag}(w)B_j\Sigma_{a,j}),\qquad w=\mathbb E_{\rm cal}\operatorname{diag}(J_x^\top A^\top F_p A J_x).$$

This retains within-block cross-column terms and readout sensitivity while approximating the output metric by its diagonal and dropping cross-block terms and token-wise dependence. We use the same 70 blocks and 2-bit grid from 0.35 to 1.00. The 173 valid calibration tokens per checkpoint determine all the statistics and scales.

Scoring uses held-out prose and arithmetic with the standard model and simulated dequantised weights, requiring no custom loader.

| Objective | B KL | I KL | B arith /142 | I arith /142 |
|--|--:|--:|--:|--:|
| FP32 (reference) | 0.000000 | 0.000000 | 140 | 141 |
| RTN ($\alpha=1$) | 0.617648 | 0.636181 | 116 | 133 |
| FROB_MSE (RAW in §8) | 0.126903 | 0.139366 | 135 | 139 |
| ACT_DIAG | 0.123329 | 0.125367 | 138 | 140 |
| KRON_SIGMA | 0.128243 | 0.130359 | 138 | 140 |
| SHUFFLED_SIGMA (null 1) | 0.122603 | 0.136302 | 137 | 139 |
| SHUFFLED_SIGMA (null 2) | 0.148661 | 0.148863 | 138 | 139 |
| SHUFFLED_SIGMA (null 3) | 0.122522 | 0.132601 | 137 | 139 |
| **TANG_KRON** | **0.116443** | **0.118210** | **140** | **141** |

Table 11. Held-out 2-bit L27 down-projection KL and correct-count results. The §8 implementation calls FROB_MSE “RAW” (relative KL difference 0). In Table 9 RAW instead uses the embedding Gram. ACT_DIAG also differs from ACT in Table 9. ACT_DIAG uses the diagonal input second moment and KRON_SIGMA the full within-block second moment, both with unit output-row weights. Each SHUFFLED_SIGMA null applies a joint row/column permutation to that second moment, preserving eigenvalues, with unit output-row weights.

TANG_KRON gives KL 0.116443 (B) and 0.118210 (I), reductions of 5.58% and 5.71% from ACT_DIAG and factors of 5.30 and 5.38 from RTN. It passes the improvement gate of 3% over the best existing objective, set before scoring these objectives but without preregistration, and beats all three shuffled nulls on both checkpoints.

TANG_KRON recovers the exact FP32 arithmetic totals, 140/142 (B) and 141/142 (I), at 2 bits. KRON_SIGMA alone gives worse KL than ACT_DIAG on both models. The comparison favours the combined objective on these panels. A Fisher-weighted diagonal-input control would isolate the benefit of retaining within-block correlations at fixed row weights. A Fisher-weighted shuffled control would be needed to isolate the effect of column alignment from the effect of output-row weighting.

![Figure 6: Held-out 2-bit L27 down-projection KL and exact arithmetic for RTN, RAW, ACT_DIAG, KRON_SIGMA, the three shuffled-second-moment nulls, and TANG_KRON. TANG_KRON gives the lowest KL on both checkpoints (0.116443 on B, 0.118210 on I) and matches the FP32 arithmetic totals (140/142 on B, 141/142 on I) at 2 bits, beating all three shuffled controls.](figures/fig_06_tang_kron_benchmark.svg)

## 9. Architectural transfer and scope limits

At revision 4ea6b93 of modded-nanogpt [modded_nanogpt_2024], consider an intervention that makes the input to the final RMSNorm affine in the interpolation parameter. This holds for a linear mixture of fixed residual sources with one varying coefficient and all other gates fixed. Theorem 1 applies with the same fixed head and priority rule. Changing a value embedding earlier in the network need not produce such a path.

The evaluation readout applies the same strictly increasing sigmoid softcap to each logit. In exact arithmetic this preserves pairwise order, ties and their locations. The transformed logit differences generally lose the affine-over-root form. Rounding can introduce ties, and recomputing state-dependent MUDD residual mixing coefficients can break affinity before the readout.

The separate speedrun verifier [train_pr6] runs four operator checks. Its readout check uses rational arithmetic for the denominator identity, tie points and sampled winner sets, and floating point for a derivative check. These examples illustrate the theorem. They do not establish interval behaviour along a training trajectory.

The Jacobian of elementwise squared ReLU is diagonal and positive semidefinite. Unlike SiLU, it has no negative slope, though the surrounding projections can still reverse a direction. Tail comparisons depend on the product distribution. FP8 with delayed maximum tracking uses a past scale, whereas a split bfloat16 update retains low bits. A bounded PIWL rounding residual alone cannot reconstruct discarded information.

ANVIL's six successive polynomial maps preserve null directions in the idealised spectral calculation. They act on a gradient Gram matrix, which gives no guarantee about the readout metric. Separately, a degree-6 polynomial can match a positive-regularisation Tikhonov resolvent at most at seven distinct spectral points. Multiplying the difference by the linear denominator gives a nonzero polynomial of degree at most seven. The six maps need not compose to a degree-6 polynomial.

Prime Intellect reports 153 runs across 18 models in its optimiser study [primeintellect2026]. The separate Epoch AI series records a drop from 2,700 s to 39.9 s (67.7×) [EpochAiImpactsNanogptSpeedrunRecordTime2026]. Neither series measures the effect of the interventions proposed here.

## 10. Practical Utility, Concrete Unlocks, and Estimated Scenario Gains

### 10.1 Low-bit inference on memory-limited devices

For an edge deployment, separate the choice of codes from the cost of storing and running them. In §8 we changed only the last down projection. We scored dequantised floats on CPU with the standard loader. Neither packed weights nor a custom kernel ran in this experiment, so it provides no estimate of loader overhead, peak memory or throughput.

At a fixed 2-bit width the clipping rule changes which values the codes represent. TANG_KRON gave the lowest prose KL in Table 11 and matched the FP32 arithmetic totals. Equal totals do not establish identical answers. A device comparison needs the same packing format and runtime for each clipping rule, with scales, offsets and peak working memory counted separately.

### 10.2 Steering and cross-model probes

Freezing final Value multiplied steering wins by 2.100 and 1.5625. Restoring it reversed 33 and 27 target wins. These interventions test a branch in a specific context. The copied-signal example in §3.3 shows why even perfect decoding can fail to predict intervention effects. That counterexample does not depend on RMSNorm.

For an edit immediately before the final RMSNorm, decompose it relative to the current nonzero state. The radial amplitude relative to an equal-length tangent is $\varepsilon/\rho^2$ before gain. Its square describes local energy attenuation. The head and Fisher still determine which directions change probabilities. In §8.1 the median radial-to-tangential KL ratios lie at the float64 noise floor. The negative estimate on I is numerical error.

An earlier patch can change direction before reaching the readout. A cross-model swap such as Plato's Key [platoskey2026] also depends on the mapping between models and the recipient's subsequent layers. A test of readout sensitivity must follow the edit to the recipient's final state. The similarity changes in Appendix A alone cannot establish that a donor state will work.

### 10.3 NanoGPT diagnostics

At a frozen checkpoint, interpolate a final residual contribution with all mixing coefficients fixed. A token that wins at both endpoints must win throughout under Theorem 1. A loss inside that interval calls for checking the actual residual path, priority rule and numerical precision. Repeating with the gates live tests whether the constrained path describes the intervention of interest.

Varying epsilon changes the local radial factor for a fixed nonzero state. Weight decay on a projection can also rotate the residual because other terms contribute to it. We have no evidence that varying either parameter improves training stability or time to target.

### 10.4 Choosing an allocation and testing it

Under Proposition 1, moving one bit from block 2 to block 1 improves the quadratic objective exactly when $S_1>4S_2$. The isolated 2-bit KL proxies satisfy $S_G<S_V<4S_G$ and correctly order all six pairwise comparisons among the three branch-wide allocations in §6.1. They do not identify constant sensitivities or rank the alternating schedules by themselves.

For a new model, compare uniform allocation with both exchange directions at the same budget. For clipping, compare the coupled rule with a diagonal input baseline using identical output weights. Freeze the choices before evaluation. Resample paired passages for prose, operand pairs across both formats for arithmetic and owners for steering. The comparisons here remain exploratory because method selection and evaluation shared panels.

### 10.5 Measured results and modelled scenarios

Table 12 gives B then I wherever two values appear. Only the first two rows project numerical gains. The remaining rows propose tests without assigning an expected effect size.

| Decision | Evidence in this study | Modelled scenario or hypothesis and falsifiable test |
|--|--|--|
| Pack the final down projection | Simulated 2-bit KL was 0.116443 and 0.118210, down 5.58% and 5.71% from ACT_DIAG. Arithmetic matched FP32 at 140/142 and 141/142. | **Modelled estimate.** With contiguous codes and no metadata or padding, 128 FP16 weights take 128 × 16 / 8 = 256 bytes. At 2 bits they take 128 × 2 / 8 = 32 bytes, an 8-fold payload ratio for this tensor alone. Pack and reload it, count code bytes separately and check the decoded weights and KL against the simulation. |
| Choose between SURG and uniform | Among tested schedules, uniform had the lowest KL at 3 and 4 bpw. At 3 bpw INV beat SURG by 0.026296 and 0.030939 nats using unrounded means. | **Modelled estimate.** If Table 8 means recur on fresh prose, switching all eight matrices together at 3 bpw saves 0.218051 − 0.045284 = 0.172767 and 0.189505 − 0.047536 = 0.141969 nats per token from displayed values. Repeat both schedules on new passages and compare paired pooled KL differences with these projections. |
| Rank final-state patches | Across six clipping scales, tangential risk correlated with KL at 0.998 on each checkpoint, versus 0.136 and 0.093 for total error energy. | **Untested hypothesis.** If local risk ranks small final-state edits, it should outperform raw norm at predicting KL. On unseen prompts compare both rankings by Spearman correlation with measured patch KL. |
| Diagnose a NanoGPT readout | Theorem 1 bounds winners for affine paths. The speedrun verifier checked synthetic examples. | **Untested hypothesis.** Live gates may break endpoint persistence. At a fixed checkpoint compare frozen and live gates for the same input edits. Count interior losses of shared endpoint winners and recheck any loss at higher precision. |
| Compare model pairs | With framed inputs the mean MLP changes were +0.003310 in centred CKA and −0.004406 in mKNN@5, with consistent signs in 7/7 pairs. | **Untested hypothesis.** If local readout risk predicts substitution effects, it should rank small mapped edits better than raw length. Fix the donor maps, then compare rank correlations with recipient KL on new inputs for the seven pairs. |

Table 12. The numerical scenarios concern one tensor's code payload and one joint allocation decision. The proposed tests for patches, training checkpoints and model pairs have no measured gain here.

## 11. Scope, limitations and open problems

| Status | Permissible scope |
|--|--|
| Exact under explicit assumptions | Winner intervals and their count bounds (Theorem 1); the product-rule and Hessian identities of Appendix A; the finite enumeration of Appendix B; the quadratic allocation comparison (Proposition 1); the normalised differential, the numerator trace identity, and the resolvent and Fisher congruence forms (Proposition 2 and §6.3). |
| Observed intervention contrasts | Changes of top IDs, margins and distributions after specified clean replacements, finite deletions and simulated weight changes on the specified checkpoints and panels. No attribution to unique neurons or a single natural route. |
| Descriptive or external | Cross-checkpoint geometry, sensitivity proxies, degree of softening, the ChainSearch AUROC (as reported), the speedrun frontier, and engineering precedents. |
| Unresolved | New data, other seeds and training lineages, other 0.5B variants, 7B-70B+ transfer, non-Qwen circuits, non-SwiGLU networks, learned sparse policies, calibrated generalisation, packed costs and GPU fused-kernel throughput, multi-layer or multi-tensor TANG_KRON evaluation. |

The sample units limit what the counts can mean. The 150 swaps are 25 owners × six answers, not 150 independent prompts; the 142 arithmetic queries are 71 pairs in two formats, not 142 independent problems; the 766 prose positions are pooled tokens from 12 passages, not 766 independent documents.

Three deterministic replays of the full suite produced byte-identical artifacts, which establishes determinism in this setup but supplies no independent samples, random seeds, confidence intervals, device portability or speedup estimate. No paired significance claim for quantisation can be recovered from marginal hit totals and pooled KL alone.

For later inference we would retain per-query correctness, per-passage loss sums and lengths, and per-case endpoint gaps, and resample paired by owner for steering, by operand/problem across formats for arithmetic, and by passage for prose, recomputing the pooled ratio and PPL within each resample.

Method choice and evaluation shared the same panels here, so all comparative language is exploratory; the observed minimum among several methods is not an unbiased estimate of future advantage, and fresh holdouts are required before any comparative generalisation. Ceiling effects bind throughout: the word panels are perfect in the allocation experiment, which caps what hit counts can show.

A comparator fork implementing symmetric GPTQ with an 11-point scale search exists [lxe_hyperqwen2026]. It remains unevaluated in this study.

Open problems: (1) whether a single code-invariant abstract magnitude mediates ordinary arithmetic, or the late steering effects are code-specific readouts of a shared latent; (2) whether the final-Value brake is purely sparse or purely distributed, and whether any fixed suppressor set is deployable; (3) whether any of the circuit findings transfer to other SwiGLU families and pretraining lineages; (4) whether the coupled tangential-Kronecker objective replicates on other layers, bit widths and held-out tasks at matched compute, memory and quality budgets; (5) whether the $2^{-2b}$ convexity model can be promoted from a conditional proposition to a tested law with measured sensitivities; and (6) whether the full output-metric coupling (not only its diagonal) can be evaluated end to end.

## 12. Conclusion

Restoring the final Value pathway returns every lost target win to the source answer in these trials (33 on B, 27 on I). The winner-interval theorem determines the admissible interpolation patterns. Yet the equal-budget experiment favours uniform Gate/Value precision and the proposed protection schedule loses to its inverse.

An intervention on the signal therefore supplies insufficient information about the effect of perturbing its weights.

At a nonzero state, the RMSNorm Jacobian suppresses the radial direction completely in the zero-epsilon limit. The probability simplex retains Fisher curvature 1/4. At finite epsilon the live KL ratios sit at the numerical floor and round-to-nearest error is predominantly tangential.

A diagonal input approximation can reverse Kronecker risk rankings, and an exact MSE optimum supplies no general ordering of output KL.

The coupled TANG_KRON objective follows from these observations. At 2 bits on the final down projection it gives KL 0.116443 and 0.118210, reductions of 5.58% and 5.71% against ACT_DIAG and factors of 5.30 and 5.38 against RTN. It beats all three shuffled controls and matches FP32 arithmetic totals of 140/142 and 141/142, using the standard loader.

For modded-nanogpt, the interval proof requires an affine path at the final normalisation. Whether readout sensitivity predicts the effects of earlier interventions or helps choose clipping scales across layers remains open.

## Appendix A. Exploratory fingerprinting and feedback controls

These controls are exploratory and descriptive; they motivated the main experiments but are not load-bearing for the headline claim.

**Panels and stimuli.** 64 strings (16 integers (0-9, 10, 13, 17, 42, 100, 256), 10 true and 6 false formulae, 20 putatively monosemous nouns and 12 polysemous controls) tested bare and in an `Input: ` frame, which differ in position and tokenisation. Five checkpoints in three lineage groups: Q = Qwen2.5-0.5B Base (24 layers), B and I as in §2, S = SmolLM2-360M, H = Hone-0-v2-600Cell-Muon-125M.

The seven cross-family pairs are QS, QH, BS, BH, IS, IH and SH. There is no 0.5B Instruct intervention or quantisation result in this study.

**Global versus local change.** On the framed inputs we match depths within each pair and weight the seven pairs equally. The MLP pass raises mean centred CKA by +0.003310 (7/7 pairs positive) and lowers mean mKNN@5 by −0.004406 (7/7 negative), where centred CKA is the Frobenius inner product of the two centred Gram matrices divided by their Frobenius norms, and mKNN@5 averages over items the size of the intersection of the two cosine-neighbour sets divided by five, excluding self, with stable tie ordering.

Removing the 16 leading uncentred singular directions separately at each stage gives a mean CKA change of −0.001448 on framed inputs, with only 4/7 negative. On bare inputs without removal, the mean CKA change is −0.000166. Both signs describe changes across the MLP.

**Digit geometry.** For ten single-token digit targets with shared framing text and distinct digit characters (45 dependent dyads), the middle-layer native Spearman correlation of squared Euclidean distance with $|\log(1+i)-\log(1+j)|$ (log1p, since ordinary log is undefined at zero) is 0.9063-0.9374 over 15/15 model-frame cells.

All upper-tail exceedance counts are zero in 500 item permutations (seed 2100901), so each upper-tail Monte Carlo p is 1/501, two-sided 2/501, unadjusted; these are discrete per-cell p-values with no independent-dyad, independent-cell or multiplicity claim. A separate static comparison, three-PC Procrustes $R^2$ at embedding lookup, spans 0.813-0.989 in each framed set (upper-tail 1/501; bare spans 0.4119-0.9887).

That is a different statistic on a different frame set: it establishes shared geometry before attention for these inputs, without establishing a causal magnitude code.

**Gain and feedback.** For a fresh write $a\ne0$ and feed-forward map $F$ including the second normalisation, define the directional gain $g=a^\top[F(x+a)-F(x)]/\|a\|^2$. On Q the mean gain is −0.402749 with $g<0$ on 3,572/3,584 token-call observations (16 prompts × 14 scored positions × Q layers 4-19, excluding position zero).

For one consistent mask the mean cosine is +0.053168 without the write and −0.152645 with it. With the divisor frozen at $x$, frozen/native gain ratios are 97.4453% (Q), 95.3014% (S) and 130.9223% (H); the denominator is frozen, and a finite difference contains higher-order effects.

Ratios of signed mean directional gains (Jacobian-based) are 94.5552%, 85.9240% and 79.5318% across 3,584, 4,928 and 1,920 observations respectively. These are ratios of signed means, neither shares of a matrix norm nor universal causal shares.

With $u=\Gamma_2 x/r(x)$, $\dot u=\Gamma_2 a/r(x)$ for the frozen divisor, $g_0=W_gu$, $v=W_uu$, $s=\mathrm{SiLU}$, the branch derivative is $W_d\{\operatorname{diag}(s(g_0))W_u+\operatorname{diag}(v\odot s'(g_0))W_g\}\dot u$, and for the live normalisation the input derivative also has a radial term.

Deleting only the negative projection along the write (the live edit removes $\min(g,0)a$ at middle calls after position zero) costs a mean predictive KL 1.81-3.17 times the matched-control KL (ratios 1.994748, 1.807346, 3.169482 for Q, S, H; the matched draw is norm-matched and orthogonal to $a,x$). Predictive KL measures a distribution change without assigning a benefit.

**Deletion scope.** The successful all-layer live deletion acts at positions 0-3 inclusive, covering the two operands and intervening formatting/operator tokens, not the operands alone. Q digit SUB excludes $a=2b$ and has 32 prompts; all twelve native errors predict token 16 ("1").

| Checkpoint and digit panel | Native | Positions 0-3 | Operands 0 and 3 only | Value term | Gate term |
|--|--:|--:|--:|--:|--:|
| Q SUB, 32 prompts | 20 | 27 | 17 | 27 | 21 |
| B ADD, 36 prompts | 34 | 21 | 21 | 25 | 31 |
| I ADD, 36 prompts | 35 | 26 | 29 | 30 | 34 |

Table 13. Correct counts under negative-feedback deletion, with explicit panels and denominators. Q shows seven gains and zero losses, the same seven fixes with the Value term and only one with Gate; B and I both lose ADD accuracy under the broader deletion, and their filtered digit SUB scores remain 32/32 after it. Comparing a SUB result at one size to ADD at another confounds task with checkpoint, and this is insufficient evidence for a Base-Instruct sign inversion. For one neuron with $f(g,v)=s(g)v$ the preactivation Hessian is $\begin{smallmatrix}vs''(g)&s'(g)\\s'(g)&0\end{smallmatrix}$, so $f_{vv}=0$, $f_{gv}=s'(g)$ and $\det H_f=-s'(g)^2\le0$, with equality when $s'(g)=0$; for SiLU, $s''(g)=\sigma(g)(1-\sigma(g))(2-g\tanh(g/2))$ varies in sign. At one neuron this yields neither a sign theorem after projection nor a necessary gate mechanism in the network.

## Appendix B. Exact enumeration for the external comparator

The ChainSearch countdown core can be checked exactly, separately from its reported AUROC. Start at $[3,6,10,10,50,75]$ with target 425. The move $6+75=81$ gives $[3,10,10,50,81]$; the exhaustive DFS **from that dead state** visits 2,459 sorted multiset states including the root, without BACK.

It checks membership at every node, permits unused inputs, considers all index pairs, addition, multiplication, positive difference and either exact positive integer quotient; each move reduces cardinality, so induction on size proves completeness. Alternatively $10\cdot50=500$ **from the initial state** gives $[3,6,10,75,500]$, from which only $500-75=425$ is required.

The six-leaf ordered, labelled, full binary syntactic count is $6!\,C_5\,4^5=720\cdot42\cdot1024=30{,}965{,}760$ before legality, early stopping or deduplication. Neither this count nor the DFS certifies any trained-model result; the enumeration is exact, the AUROC is external and as reported.

## Data availability

Artifacts and code live at https://github.com/Moissanite-Labs/interp and https://github.com/Moissanite-Labs/quant. Three independent replays of the complete two-checkpoint suite produced byte-identical result files (complete-suite SHA-256 `9bc77e74fc7668d6f090045d626a2dc950f50b42dc677b651e1ff51b450cc41c`), covering the recorded interpreter modes; this establishes deterministic agreement in this setup and nothing more.

Section 2 identifies the two main checkpoint revisions and describes the evaluation panels.

## References

- [chainsearch2026] M. S. Nwadike, Z. M. K. Zuhri, A. Mekky, R. Genadi, A. Nurgazy, A. F. Aji, Z. Iklassov, K. Inui. *ChainSearch: A Synthetic Task for Chain-of-Thought and a Study on Reasoning Correctness Directions.* arXiv:2610.25464v2, 2026. https://arxiv.org/abs/2610.25464v2
- [platonicrep2024] M. Huh, B. Cheung, T. Wang, P. Isola. *Position: The Platonic Representation Hypothesis.* ICML 2024, PMLR 235, 20617-20642. arXiv:2405.07987. https://proceedings.mlr.press/v235/huh24a.html
- [jepa_prh2026] R. Balestriero, Y. LeCun. *Proving and Improving the Platonic Representation Hypothesis with JEPAs.* arXiv:2610.39302v1, 2026. https://arxiv.org/abs/2610.39302
- [platoskey2026] V. Cheng, J. Liu, S. Sul, Y. Baig, M. Yau, C. Ré. *Plato's Key.* Stanford Hazy Research, 25 November 2026. https://hazyresearch.stanford.edu/blog/2026-11-25-platos-key
- [muat2026] M. Powers. *Weight-Space Learning for Interpretability.* 2026. https://github.com/maximus-powers/muat
- [frantar2022gptq] E. Frantar, S. Ashkboos, T. Hoefler, D. Alistarh. *GPTQ: Accurate Post-Training Quantization for Generative Pre-trained Transformers.* arXiv:2210.17323, 2022. https://arxiv.org/abs/2210.17323
- [qwen25family2024] Qwen Team. *Qwen2.5: A Party of Foundation Models!* September 2024. https://qwenlm.github.io/blog/qwen2.5/
- [lxe_qfnx2026] lxe. *qfnx.* Software, revision 9fdac81974b89a1cef5835ad36b4503e70e96eb9, 2026. https://github.com/lxe/qfnx
- [lxe_q4x2026] lxe. *q4x.* Software, revision 607d18b0060dc4b52d44493d9d4a6422d86bf1e7, 2026. https://github.com/lxe/q4x
- [lxe_inference_opt2026] lxe. *Inference Techniques.* 2026. https://github.com/lxe/inference-optimization
- [lxe_hyperqwen2026] lxe. *HyperQwen.* Software fork, revision 07443a8d869705ddfe8651829d90eb19ba849350, 2026. https://github.com/lxe/HyperQwen
- [modded_nanogpt_2024] K. Jordan, J. Bernstein, B. Rappazzo, fernbear.bsky.social, V. Boza, J. You, F. Cesista, B. Koszarsky, Grad62304977. *modded-nanogpt: Speedrunning the NanoGPT baseline.* 2024. https://github.com/KellerJordan/modded-nanogpt
- [EpochAiImpactsNanogptSpeedrunRecordTime2026] Epoch AI. *AI impacts observatory: NanoGPT speedrun record training time.* October 2026. Data from modded-nanogpt, processed by Epoch AI. https://epoch.ai/data/nanogpt-speedrun-record-time
- [interp_companion2026] A. Arifuddin. *Sleep-Derived Consolidation Operators for Neural Networks: From Synaptic Homeostasis and REM Unlearning to Woodbury-Tikhonov Spectral Filtering.* Moissanite Labs companion report, 2026. https://www.alphaxiv.org/abs/2612.sleep-consolidation-woodbury-tikhonov-filtering
- [shazeer2020glu] N. Shazeer. *GLU Variants Improve Transformer.* arXiv:2002.05202, 2020. https://arxiv.org/abs/2002.05202
- [amari_nagaoka2000] S. Amari, H. Nagaoka. *Methods of Information Geometry.* American Mathematical Society, 2000.
- [sherman_morrison1950] J. Sherman, W. J. Morrison. *Adjustment of an Inverse Matrix Corresponding to a Change in One Element of a Given Matrix.* The Annals of Mathematical Statistics 21(1), 124-127, 1950.
- [woodbury1950] M. A. Woodbury. *Inverting Modified Matrices.* Memorandum Report 42, Statistical Research Group, Princeton University, 1950.
- [tikhonov1963] A. N. Tikhonov. *Solution of Incorrectly Formulated Problems and the Regularization Method.* Soviet Mathematics Doklady 4, 1035-1038, 1963.
- [train_pr6] ahrazzle. *research: NanoGPT speedrun operator map and exact CPU verifier.* Pull request, Moissanite-Labs/train#6, revision daba545060cc2c75cdbdf47fb89c748b0d9aad98, 2026. https://github.com/Moissanite-Labs/train/pull/6
- [quant_pr207] ahrazzle. *Add tangential-Kronecker RMSNorm clipping study: full-Sigma_a x tangential-Fisher 2-bit L27 W_down clipping.* Pull request, Moissanite-Labs/quant#207, revision 698cb122a8400b47b7defcf0214982a75273b21b, 2026. https://github.com/Moissanite-Labs/quant/pull/207
- [primeintellect2026] Prime Intellect. *NanoGPT Speedrun Frontier.* 2026. 153 runs across 18 models. https://www.primeintellect.ai/research/nanogpt-speedrun
