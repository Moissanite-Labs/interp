# W17-C · What moves a spoken answer across the decision boundary?

[Certificate ledger](SOP27_WHY_PEEL_W17C_E1_E3_BEDROCK.md) · [Receipt](RECEIPT_W17C_DEEP_PEEL_E1_E3.md) · [Complete numerical audit](w17c_peel8_deep_theory/analysis.json) · [Symbolic checks](w17c_peel8_deep_theory/verification.json)

**The strongest evidence for a brake is the identity of the winner that replaces the target.** With the full edit held fixed, restoring live Value 27 costs 33 target wins in Base and 27 in Instruct. **All 60 transitions return to the original spoken answer.** Live Value adds no target wins. Earlier, at layer 26, live Value helps the target on average when Gate is live. Gate itself changes sign at layers 25 and 27 depending on which Value it multiplies. The data support a conditional division of labor.

The strongest evidence for a directional bridge is a pair of interventions of equal length. One wins 70/93 times and the other never wins. The claim that the two interventions reach the same hidden switch remains untested. There is also a surprise in the synthetic routing test. **98.93% / 98.37% of its final mean route gap already exists with clean residual input**, because the forced branch trajectories themselves carry information about the edit.

## 1 · Evidence and coordinates

B/I always pairs Qwen2.5 1.5B Base and Instruct. Each contributes **150 directed swaps on 25 prompts**, six targets per prompt. Donors are operand-residualized digit ADD centroids. Recipients are spoken SUB prompts with native prefix keys and values. Only the final token is edited after MLP23. The desired swap target is deliberately different from the correct arithmetic answer. A “win” means its spaced word wins the unrestricted vocabulary. The source word is the correct SUB answer, despite the field name `orig_add`.

[W14-A](SOP27_WHY_PEEL_W14A_UNEMBED_SCALPEL_AND_Q_INVERSION.md#which-unembedding-rows) and the [W16-A source](scripts/probe_w16a_superadditive_synergy_peel8.py#L62) settle the geometry. Let $R$ comprise 10 digit, 10 spaced-word and 10 bare-word head rows. $U=\mathrm{row}(R)$ has **rank 30 in 1,536 dimensions**. Rank 20 belongs to the word subset. Width 896 belongs to the separate 24-layer Q checkpoint. Let $P$ be the orthogonal projector onto $U$, $p=P\Delta$, $n=(I-P)\Delta$. The W16-A code checks $\|Rn\|_\infty<10^{-10}$ before the FP32 injection. This says nothing about every vocabulary row or even $R\Gamma n$ with the learned diagonal RMS gain $\Gamma$. Raw plus gain-weighted rows have joint rank 60.

For a scalar or vector observable $F$, write

$$\mathcal I[F]=F(h+p+n)-F(h+p)-F(h+n)+F(h).$$

For the word margin, $F=\ell_t-\ell_s=\log(P_t/P_s)$ in nats. The second margin called `digit` uses **target word minus source digit**. A digit hijack instead tests target digit as top ID. No such hijack occurs anywhere in the 114 controls per checkpoint. All tabular decimals below are rounded. Exact input decimal strings, both checkpoints' hashes, top IDs, row map, all 23 four-corner systems per checkpoint and the 26 complete spectra live in `analysis.json → exact_source`. Arithmetic on recorded decimals is exact over $\mathbb Q$. The underlying FP32 forwards and numerical SVDs retain their original precision.

### E1 · Direction, gain and individual cases

| Input | Wins B/I | Mean word margin B/I |
|---|---:|---:|
| Clean | 0/0 | −9.1590 / −10.5792 |
| $p$ | 0/0 | −6.4706 / −7.0522 |
| $n$ | 0/0 | −8.2443 / −9.3319 |
| $p+n$ | 30/48 | −2.7378 / −1.8169 |
| $p$ matched to full norm | 70/93 | +0.3673 / +1.9321 |
| $n$ matched to full norm | 0/0 | −7.9595 / −8.9296 |
| $p$ plus matched random complement | 0/1 | −6.296 / −6.671 |
| Matched random parallel plus $n$ | 0/0 | −8.101 / −8.948 |

The pooled $p$ energy shares are 0.260033185 / 0.256722124 (see exact field `energy_parallel`). The corresponding pooled norm equivalents for $p$ are 1.96104 / 1.97364 and for $n$ are 1.16250 / 1.15991. W16-A actually uses **each swap’s own norm ratio**. W14-A's corresponding per-swap $p$ multipliers range over 1.585–2.271 / 1.578–2.326. They are a separate replay with pooled shares within $4\times10^{-8}$ of W16-A, whose individual norms were not serialized.

| Gain | 0.5 | 1 | 1.5 | 2 | 3 |
|---|---:|---:|---:|---:|---:|
| $p$ wins | 0/0 | 0/0 | 18/29 | 76/102 | 127/130 |
| $n$ wins | 0/0 | 0/0 | 1/3 | 8/14 | 29/34 |

- At matched energy, full and parallel share 26/44 wins. Full alone wins 4/4 and matched parallel alone wins 44/49. The original full wins cover 20/23 prompt owners. Matched parallel covers 23/25. All 30 B full wins recur in I. Matched parallel shares 69 cases across checkpoints.
- On the sampled grid, parallel win sets nest in both models. Instruct loses **two** perpendicular wins between gains 2 and 3 while gaining 22. A scalar monotone threshold for every swap along every ray already fails. The random controls provide one fixed draw per swap.
- Full shifts the mean margin by +6.42123 / +8.76222. The isolated shifts sum to only +3.60307 / +4.77427. The difference is **+2.818163331 / +3.987951450**. W14-A's aligned per-swap shifts yield 149/150 and 150/150 positive interactions, cosine 0.980130 across checkpoints. Those W14-A means differ from W16-A by less than $5\times10^{-6}$, with exact top-ID parity for all three edits.

### E2 · Where the readout changes

Every intermediate word lens uses final RMSNorm and the tied head on that intermediate residual. $C$ is its clean mean. $P,N,F$ below are changes from clean for parallel, perpendicular and full. $J_w,J_d$ denote lens **interactions** in the two margins, $J_r$ the unnormalized raw word interaction. These $J$ columns are finite contrasts. Last column is $J_w/J_r$, a ratio of aggregate contrasts. The final normalized state repeats the MLP27 lens by construction. Its “raw” field already acts on normalized coordinates.

| Stage | C | P | N | F | Jw | Jd | Jr | Jw/Jr |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| B attn_24 | -10.27711 | 10.68767 | 0.01925 | 10.74945 | 0.04254 | 0.04664 | 0.00094 | 45.47611 |
| B mlp_24 | -13.28221 | 8.70890 | 2.26872 | 11.53377 | 0.55615 | 0.65432 | 0.46717 | 1.19048 |
| B attn_25 | -12.49071 | 8.28960 | 2.24786 | 11.05081 | 0.51335 | 0.60640 | 0.47229 | 1.08693 |
| B mlp_25 | -12.06795 | 6.75670 | 2.22563 | 10.33257 | 1.35024 | 1.42051 | 1.81181 | 0.74524 |
| B attn_26 | -11.14657 | 6.15049 | 2.05559 | 9.39100 | 1.18493 | 1.31860 | 1.81712 | 0.65209 |
| B mlp_26 | -17.13638 | 6.55624 | 2.14415 | 12.95578 | 4.25539 | 4.52683 | 8.15076 | 0.52209 |
| B attn_27 | -14.10871 | 5.48335 | 1.90992 | 10.81252 | 3.41925 | 3.66816 | 7.97627 | 0.42868 |
| B mlp_27 | -9.15901 | 2.68837 | 0.91470 | 6.42123 | 2.81816 | 2.94600 | 6.90086 | 0.40838 |
| I attn_24 | -10.40782 | 11.64169 | 0.05448 | 11.70318 | 0.00700 | 0.00776 | -0.00064 | -11.00925 |
| I mlp_24 | -13.40511 | 9.51933 | 2.60852 | 12.74062 | 0.61277 | 0.71805 | 0.49656 | 1.23402 |
| I attn_25 | -12.50407 | 8.97634 | 2.57781 | 12.11245 | 0.55831 | 0.65156 | 0.50387 | 1.10804 |
| I mlp_25 | -11.60733 | 7.18424 | 2.44902 | 11.12473 | 1.49146 | 1.50959 | 1.93916 | 0.76913 |
| I attn_26 | -10.80409 | 6.57085 | 2.28191 | 10.17101 | 1.31825 | 1.43582 | 1.94764 | 0.67684 |
| I mlp_26 | -15.93572 | 6.93457 | 2.33263 | 13.85865 | 4.59145 | 4.87496 | 8.57307 | 0.53557 |
| I attn_27 | -13.37054 | 5.87970 | 2.07685 | 11.72693 | 3.77039 | 4.05633 | 8.39818 | 0.44895 |
| I mlp_27 | -10.57915 | 3.52697 | 1.24730 | 8.76222 | 3.98795 | 4.11725 | 8.15410 | 0.48907 |

**Three distinctions matter.** First, at attention 24, $P$ alone already changes the lens by +10.69 / +11.64. The mean lens reaches +0.411 / +1.234 and yet the final parallel edit wins zero times. The first MLP increases interaction while reducing the isolated parallel shift. “Just below threshold” is unsupported at the gate and misleading even at this early lens.

Second, the largest positive adjacent word interaction increment is +3.07047 / +3.27321 at MLP26. At that same step the full **absolute** lens margin moves from −1.756 to −4.181 / −0.633 to −2.077. Both clean margins fall even faster. Interaction growth need not bring the current full input closer to a win.

Third, attention 27 → MLP27 changes word interaction by **−0.60108 / +0.21757**. The sentence in the [W16-A trajectory discussion](SOP27_WHY_PEEL_W16A_SUPERADDITIVE_SYNERGY_PEEL8.md#t2--layer-and-sublayer-trajectories) describing a reduction in both conflicts with its own table. The raw projection falls in both, from 7.97627 / 8.39818 to 6.90086 / 8.15410. The word lens gap I−B grows from 0.35114 to 1.16979, about 3.33-fold. At MLP27, writing $J_w=cJ_r$ gives the exact difference $\bar c\,\Delta J_r+\bar J_r\,\Delta c=0.60742+0.56236$ with two-model midpoint bars. This is a change of aggregate readout coordinates. Neither summand identifies a per-state normalization factor. The negative ratio at I attention 24 illustrates the danger of dividing by a tiny contrast.

### E2 · Local transport available in the file

The [finite-difference loop](scripts/probe_w16a_superadditive_synergy_peel8.py#L211) saves centered differences only at **h27 and the final normalized exit**, for perturbations at clean h23. Rows use actual component lengths. Raw and exit columns are mean word readouts, followed by the perpendicular/parallel ratios. Energy columns are percentages of the perpendicular derivative's squared output norm in $U$.

| Model ε | Raw p | Raw n | n/p | Exit p | Exit n | n/p | Raw % | Exit % |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| B 0.005 | 4.2209617 | 1.9566745 | 0.4635613 | 1.2939073 | 0.4263814 | 0.3295301 | 2.2773 | 1.7307 |
| B 0.01 | 4.2210043 | 1.9566982 | 0.4635622 | 1.2939261 | 0.4263968 | 0.3295372 | 2.2773 | 1.7306 |
| I 0.005 | 4.4473773 | 2.1204837 | 0.4767942 | 1.6107571 | 0.5123814 | 0.3180997 | 2.1225 | 1.7327 |
| I 0.01 | 4.4474411 | 2.1204566 | 0.4767813 | 1.6107793 | 0.5123925 | 0.3181022 | 2.1225 | 1.7327 |

At $\epsilon=.005$, the exact ratios of saved exit decimals are $2131906788509677/6469536298735856$ and $5123814307438637/16107571214855878$. Exit/raw readout ratios are 0.30654 / 0.36218 for $p$, 0.21791 / 0.24163 for $n$. For comparison, the **unit finite** $N/P$ lens ratios at attention 26 are 0.334215 / 0.347278, after MLP26 0.327039 / 0.336376. The post-MLP26 raw ratios are 0.337971 / 0.342099.

**The exact $J_{26}n/J_{26}p$ is unobserved.** A vector quotient also needs a choice of norm or projection. Intermediate $\pm\epsilon$ states were never saved. Adding $k\,t(t^2-1)$ to a scalar unit-ray curve leaves its values at $0,\pm1$ fixed while changing its derivative at zero by $-k$. Even a finite set of extra samples permits a polynomial vanishing at all samples with arbitrary slope at zero. The two suffix step sizes check numerical stability only. Similarly, raw and lens means cannot recover the separate RMS denominators and gain-weighted numerators.

### E4 · How many directions survive?

For each uncentered matrix of four-point interaction rows, $q_j=\sigma_j^2/\sum\sigma_i^2$. Effective rank is $\exp(-\sum q_j\log q_j)$, $k_{90}$ the least prefix capturing 90%. “Product” measures post-SiLU Gate times Value before down projection. The residual includes the skip. All 26 numerical ranks are 150 at relative cutoff $10^{-9}$. Each row below pairs B/I except the last column.

| Matrix | Frobenius | Effective rank | Top 1 % | Top 3 % | k90 | Spectrum cosine |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| attn_24 | 7.528 / 8.954 | 14.389 / 15.011 | 34.43 / 35.73 | 57.46 / 55.59 | 19/20 | 0.998981 |
| mlp_24 | 113.166 / 133.408 | 11.549 / 11.945 | 34.90 / 34.51 | 62.43 / 62.41 | 14/15 | 0.999599 |
| attn_25 | 113.483 / 133.726 | 11.592 / 12.027 | 34.98 / 34.51 | 62.43 / 62.34 | 14/15 | 0.999583 |
| mlp_25 | 189.029 / 228.908 | 16.302 / 16.729 | 27.85 / 29.13 | 52.97 / 52.34 | 20/21 | 0.998985 |
| attn_26 | 189.525 / 229.567 | 16.360 / 16.777 | 27.91 / 29.21 | 52.92 / 52.32 | 20/21 | 0.998984 |
| mlp_26 | 326.748 / 373.891 | 15.125 / 17.112 | 25.03 / 22.33 | 49.39 / 48.56 | 15/18 | 0.998268 |
| attn_27 | 323.724 / 371.337 | 15.084 / 17.045 | 24.89 / 22.14 | 49.67 / 48.84 | 15/18 | 0.998286 |
| mlp_27 | 367.983 / 435.672 | 19.274 / 20.568 | 20.24 / 19.59 | 43.27 / 43.47 | 20/23 | 0.999403 |
| final_ln | 145.449 / 204.799 | 19.012 / 20.550 | 21.39 / 20.34 | 43.88 / 43.06 | 21/24 | 0.999254 |
| product_24 | 97.121 / 115.218 | 12.132 / 12.422 | 32.63 / 32.35 | 61.36 / 61.52 | 14/15 | 0.999686 |
| product_25 | 122.024 / 151.483 | 19.000 / 19.424 | 24.17 / 24.55 | 49.55 / 48.98 | 24/25 | 0.999327 |
| product_26 | 215.093 / 241.786 | 11.166 / 13.880 | 33.81 / 30.01 | 60.94 / 55.09 | 11/16 | 0.997206 |
| product_27 | 259.030 / 293.905 | 15.945 / 18.777 | 20.72 / 18.18 | 51.56 / 46.22 | 16/19 | 0.997633 |

All **3,900** singular values are under `exact_source.models.{B,I}.traces.<stage>.interaction_svd.singular_values` and `product_svd.<layer>.singular_values`. Relative rank sweeps and cumulative shares are under `derived.<model>.svd`. Product 26 is concentrated, yet its top three leave 39.06% / 44.91% of energy outside. The energy of the interaction residual grows again at MLP27 even as its raw answer projection falls. No single mode has been intervened on.

The B/I cosines over the eight distinct sublayer means are 0.999549 for $P$, 0.999032 for $N$, 0.998531 for $F$, 0.993852 for $J_w$ and 0.998662 for $J_r$. For $J_w$, $\|I-B\|/\|B\|=0.19922$. The MLP26 I/B interaction ratio 1.07897 becomes 1.41509 at exit. These are alignments of measured scalar profiles. A singular-value cosine only **bounds** the absolute Frobenius cosine of the underlying matrices in any common frame. Indeed the trace inner product in SVD coordinates is bounded by $\sum_i\sigma_i\tau_i$ by orthogonal overlap and rearrangement. Thus the MLP26 matrix distance is at least $\|\sigma_B-\sigma_I\|=51.4362$ at saved precision. Replacing one matrix by its negative preserves every singular value and reverses its cosine. Singular vectors and aligned residual rows are absent.

## 2 · Recursive explanation

### Why 1 · How can a direction invisible to the raw answer rows help?

For a final-token state $x$, let $y=x+A(x)$, $z=N(y)=\Gamma y/r$, $r^2=y^\top y/d+\epsilon$, and $g=Gz,\ v=Vz$ with $G=W_{\rm gate},V=W_{\rm up}$. A gate's first-order response to $n$ at layer 24 is

$$Dg[n]=G\Gamma\left(\frac{I}{r}-\frac{yy^\top}{dr^3}\right)(I+DA)n.$$

Layer 26 also sees the preceding blocks' Jacobian product. $Rn=0$ leaves all three mechanisms free to act, direct projection by a different row, change of RMS operating point and attention transport. With attention outputs frozen to clean, the full edit still wins 33/52, so changing attention writes is dispensable for these counts. Frozen attention writes remain present. The finite mixed effect is the integral of $p^\top H_F(h+ap+bn)n$ over the unit square for a twice differentiable scalar readout. It can accumulate across the suffix. It need not reside in one gate.

The parallel component offers a large early direct readout. The complement has a positive local readout after transport and an especially large finite change across MLP24. The $N$ lens shift rises from 0.01925 / 0.05448 to 2.26872 / 2.60852. A context-dependent gain is plausible. A **pure** gain with no independent transport already conflicts with the signed local response and the $3n$ wins. A selector with $G n\ne0$ is easy to construct by choosing a row proportional to $n$. A row orthogonal to both directions could also leave selection to an earlier block. Neither the existence of direct $Gp$ coupling in a decisive neuron nor a shared knee follows from projection geometry.

### Why 2 · What is algebraically asymmetric?

Put $\sigma=(1+e^{-g})^{-1}, s=g\sigma, f=sv$. Differentiating $\sigma'=\sigma(1-\sigma)$ gives

$$s'=\sigma+g\sigma(1-\sigma),\quad s''=\sigma(1-\sigma)[2+g(1-2\sigma)],$$
$$\nabla f=(s'v,s),\qquad H_f=\begin{pmatrix}s''v&s'\\s'&0\end{pmatrix},\qquad \det H_f=-(s')^2.$$

The scalar Value path is linear and signed, unbounded as a function of free $v$ for $s\ne0$. It is zero when $s=0$. Fixed weights and RMS-normalized inputs bound the reachable $v$. SiLU tends to zero from below on the negative tail and approaches the identity on the positive tail. Its curvature is positive when $g\tanh(g/2)<2$, with maximum $1/2$ at zero since $\sigma(1-\sigma)\le1/4$ and the bracket is at most 2. At zero $s'=1/2$ too. Peak curvature and steepest slope are distinct. Negative $v$, opposite input signs or a reversed down/readout direction can reverse the projected curvature. At $g=0,v=1$ the Hessian has one positive and one negative direction. There is no sign theorem for feedback.

**Finite identity.** For one neuron write the four post-SiLU Gate corners as $S,S+P,S+N,S+P+N+J$ and the Value corners as $V,V+A,V+B,V+A+B+K$. Here $V$ denotes a scalar baseline. Expansion gives

$$\mathcal I[sv]=SK+VJ+PB+NA+J(A+B)+K(P+N)+JK.$$

1. Frozen Gate gives exactly $SK$, then $D(S\odot K)$ after the down matrix $D$. A parallelogram in Value space ($K=0$) suffices for zero new interaction. Live RMSNorm, attention, or earlier interactions can supply $K\ne0$. Even the residual skip can carry an existing interaction. For $N(x)=x/\sqrt{1+x^2}$ at $0,1,1,2$, the fixed-unit-gate mixed difference is $2/\sqrt5-\sqrt2\ne0$.
2. Frozen Value gives $VJ$. With $V=1$, baseline $g=0$ and both increments $\log2$, the result is $2\log2(4/5-2/3)=4\log2/15>0$. A mixed gate-only and value-only rectangular move yields $[s(g+a)-s(g)]b$. Neither sign is forced.
3. Even an affine target margin with corners $-3,-1,-1,+1$ flips only for the joint edit. The continuous interaction is zero. A claim about argmax cannot be proved from $\partial_{vv}^2 f=0$.

### E3 · What the clean replacements actually test

Each entry gives full-input wins B/I and the word interaction B/I under that schedule, computed by rerunning all four input edits. A Gate freeze copies the clean **post-SiLU** vector. A Value freeze copies the clean up projection. Neither sets the whole branch to zero.

| Freeze | Attention | MLP | Gate | Value |
| --- | ---: | ---: | ---: | ---: |
| 24 | 30/50 · 2.7956 / 3.9557 | 7/17 · 1.2374 / 1.7804 | 7/19 · 1.4541 / 2.1305 | 28/50 · 2.4326 / 3.4775 |
| 25 | 30/48 · 2.8193 / 3.9749 | 28/50 · 2.1175 / 2.9498 | 16/33 · 1.7990 / 2.7162 | 21/41 · 2.0422 / 2.9236 |
| 26 | 31/49 · 2.8428 / 4.0066 | 1/3 · 0.7709 / 1.1711 | 2/5 · 0.8443 / 1.2509 | 21/34 · 2.2138 / 3.2664 |
| 27 | 32/50 · 2.8741 / 4.0569 | 63/78 · 3.0355 / 3.8196 | 21/30 · 1.6095 / 2.0387 | 63/75 · 3.1155 / 4.3345 |
| all | 33/52 · 2.8819 / 4.0341 | 0/0 · 0.0002 / -0.0030 | 0/0 · 0.0112 / 0.0271 | 35/42 · 1.1889 / 1.7330 |

Relative to native, MLP26 freeze removes 72.646% / 70.634% of the interaction, Gate26 freeze 70.040% / 68.633%. The all-Gate interaction remains +0.011154 / +0.027077, a 99.604% / 99.321% reduction. The full input still moves the margin by +2.49978 / +3.16080 with Gate frozen. With all MLP outputs frozen the shift is larger, +4.68207 / +5.86250. Thus the fixed gates admit a consequential Value response in the altered network. With all Values frozen the interaction retains about 42.19% / 43.45% and the full shift grows to +7.27259 / +9.54849. The numbers compare entire systems. They do not divide the lost flips between fixed-gate magnitude and missing curvature.

**Why that division is unidentified.** No preactivation, clean Gate norm or neuronwise write is serialized. Even a complete set of outputs under the stated freezes would be invariant under permutation of hidden units, and value/down inverse rescaling preserves the product write. The freeze simultaneously removes the Gate's first derivative, higher derivatives and adaptation to Value. A constant multiplier of any size has zero second derivative. It can put the same affine output above or below a decision boundary. Separating magnitude, slope and curvature needs distinct matched interventions.

### A second four-corner experiment inside E3

Hold the input edit at full. Write $M_{00}$ for clean MLP replacement, $M_{10}$ for Value frozen, $M_{01}$ for Gate frozen, $M_{11}$ for live. Indices mark whether Gate and Value are live. For a single layer the upstream input is identical in all four systems. $M$ is the mean final word margin. Let $G_0=M_{10}-M_{00},G_1=M_{11}-M_{01},V_0=M_{01}-M_{00},V_1=M_{11}-M_{10}$. The difference $X=G_1-G_0=V_1-V_0$ is the branch interaction at full input, a different contrast from $\mathcal I$.

| Layer | G₀ | G₁ | V₀ | V₁ | X |
| --- | ---: | ---: | ---: | ---: | ---: |
| 24 | 1.7719 / 2.5242 | 2.1426 / 2.8859 | -0.2861 / -0.3741 | 0.0846 / -0.0124 | 0.3707 / 0.3617 |
| 25 | -0.6248 / -1.1608 | 1.3840 / 1.4954 | -1.3512 / -1.7815 | 0.6576 / 0.8747 | 2.0088 / 2.6562 |
| 26 | 1.5418 / 2.2891 | 2.4630 / 3.4549 | -0.1157 / -0.1957 | 0.8055 / 0.9701 | 0.9212 / 1.1658 |
| 27 | -1.2387 / -0.8500 | 0.6225 / 1.5893 | -4.1201 / -4.9010 | -2.2588 / -2.4617 | 1.8612 / 2.4393 |

- **24 and 26** have positive Gate effects in either Value context. At 26 the Value effect goes from weakly negative to positive as Gate becomes live. The average over both activation orders gives Gate +2.00241 / +2.87197 and Value +0.34492 / +0.38718.
- **25** looks dispensable by count alone. Yet $X=+2.00879/+2.65622$. Both isolated restorations hurt the mean, and their combination largely cancels that loss. There are 1/5 swaps where opposite corners share one top ID and the other diagonal shares a different top ID. A purely additive two-factor score for those two IDs cannot realize that pattern under a consistent tie rule. The two diagonal sums of their pairwise score difference would have to be equal. The live suffix can supply the required nonlinearity.
- **27** has negative Value effects in both Gate contexts. Gate helps with live Value and hurts with clean Value. Gate's order average is −0.30811 / +0.36967 while Value's is −3.18943 / −3.68139. Freezing MLP27 and Value27 shares only 54/68 winning cases, despite counts 63/78 and 63/75. The increase exceeds twofold only in B. Each average is a symmetric accounting convention. Earlier layers include downstream changes, and even layer 27 includes final RMSNorm in the margin.

### Why 3 · Future-back inversion from a solved exit

Start with an idealized trained model that has solved a conditional next-token distribution $q$. At an unconstrained optimum the model predicts $p=q$ on support. In a parameterized model stationarity gives an expectation of gradients, with no requirement that any one example or layer have zero gradient. With $E$ the tied head and $y$ the label, $\ell=E N(h)$ and

$$L=\log\sum_j e^{\ell_j}-\ell_y,\quad \nabla_hL=DN(h)^\top E^\top(p-e_y),\quad \nabla_\ell^2 L=\mathrm{diag}(p)-pp^\top.$$

For the last MLP, let $b=D^\top\nabla_h L$. The two branch gradients in preactivation coordinates are $b\odot v\odot s'(g)$ and $b\odot s(g)$. Weight gradients multiply those by the normalized input transpose. Near zero, first-order Gate learning is available when $v\ne0$ while the Value gradient vanishes at zero. On an active gate, the signed Value can fit a linear correction. This provides a possible selection pressure. Its sign depends on data, errors and $D$. Tying adds shared embedding gradients and does not constrain $G$ to be the head. Earlier layers see the suffix Jacobian transpose. Cross-entropy alone supplies neither a last-layer brake nor a privileged offset of one or three layers. A correctly predicted training distribution also leaves behavior on off-distribution steered states underdetermined.

**What is special about the last layer is identifiable.** No later token mixing or MLP can change its write. At fixed full $y_{27}$ let $h_0$ use clean Value and live Gate and set $u=D[s(g_{\rm full})\odot(v_{\rm full}-v_{\rm clean})]$. Interpolating Value gives $h(t)=h_0+tu$. For every pair of tokens the exact margin is

$$m(t)=\frac{a+bt}{\sqrt{q+2ct+rt^2}},\quad
(a,b)=(E_i-E_j)\Gamma[h_0,u],\quad
(q,c,r)=(\epsilon+\|h_0\|^2/d,h_0^\top u/d,\|u\|^2/d).$$

The sign comes entirely from the numerator. Its normalized derivative has numerator $bq-ac+(bc-ar)t$ over the denominator cubed. A common positive temperature can alter entropy and confidence, but cannot change an argmax. Intersecting the target's affine half-intervals against every rival proves that its winning set along this segment is an interval, possibly empty, including a consistent tie convention.

**A testable consequence without another forward.** All 30/48 shared target wins must persist through the segment in ideal arithmetic. On the 33/27 lost cases live Value returns the source word, so the target-minus-source numerator must decrease and cross zero once (possibly at an endpoint). Only 9/10 other cases change between distinct non-target IDs. Thus at any interpolation point **30–72 / 48–85** target wins are possible as outer bounds. Only those 9/10 could show interior-only wins. The exact candidate indices are in `derived.<model>.controls.last_affine_segment_ideal_bounds.value`. Count monotonicity is unproved. A robust target loss and re-entry would falsify the fixed-input affine implementation or its assumptions. Check tie gaps and precision first.

### Independent check against saved Peel 9 data

The separate [W17-A normal-mode snapshot](w17a_work/r4_norm.json) became available during this audit. [The companion check](w17c_peel8_deep_theory/peel9.json) matches seven 150-ID arrays per checkpoint, including both Value27 endpoints. Its live-minus-frozen **actual** logit, residual norm and entropy means follow from [the final-head computation](scripts/probe_w17a_value27_brake_peel9.py#L166). The W16-A margin reconstruction agrees within $5\times10^{-7}$.

| Model | Target word Δ | Source word Δ | Mean norm frozen → live | Mean entropy frozen → live, nats |
|---|---:|---:|---:|---:|
| B | −0.86552 | +1.39329 | 357.308 → 347.357 | 0.79289 → 0.59617 |
| I | −1.33997 | +1.12177 | 300.914 → 291.473 | 0.51051 → 0.47394 |

The source gains as the target falls. The output becomes **more concentrated on average**. Reverse word ADD → digit SUB also benefits from last-Value freezing, 111→122 / 104→116. In Q, forward 3→9 and reverse 119→127 are compatible with a last-layer effect, but forward Value-all freeze gives 12 and the reverse Gate-all freeze still gives 89. The direction and task matter. Static format-ranked 64-unit freezing gives only 33/51 forward wins in B/I. Label-informed per-swap dynamic 64 gives 74/85, even above the all-Value result. Dynamic ranking uses the raw target contrast, so this does not isolate a deployable fixed set of suppressors.

Entropy measures concentration. Calibration needs probabilities and held-out correctness. Individual true-token losses require the log-partition change. The two observed mean logit changes fix the **difference** of target and source cross-entropy changes, +2.25881 / +2.46174, but cannot recover either loss separately. We have no training trajectory or proof that avoiding these artificial edits was the optimization objective.
