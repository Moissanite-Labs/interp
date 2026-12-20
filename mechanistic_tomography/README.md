# Reactive response and minimal-input tomography

The operators in this directory use NumPy and run offline. They accept arrays, never load model weights, and are independent of any model runtime. The tests exercise the algebra on deterministic synthetic data; they do not reproduce the checkpoint measurements below. Model weights, prompts, per-item observations and the original experiment runners are not included in this package, so the empirical table cannot yet be independently replayed from this repository alone.

`swiglu_damper.reactive_response` evaluates the local MLP including any normalisation supplied in `f`. It deletes the negative parallel response and supplies a norm-matched control orthogonal to both the incoming residual and attention write. `jacobian_split` instead takes the already-normalised input and direction, holding upstream normalisation fixed. The central difference helper checks the sum of value and gate derivatives. A zero attention vector, or an unavailable orthogonal control when the deleted component is nonzero, raises `ValueError`.

`fingerprint_tomography` provides uncentred SVD pillar and tail reconstructions, centred linear CKA, cosine-neighbour overlap, centred unit-Frobenius Procrustes fit, graph templates and plus-one upper-tail permutation p-values. Procrustes implicitly zero-pads differing feature widths. The rank-one bound applies to a centred normalised cloud; all similarity scores require the same item order. Ties in neighbour similarity are broken by item index. The plus-one p-value includes the observation and counts ties in the upper tail. All zero-denominator cases raise `ValueError`.

Run the independent operator checks with `python3 -I -B tests/test_mechanistic_tomography.py`; CI also tests optimized Python and warnings-as-errors.

## Recorded measurements

These are finite-sample observations, not universal laws. The response study used 16 prompts, noninitial positions and 46 middle calls across Qwen2.5-0.5B, SmolLM2-360M and Hone-0-v2-600Cell-Muon-125M; tokens and calls are dependent. The fingerprint panel used those lineages plus Qwen2.5-1.5B and Qwen2.5-1.5B-Instruct, 64 items in two frames and 10 model pairs. Qwen checkpoints share ancestry; the Hone comparison also changes architecture, tokenizer, corpus and quantization, so it does not isolate an optimizer effect.

| Measurement | Qwen2.5-0.5B | SmolLM2-360M | Hone-0-v2-600Cell-Muon-125M |
| --- | ---: | ---: | ---: |
| Mean native reactive gain | -0.40275 | -0.23386 | -0.02291 |
| Frozen-normalisation gain | -0.39246 | -0.22287 | -0.03000 |
| Value / gate derivative gains | -0.36877 / -0.02124 | -0.19349 / -0.03170 | -0.02052 / -0.00528 |
| Held-out top 1% channels, share of gross opposition | 18.0% | 16.3% | 3.3% |
| Cancel-off / matched-control next-token KL | 0.21799 / 0.10928 | 0.03728 / 0.02063 | 0.0003655 / 0.0001153 |

The value contribution was negative in 45 of 46 calls; own-layer attention covariance beat both neighbours in only 22 of 46. Removing the top 16 residual directions left opposition in the tail. These findings establish directional response and finite intervention effects, not a learned purpose or universal contraction.

| Fingerprint observation | Recorded result |
| --- | --- |
| Framed cross-family middle MLP changes | CKA +0.003310 and neighbour overlap -0.004406 on average; the split appeared in 7/7 pairs |
| Tail-16 / bare input mean CKA change | -0.001448 / -0.000166 |
| Digit distance versus log(1+d) | Spearman 0.9063–0.9374 in 15 model–frame cells; each permutation p = 1/501 |
| Digit top-three Procrustes fit | R² 0.8591–0.9589 in 21 pair–frame cells; each p = 1/501 |
| Removing negative parallel response | Split remained in 3/7 pairs, versus 5/7 for the matched control and 4/7 with no response; mean split persisted under every edit |

The raw embedding lookup already supports a cross-family digit fit of R² 0.813055–0.988737 for `Input: d`, each p = 1/501. The data therefore falsify a claim that the stack must construct that shared digit geometry from scratch. Digit-to-letter middle alignment reaches at most 0.636850, so this panel does not establish a notation-independent number line. A strict open-versus-cyclic topology split also fails: for example, weekday items in Qwen2.5-1.5B fit the path template at 0.8788 and the three-coordinate cycle at 0.7376. Finally, MLP output or the negative parallel component does not universally sharpen the appropriate template: Smol digit MLP lowers path fit in both frames and month cycle fit falls in all ten model–frame cells. Tokenisation matters: Hone splits several weekday names, and shared last-token pieces can create a zero wrap distance without a cyclic representation.

## Quantization comparison

In a separate synthetic four-layer, width-64, vocabulary-512 experiment, each mean combines two training seeds and 200 updates. Row-wise 4-bit rounding covered block matrices and the output head. The orthogonal Hadamard arm rotated and inverted 64-wide blocks; grouped rounding uses separate scales per 16 weights, and selective 5-bit protection changes the bit budget. KL is mean divergence from clean predictions.

| Training recipe | Row 4-bit KL | Hadamard KL | Group-16 KL | Selective 5-bit KL |
| --- | ---: | ---: | ---: | ---: |
| AdamW, standard | 0.006644 | 0.008041 | 0.005001 | 0.005518 |
| AdamW, shell | 0.006889 | 0.007702 | 0.004378 | 0.005835 |
| Muon, standard | 0.009409 | 0.010992 | 0.005801 | 0.005554 |
| Muon, shell | 0.014388 | 0.014407 | 0.009191 | 0.009860 |

The exact quantization relation is KL(clean || quantized) = log E_p exp(δ) - E_p δ for logit error δ. It is invariant to adding a constant to every logit error, so squared error alone cannot determine KL. In this grid the Muon-shell Hadamard mean is essentially unchanged and individual seed effects have opposite signs; group-16 lowers the mean by 36.1%. Equalising block-error norms narrows the Muon-shell versus AdamW-shell block KL ratio from 5.31 to 1.20. Thus neither optimizer nor Hadamard rotation supplies a universal quantization advantage here; learning rate, error direction, scales and bit budget remain relevant.

## Compositional birth and intervention operators

`compositional_birth` forms the centered full one-hot additive operand projector and compares it with the nested joint operand-plus-answer projector. `nonlinear_unique_sum_fraction` returns the extra sum of squares divided by total centered activation energy; it is not the fraction of additive residual energy explained. A constant activation has no defined fraction. `nested_prefix_echo_null` averages concatenated static operand embedding rows by answer label and returns the sorted labels and centroids. `centroid_span_basis` uses centered class centroids to obtain an orthonormal feature basis. `ablate_and_rescue_subspace` removes the uncentered projection and adds the donor's projection; the donor can supply answer information. `matched_orthogonal_control` draws an equal-norm orthogonal direction. These operators accept arrays and use no model weights.

The following finite-panel findings used offline FP32 traces from five checkpoints spanning three families; two checkpoints share ancestry. The original runners and weights are not included, and synthetic tests here do not replay these measurements. At the embedding table the input and output weights were exactly tied for all five checkpoints, so the output table is not an independent geometry. A static concatenation of the operand embeddings, grouped by sum on nested positive-pair panels, produced echo alignment of 0.971–0.996: high sum-shape alignment alone does not establish arithmetic. The readout was constant before contextual processing. Universal lock-in, sharpening and an independent output-table geometry were contradicted by these controls.

For the two related 1.5B checkpoints, the largest nonlinear unique-sum increase occurred at the layer-23 MLP step: +0.20107 and +0.21156 for addition, and +0.30332 and +0.32483 for a disjoint subtraction design. The fraction can increase through its denominator, and this timing does not generalize to every checkpoint. Residual information transferred between addition and disjoint subtraction; at layer 27 the forward tests reached 23/25 and 22/25, with 28/28 in both reverse tests. A digit-derived contrast at layer 23 steered word subtraction on 30 and 48 of 150 cases against at most one control hit; word recipients had zero digit hijacks, and reverse digit steering rose from 111/150 and 104/150 at layer 23 to 150/150 each at layer 25. A separate word five-to-seven test failed in both checkpoints.

At layer 23 a rank-6 centroid span ablation reduced digit addition from 34 to 6 and 35 to 9, and word addition from 36 to 20 and 21. Disjoint subtraction fell from 32 to 25 and 27; answer-conditioned addition donors rescued 7/7 and 5/5 of these losses. This is selective evidence, not universal necessity or rescue: the donor supplies the correct answer and the removed span can include overlapping features. The two related checkpoints' addition accuracy fell under prefix opposition deletion, while disjoint subtraction held at 32/32 for each and the smaller Qwen checkpoint rose from 20 to 27. Equals-only deletion did not establish universal necessity, and middle-operand deletion alone did not explain the full effect.

The identity of an abstract magnitude mediator, the path from prefix opposition to the layer-23 change, and training mechanisms remain open. Late steering can bias answer tokens; changed input contexts and answer codes do not isolate a code-invariant variable. Panels and prompts overlap, model pairs are dependent, and the stronger intervention ranks compare specific deletions with eight paired controls rather than proving a general randomization claim.
