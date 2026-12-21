# Interpretation of the historical Inkling checkpoint comparison

The numbers below are observations recorded for one base/post-training
checkpoint pair, not causal results. The original report is not shipped;
see the [historical artifact notes](../results/historical/README.md).

- **Attention and loop controllers.** The recorded fold means order
  attention relative changes Q > K > O > V and controller changes forget >
  gain > down. This is a description of weights, not proof that addressing
  matters more to behaviour or is less tolerant to quantization.
- **Expert concentration.** The apparent 7.65× step mixed a nibble-flip
  metric on NVFP4 with a continuous dequantized metric on MXFP8. The
  recorded common-basis `w2` spot check below does not show that step.
  The router/expert correlations are within-layer exploratory associations
  with different expert metrics across formats; the `w2` spot check does
  not deconfound them. They do not establish universal coupling or expert
  interchangeability.
- **Vision and vocabulary.** The saved summary reports unchanged vision
  tensors and larger shifts on selected token classes. Checkpoint deltas
  cannot establish which gradients reached the encoder, why training
  changed particular tokens, or whether embeddings are tied.
- **Hadamard coefficients.** Small changes in sample kurtosis are descriptive,
  not a proof of incoherence, tail bounds, or preservation of a quantization
  guarantee.

| Layer | Format | `w2` dequantized relative Frobenius change | Gini |
|---|---|---:|---:|
| 0 | NVFP4 | 0.74880 | 0.02351 |
| 10 | NVFP4 | 0.69511 | 0.04777 |
| 18 | NVFP4 | 0.57541 | 0.06969 |
| 19 | NVFP4 | 0.57533 | 0.06271 |
| 20 | MXFP8 | 0.55054 | 0.07333 |
| 21 | MXFP8 | 0.53371 | 0.08949 |
| 22 | MXFP8 | 0.54118 | 0.07856 |
| 23 | MXFP8 | 0.52182 | 0.07173 |

A direct follow-up is to recompute router association with the same
dequantized expert metric across formats, then test matched precision
interventions rather than inferring causal sensitivity from weight movement.
The pre-fix Qwen pilot cannot answer that question.
