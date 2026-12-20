# Cathedral tomography

A small toolkit for measuring residual-stream geometry and testing causal interventions. NumPy is required for geometry and Cartan diagnostics; PyTorch is required for interventions. It does not load models, data, or weights. All operations accept arrays or tensors supplied by the caller.

- `geometry.layerwise_geometry` measures sample pair distortion and update radial energy for states shaped `(samples, layers, features)`. The returned kappa is the maximum divided by the minimum observed pairwise stretch. Collapsed pairs produce infinite kappa; coincident input pairs are excluded. This is a sample statistic, not a global Lipschitz certificate. `curvature` returns Euclidean and unit-sphere geodesic four-point delta and normalized ordered Ptolemy excess for supplied quadruples (or all quadruples). The excess is not spherical triangle angle excess; all-quadruple enumeration grows as the fourth power of sample size.
- `cartan.ov_decomposition` decomposes the product `O @ V` into symmetric and skew parts and draws a matched-norm independent Gaussian-product null. Supply a seeded NumPy generator for reproducibility. `subblock_homeostasis` reports per-sample attention/MLP cosines and correlation of signed radial components. `antipodal_census` counts weight-row pairs and mutual nearest antipodes; these are geometric observations, not functional neuron symmetries.
- `surgery` provides residual edits, SVD truncation across flattened observations, hook-free sequential replay, and scoped hooks for compatible PyTorch blocks. Joint interior ablation edits every block except the first and last, using each block's live input. Hooks accept tensor-first positional inputs and tensor or tensor-first tuple outputs; architecture-specific cache handling and suffix replay remain the caller's responsibility. `compare_logits` computes full-vocabulary forward KL and argmax flips at every supplied position. Pass only the positions of interest, such as the final token.

The edits operate on floating-point tensors, so identities hold up to numerical precision. `angular_zero` retains a signed radial component and can reverse direction if that component crosses the origin. Sphere lock requires nonzero input and output; tangent controls require dimension at least two. Random controls need an explicit seeded PyTorch generator for repeatability.

Run the synthetic CPU tests from the repository root with a Python environment containing NumPy and PyTorch:

```sh
CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 python3 -I -B cathedral-tomography/test_tomography.py
```

No network access or model downloads are used by the tests.
