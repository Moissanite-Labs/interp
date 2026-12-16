# SmolLM2-135M measurements

See [Cloud paths, neutral steering and faulty probes](CLOUD.md) for the follow-up experiments.

Each row covers the same 24 prompt pairs. Block indices start at zero. The first table measures the two-dimensional agreement and polarity slice. K is signed Gaussian curvature. Angles are in radians. The defect is the mean change in a transported unit vector. The last column compares point curvature with the half-size loop angle divided by its center-metric area.

| Block | Median abs K | K > 0 | Median abs angle | Mean defect | Median abs K error |
|---:|---:|---:|---:|---:|---:|
| 2 | 1.0994 | 11/24 | 0.0002278 | 0.013162 | 0.00048704 |
| 6 | 0.82343 | 13/24 | 0.00014537 | 0.0048892 | 0.00043686 |
| 10 | 0.67215 | 14/24 | 0.00021702 | 0.00033993 | 0.00023349 |
| 14 | 1.3141 | 16/24 | 0.00025669 | 0.00046089 | 0.00032337 |
| 18 | 0.55841 | 13/24 | 0.00014236 | 0.00017756 | 0.00018389 |
| 22 | 0.28136 | 15/24 | 0.00013522 | 0.0002491 | 8.7141e-05 |
| 26 | 0.2341 | 20/24 | 0.00010341 | 0.00017314 | 0.00015752 |
| 29 | 0.31113 | 23/24 | 0.00014163 | 0.00017189 | 4.979e-05 |

## Endpoint plane paths

Triples give means in **geodesic / LERP / SLERP** order. E uses eight midpoints. E16 remeasures the same polygons with twice the resolution, on the same time scale. Length ratios average paired ratios. Counts record strict improvements over both baselines on E16. The fit starts from the lower-energy baseline, so E alone is an in-sample check.

| Block | E | E16 | Length | Geo/LERP | Geo/SLERP | E16 count |
|---:|---|---|---|---:|---:|---:|
| 2 | 0.075858 / 0.11232 / 0.16147 | 0.13166 / 0.13935 / 0.12665 | 0.30242 / 0.32035 / 0.34692 | 0.9946 | 0.9896 | 23/24 |
| 6 | 0.080396 / 0.094332 / 0.13477 | 0.12871 / 0.1234 / 0.11506 | 0.34851 / 0.36043 / 0.38177 | 0.9961 | 0.9918 | 23/24 |
| 10 | 0.099694 / 0.11766 / 0.10767 | 0.11091 / 0.11977 / 0.11386 | 0.4496 / 0.4536 / 0.45515 | 0.9989 | 0.9985 | 24/24 |
| 14 | 0.10594 / 0.11718 / 0.11665 | 0.1135 / 0.12297 / 0.12005 | 0.58525 / 0.59287 / 0.59466 | 0.9953 | 0.9950 | 23/24 |
| 18 | 0.097535 / 0.11634 / 0.11546 | 0.10161 / 0.12064 / 0.11739 | 0.68098 / 0.68973 / 0.68921 | 0.9950 | 0.9953 | 23/24 |
| 22 | 0.093674 / 0.11654 / 0.1154 | 0.098137 / 0.11665 / 0.11544 | 0.88234 / 0.88984 / 0.88958 | 0.9966 | 0.9966 | 24/24 |
| 26 | 0.18253 / 0.21503 / 0.21241 | 0.18661 / 0.21497 / 0.21222 | 1.3543 / 1.3667 / 1.3654 | 0.9956 | 0.9960 | 24/24 |
| 29 | 0.22894 / 0.2377 / 0.23745 | 0.22975 / 0.23746 / 0.23715 | 1.5071 / 1.5091 / 1.5102 | 0.9994 | 0.9990 | 24/24 |

Interior peaks are computed per pair and then averaged, in nats. A path WIN requires strictly lower E, E16 and all three peak measures below versus both baselines. The [path data](results/paths.json) also contain interior means, symmetric KL and deviation.

| Block | JS peak | Entropy spike | Excess NLL peak | Joint result |
|---:|---|---|---|---|
| 2 | 0.0090624 / 0.0090678 / 0.0091816 | 0.054799 / 0.050047 / 0.03979 | 0.15207 / 0.15746 / 0.163 | mixed |
| 6 | 0.011165 / 0.0095342 / 0.0094309 | 0.053007 / 0.061087 / 0.047695 | 0.20731 / 0.19268 / 0.19844 | mixed |
| 10 | 0.012937 / 0.01387 / 0.013732 | 0.082528 / 0.07836 / 0.078331 | 0.16921 / 0.19375 / 0.19422 | mixed |
| 14 | 0.011543 / 0.014358 / 0.014303 | 0.10449 / 0.10249 / 0.1007 | 0.15481 / 0.21406 / 0.22366 | mixed |
| 18 | 0.01041 / 0.013705 / 0.013624 | 0.10382 / 0.10569 / 0.10392 | 0.20845 / 0.29693 / 0.2967 | WIN |
| 22 | 0.0095777 / 0.013957 / 0.013825 | 0.12173 / 0.13051 / 0.12472 | 0.28812 / 0.38549 / 0.38471 | WIN |
| 26 | 0.020957 / 0.024688 / 0.02401 | 0.29819 / 0.31427 / 0.29814 | 0.48701 / 0.5577 / 0.54672 | mixed |
| 29 | 0.048569 / 0.049105 / 0.049189 | 0.34008 / 0.34436 / 0.34228 | 0.91036 / 0.92373 / 0.91728 | WIN |

## Steering after block 26

Each task has eight training contrasts and 24 other prompts. KL excludes the target and foil. Neutral KL conditions on 20 separate continuation choices. Efficiency divides the mean target margin gain by mean KL. Flips are foil-to-target changes as a percentage of all prompts. The shift WIN requires strictly lower KL and neutral KL and higher efficiency than both linear and spherical steering at the same margin gain. These are descriptive comparisons.

### Margin gain 0.5

| Task | Method | Gain | KL | Neutral KL | Gain / KL | Norm | Flips |
|---|---|---:|---:|---:|---:|---:|---:|
| agreement | linear | 0.5 | 0.00086856 | 0.00016066 | 575.66 | 4.2922 | 0.0% |
| agreement | slerp | 0.5 | 0.00086946 | 0.00016097 | 575.06 | 4.2886 | 0.0% |
| agreement | geo | 0.5 | 0.00083326 | 0.00013287 | 600.05 | 4.5642 | 0.0% |
| agreement | shuffled | 0.5 | 0.00087415 | 0.00017403 | 571.98 | 4.4222 | 0.0% |
| agreement | gradient | 0.5 | 0.00086837 | 0.00014525 | 575.79 | 4.2212 | 0.0% |
| agreement | diagonal | 0.5 | 0.0010872 | 0.00026842 | 459.91 | 6.0129 | 0.0% |
| agreement | rank_one | 0.5 | 0.0012127 | 0.00031811 | 412.3 | 7.7791 | 0.0% |
| agreement | one_step | 0.5 | 0.00083286 | 0.00013129 | 600.34 | 4.5509 | 0.0% |
| pronoun | linear | 0.5 | 0.0018785 | 0.00013289 | 266.16 | 9.802 | 4.2% |
| pronoun | slerp | 0.5 | 0.0018764 | 0.00013532 | 266.47 | 9.7955 | 4.2% |
| pronoun | geo | 0.5 | 0.0014936 | 8.5111e-05 | 334.77 | 8.9672 | 4.2% |
| pronoun | shuffled | 0.5 | 0.0018875 | 0.00019183 | 264.9 | 9.6023 | 4.2% |
| pronoun | gradient | 0.5 | 0.0016558 | 8.3974e-05 | 301.97 | 8.0919 | 4.2% |
| pronoun | diagonal | 0.5 | 0.0019252 | 0.00014421 | 259.72 | 9.6355 | 4.2% |
| pronoun | rank_one | 0.5 | 0.0071643 | 0.0022461 | 69.79 | 22.497 | 4.2% |
| pronoun | one_step | 0.5 | 0.0014936 | 8.5704e-05 | 334.76 | 8.9857 | 4.2% |
| polarity | linear | 0.5 | 0.0056471 | 0.00046746 | 88.541 | 16.636 | 12.5% |
| polarity | slerp | 0.5 | 0.0056211 | 0.0004665 | 88.95 | 16.46 | 12.5% |
| polarity | geo | 0.5 | 0.0047075 | 0.00066659 | 106.21 | 17.916 | 12.5% |
| polarity | shuffled | 0.5 | 0.0055082 | 0.00045467 | 90.773 | 16.251 | 12.5% |
| polarity | gradient | 0.5 | 0.0052891 | 0.00053631 | 94.534 | 15.717 | 12.5% |
| polarity | diagonal | 0.5 | 0.0054008 | 0.00085384 | 92.579 | 19.558 | 12.5% |
| polarity | rank_one | 0.5 | 0.01284 | 0.0038219 | 38.939 | 32.155 | 12.5% |
| polarity | one_step | 0.5 | 0.0046996 | 0.00065465 | 106.39 | 17.82 | 12.5% |

Maximum absolute margin error was 2.29e-05.

### Displacement 5% of the initial norm

| Task | Method | Gain | KL | Neutral KL | Gain / KL | Norm | Flips |
|---|---|---:|---:|---:|---:|---:|---:|
| agreement | linear | 2.757 | 0.033836 | 0.0055043 | 81.483 | 25.87 | 0.0% |
| agreement | slerp | 2.7585 | 0.033967 | 0.0055126 | 81.211 | 25.87 | 0.0% |
| agreement | geo | 2.5941 | 0.028373 | 0.0041851 | 91.428 | 25.87 | 0.0% |
| agreement | shuffled | 2.6801 | 0.031364 | 0.0055147 | 85.45 | 25.87 | 0.0% |
| agreement | gradient | 2.7866 | 0.03488 | 0.005103 | 79.893 | 25.87 | 0.0% |
| agreement | diagonal | 2.2843 | 0.021299 | 0.0040785 | 107.25 | 25.87 | 0.0% |
| agreement | rank_one | 1.7387 | 0.01357 | 0.0037318 | 128.13 | 25.87 | 0.0% |
| agreement | one_step | 2.6279 | 0.02881 | 0.0040981 | 91.214 | 25.87 | 0.0% |
| pronoun | linear | 1.4056 | 0.01309 | 0.00095163 | 107.38 | 27.063 | 12.5% |
| pronoun | slerp | 1.4053 | 0.01306 | 0.00097008 | 107.6 | 27.063 | 12.5% |
| pronoun | geo | 1.5415 | 0.012554 | 0.00095197 | 122.79 | 27.063 | 16.7% |
| pronoun | shuffled | 1.4392 | 0.013703 | 0.0014866 | 105.02 | 27.063 | 16.7% |
| pronoun | gradient | 1.666 | 0.016371 | 0.00089443 | 101.77 | 27.063 | 20.8% |
| pronoun | diagonal | 1.4787 | 0.013273 | 0.0012659 | 111.41 | 27.063 | 8.3% |
| pronoun | rank_one | 0.73127 | 0.008691 | 0.0030564 | 84.141 | 27.063 | 4.2% |
| pronoun | one_step | 1.5202 | 0.012145 | 0.00096029 | 125.17 | 27.063 | 16.7% |
| polarity | linear | 0.95895 | 0.020395 | 0.0016267 | 47.018 | 30.802 | 20.8% |
| polarity | slerp | 0.96606 | 0.020602 | 0.0016472 | 46.891 | 30.802 | 20.8% |
| polarity | geo | 0.88634 | 0.014133 | 0.0019198 | 62.714 | 30.802 | 20.8% |
| polarity | shuffled | 0.97913 | 0.020724 | 0.001597 | 47.245 | 30.802 | 20.8% |
| polarity | gradient | 1.0078 | 0.021119 | 0.0019558 | 47.72 | 30.802 | 20.8% |
| polarity | diagonal | 0.81038 | 0.012669 | 0.0020071 | 63.967 | 30.802 | 20.8% |
| polarity | rank_one | 0.53365 | 0.010279 | 0.0030407 | 51.919 | 30.802 | 12.5% |
| polarity | one_step | 0.89121 | 0.014236 | 0.0019131 | 62.602 | 30.802 | 20.8% |

Maximum absolute relative norm error was 4.55e-14.

### Matched shift controls

Counts give prompts with lower masked KL than both baselines. The last three columns give the share of the geodesic KL saving recovered by each simpler intervention relative to the better baseline mean. Values above 100% favor the simplification. A dash means the geodesic had no saving to recover.

| Task | Joint result | Lower KL | Initially foil | Sign reversals linear / SLERP | Diagonal | Rank one | One step |
|---|---|---:|---:|---:|---:|---:|---:|
| agreement | WIN | 23/24 | 24/24 | 0 / 0 | -619.20% | -974.77% | 101.13% |
| pronoun | WIN | 24/24 | 24/24 | 0 / 0 | -12.75% | -1381.41% | 99.98% |
| polarity | mixed | 24/24 | 13/24 | 0 / 0 | 24.12% | -790.16% | 100.86% |
