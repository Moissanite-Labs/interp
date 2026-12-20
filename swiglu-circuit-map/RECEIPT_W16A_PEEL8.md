# W16-A receipt
Scope: 150 ordered swaps from 25 prompts per model; all counts B/I target-word wins; native prefix KV, final-token h23 intervention.
E1: clean 0/0; full 30/48; parallel 0/0; perpendicular 0/0; matched parallel 70/93; matched perpendicular 0/0; parallel + random perpendicular 0/1; random parallel + perpendicular 0/0.
E1 par scaling (0.5, 1, 1.5, 2, 3): 0/0, 0/0, 18/29, 76/102, 127/130.
E1 perp scaling (0.5, 1, 1.5, 2, 3): 0/0, 0/0, 1/3, 8/14, 29/34.
E2: lens and JVP are diagnostics, not flip interventions; underlying full 30/48, parallel 0/0, perpendicular 0/0.
E3 full-edit freezes all layers (attention / MLP / gate / value): attn 33/52; mlp 0/0; gate 0/0; value 35/42.
E3 attn full-edit freeze layers 24/25/26/27: 30/50, 30/48, 31/49, 32/50.
E3 mlp full-edit freeze layers 24/25/26/27: 7/17, 28/50, 1/3, 63/78.
E3 gate full-edit freeze layers 24/25/26/27: 7/19, 16/33, 2/5, 21/30.
E3 value full-edit freeze layers 24/25/26/27: 28/50, 21/41, 21/34, 63/75.
E3 MLP26 freeze 1/3; cross perp-gate 0/1; cross par-gate 8/21.
E4 SVD is a diagnostic, not a flip intervention; full 30/48; MLP26 freeze 1/3.
Exact interaction, target-word vs source-word log odds (nats), B/I: 2.818163331349689 / 3.9879514503479; MLP26 freeze: 0.770875682830809 / 1.1710960578918446.
R4 3/3 byte-identical SHA-256 (-I -B, -I -O -B, -I -B -W error): 017245b214d61e5a5a3767b9721b9b405253d564f378657177239b2708794f19; bare asserts: 0.
T4 H1: simultaneous directions necessary at matched energy FALSE_BEDROCK_SUSPECT; norm-only explanation FALSE_BEDROCK_SUSPECT.
T4 H2: MLP26 knockout effect CERTIFIED_BEDROCK (scoped); unique bilinear circuit OPEN_BOUNDARY.
T4 H3: constructive transport supported by finite differences; exact Jacobian OPEN_BOUNDARY.
T4 H4: pattern CERTIFIED_BEDROCK for B/I tested; general invariance OPEN_BOUNDARY.
See the companion technical analysis for definitions, complete counts, controls, ranks, and limitations.
