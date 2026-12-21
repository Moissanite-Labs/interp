# ChainSearch: ChainSearch T1–T4

Labels apply only to the precise propositions and evidence specified; CERTIFIED here is an exact computational check, not a formal proof of the paper's experimental results.

## T1 — Inputs and claims

V2 proposes a finite arithmetic multiset search with explicit BACK and reports that a small decoder's correctness can be linearly decoded while the tested additive directions do not consistently improve paired reasoning outcomes. It uses greedy generation, learned or mean-difference vectors, unit normalization, several positions/sites and validation-selected interventions. See [report](REPORT_W17B_ARXIV_2610_25464.md) for paper details, sources and exact verification.

## T2 — Why these would follow

A state is a multiset; choosing two entries and replacing them by an allowed positive integer strictly reduces its size. Exhausting its finite successor graph determines reachability when target presence is checked at every node. A probe finds a predictive projection from observed activations; causal benefit additionally requires a usable downstream response to a specific additive edit, its magnitude and sign, and the evaluation distribution. Predictive association alone supplies none of those conditions. A stable angle across positions also does not guarantee a positive downstream effect.

## T3 — Attack assumptions and evidence

1. Are all legal moves and subsets covered? The independent enumerator includes both subtraction/division orders, positive results, duplicate multiset values and early success. Exhaustive search terminates because each step reduces cardinality; it matches the two example claims. Shared implementation errors remain possible; no Lean proof provided.
2. Does high AUROC prove causal utility? No. A high score can reflect correlated information or a readout downstream of decisions; editing in a vector direction can change unrelated behavior. The paper evaluates only selected vectors, scales and sites, and finite test subsets; no universal impossibility theorem follows.
3. Does intervention failure prove no vector works? No: validation selection, greedy decoding, normalization and local additive intervention restrict the search. Sampling uncertainty and multiple configurations complicate broad claims. We did not rerun the model or obtain paired confidence intervals.
4. Does target-disjoint splitting eliminate all leakage and distribution shift? It reduces one specific shared-target shortcut; it does not prove absence of all structure overlap, selection effects or out-of-distribution issues. BACK states often reachable can confound stability; paper explicitly notes this.
5. Do paper revisions prove a result changed? Both versions already report core counts, endpoint AUROC and subset sizes. The title and author order changed; no exhaustive result-by-result changelog was found. A new result or correction cannot be inferred solely from rewritten text.

## T4 — Ledger

| Proposition | Verdict | Why / boundary |
|---|---|---|
| 425 unreachable from `[3,10,10,50,81]` using legal moves without BACK | CERTIFIED_BEDROCK | Exhaustive integer search, 2,459 states, exact reproducible implementation; bounded to this state and rules. |
| Alternative `[3,6,10,75,500]` reaches 425 | CERTIFIED_BEDROCK | Explicit `500−75`; unused inputs allowed. The recorded output’s illustrative `10×50` is not a move from this listed state. |
| Six-leaf raw construction count is 30,965,760 | CERTIFIED_BEDROCK | Exact integer arithmetic; before removing equivalent/invalid constructions. |
| A linearly predictive direction must improve the paired task after addition | FALSE_BEDROCK_SUSPECT | Logical implication lacks causal premises; paper reports an empirical counterexample that is not independently rerun here. |
| Every possible linear intervention fails in all models | OPEN_BOUNDARY | Finite selected settings, one small model; not established. |
| 0.94 AUROC and net steering outcomes replicate | OPEN_BOUNDARY | Author-reported figures; weights, data and evaluation not independently rerun. |
| v2 substantially changes the central quantitative findings | OPEN_BOUNDARY | Textual comparison is incomplete; major quoted totals match. |
| Common projection or finite-state vocabulary transfers abc/GRH/DAZE/math0 results | FALSE_BEDROCK_SUSPECT | No matching operator, assumptions and conclusion demonstrated. |

## Follow-up — Ranked falsifiable next strikes

1. **Paired causal replication:** pin code, weights, test split and selected direction/configs; compute per-problem improved/worsened counts and paired binomial confidence intervals, including both signs and preregistered strengths. Falsifier: a prespecified held-out setting has reliable positive net effect; would delimit the claimed counterexample rather than invalidate every negative setting.
2. **h23 matched-energy comparison:** use the existing W16-A prompts and exact intervention pipeline; compare probe/CAA directions against matched norm controls, reporting individual target/source flips and log odds. Falsifier: predictive direction reliably yields stronger matched-energy causal effects on a held-out panel. Tests transfer of the evaluation design, not ChainSearch's numerical result.
3. **Split and label audit:** reconstruct exact search labels for sampled states and check target/input overlap across splits, including BACK-heavy versus short traces. Falsifier: a label mismatch or prohibited overlap; distinguish target-disjoint from total structural independence.
