# Interaction order and top-ID tables: support gaps, circuits and exact repair

Take a table that records which token wins at each corner of an ablation experiment. This study decides when additive or bounded-order scores can explain that table, and how many entries must change when they cannot. The answer is exact for tables where each token wins few corners.

The proofs are in `THEOREM_AND_PROOFS.md`. A Lean 4.36.0 library checks the combinatorial core. A separate Python program recomputes every shipped witness with integers and fractions.

## The question

An ablation switches `m` components on or off. A score has interaction order `k` if it is a sum of terms that each depend on at most `k` switches. At each observed corner the token with the highest score wins.

Section 4.1 of `papers/value-brake-bit-allocation/paper.md` in this repository uses swaps of winners across a diagonal to rule out additive scores. That is the case `k = 1`. This study extends the diagnostic to every order `k`. It makes no claim about the live model.

The tool is a signed array that sums to zero against every function of order `k`. We call it an order-`k` array. Such an array on the winning corners is what blocks an explanation. So we ask how few positive entries it can have.

## Results

Write `B = 2^k`, `T = 5B/4` and `U = 11B/8`. Write `chi(x)` for the parity sign of `x`. Write `C_k` for the cap, which is `T` when `k` is 2 or 3 and `U` when `k >= 4`.

**Theorem 1, first gap.** For `k >= 2`, a nonzero order-`k` array has exactly `B` positive entries or at least `T`. Below `T` it is a parity array on a cube of dimension `k+1`. This holds in every ambient dimension.

**Theorem 1, second gap.** For `k >= 4`, a nonzero order-`k` array with fewer than `U` positive entries is one of three forms, up to scaling and symmetry. The value `U` is attained. No bound is placed on the negative entries.

| Form | Bits used | Positive entries | Negative entries |
|---|---|---:|---:|
| `chi(x)` | `k+1` | `B` | `B` |
| `chi(x)(x1+x2+x3-1)` | `k+2` | `T` | `T` |
| `chi(x)(x1+x2+x3+x4-2)` | `k+2` | `T` | `T` |
| `chi(x)(x1+...+x5-2)`, the endpoint | `k+2` | `U` | `U` |

**Corollary 2.** Let `Y` be a set of fewer than `C_k` corners. Then `Y` fails to span a face of the order-`k` marginal polytope exactly when it contains the positive part of a listed array.

**Theorem 3.** Suppose each token wins fewer than `C_k` observed corners. Then each token has at most one obstruction ray. The table has an order-`k` explanation exactly when no closed group of tokens passes a finite balance test. If `h` groups pass, the least number of changed winners is `h`, and so is the largest number of disjoint obstructions.

**Theorem 4, two tokens.** For every `k >= 1` there is a partial table with two tokens that needs two repairs although no two of its obstructions are disjoint. So the size limit in Theorem 3 cannot be dropped.

**Theorem 4, many tokens.** For `1 <= k < m`, a minimal contradiction on `m` switches involves at most `2^(m-k)` tokens. A reflected Gray cycle reaches this number. Deleting any one corner of that table makes it explainable.

## What each engine covers

Four engines are used. The table says which one carries which claim.

| Claim | Lean library | `KernelAudit.lean` | Python, finite cases | External argument |
|---|---|---|---|---|
| Theorem 1, first gap, `k >= 2` | Proved for integer arrays | Signature locked | Census at `(4,2)` and `(5,3)` | Real to integer weights |
| Theorem 1, second gap, `k >= 4` | Proved for integer arrays | Signature locked | Weight box at `k = 4` | Real to integer weights |
| Finite categorical factors | Proved for integer arrays | Signature locked | Not needed | Real to integer weights |
| Circuits, endpoint, small-`k` limits | Proved | Signature locked | Ranks and counts | Real to integer weights |
| Corollary 2, array side | Proved | Signature locked | 1,820 facial tests at `(4,2)` | None |
| Corollary 2, a face exists | Not proved | Not covered | Same 1,820 tests | Gordan alternative |
| Theorem 3, one ray per token | Proved | Signature locked | Six tables at `(5,2)` | None |
| Theorem 3, certificate test and core structure | Proved, with the rays given | Signature locked | Six tables at `(5,2)` | None |
| Theorem 3, repair at least `h` | Proved | Signature locked | `h = 0` to `4` | None |
| Theorem 3, repair at most `h` | Hitting criterion proved | Signature locked | `h = 0` to `4` | Gordan and continuity |
| Theorem 4, two tokens, all `k` | Repair proved, both bounds. Packing proved for obstruction arrays | Signature locked | `k = 1` to `6` | Gordan, to pass from sets to arrays |
| Theorem 4, token bound | Proved | Signature locked | `m <= 8` | Gordan, for the wording on tables |
| Theorem 4, Gray cycle and deletions | Proved, both directions | Signature locked | 28 cases and 3,076 deletions | None |

**Lean library.** It imports only the Lean core `Init`. It has 13 modules and 436 theorems. Each theorem uses at most the axioms `propext` and `Quot.sound`. There is no `Classical.choice`, no `sorry` and no Mathlib.

**`KernelAudit.lean`.** This file is not part of the proof library. It says `import Lean` and is a program that inspects the library. It checks the module list, all 2,240 constants, the axioms of each one, the exact form of 286 core constants and 75 headline statements. It also fixes the order of the lines in `Check.lean` and the priority of the one instance that the library registers.

**Python.** The generator and the verifier share no code. All arithmetic is on integers and `Fraction`. The verifier rejects any source file that could produce a binary floating-point number.

## Steps outside Lean

**Real weights.** The Lean arrays have integer weights. A real array satisfies a rational linear system, so a rational array with the same signs exists. Scaling gives an integer array with the same support. When the array is nonzero, `k >= 2` and fewer than `C_k` entries are positive, that support carries a one-dimensional space of arrays. So the real array is then a multiple of the listed one.

**Gordan alternative.** Either strict scores exist or a certificate made of signed arrays exists. Lean proves that a certificate rules out scores. The other direction is the classical theorem of Gordan and is quoted, not formalized.

**Continuity.** After a repair, corners with changed winners may be tied. A small change of the constants breaks the ties and keeps the strict wins. This step is also outside Lean.

**Finding the rays.** Lean takes the ray of each token as given data. Finding it is a finite rational search. Python does that search in the shipped cases.

## Shipped witnesses

| File in `data/` | Content |
|---|---|
| `i2_circuit_census.json`, `.csv` | 280 oriented circuits at `(m,k) = (4,2)` and 6,508 at `(5,3)`. Positive sizes at `(5,3)` start 8, 10. No circuit has 9. |
| `i2_partitions_3_1.json` | All 4,140 tables on three switches for `k = 1`, up to token names. 2,674 have scores and 1,466 have certificates. |
| `i2_witness_3_1.json` | A four-token table where each pair of tokens is explainable and the whole is not. |
| `i2_feasible_5_2.json` | Eight tokens at `(5,2)`. Each has a local ray, yet explicit integer scores explain the table. |
| `i2_repair_tables.json` | Six tables at `(5,2)` with `h = 0` to `4`, repairs and weighted deletions. |
| `i2_lifted_squares.json` | The two-token table for `k = 1` to `6`, with rank proofs and two-error scores. |
| `i2_gray_cycles.json` | Gray-cycle tables for all `1 <= k < m <= 8`. |
| `i2_facial_4_2.json` | All 1,820 four-corner sets at `(4,2)`: 1,780 faces and 40 non-faces. |
| `i2_rays.json` | Pairs of rays with the same positive part, at sizes 5, 10 and 22, and the break at `k = 1`. |
| `i2_spectrum.json` | Arrays with 45, 93 and 186 positive entries. They refute a guessed list of possible sizes. |
| `i2_verdict.json` | Input for the vendored counterfactual harness, written from the verifier output. |
| `i2_lean_axioms_receipt.txt` | Axioms used by each of the 436 theorems. |

Three shortcuts look sound and fail. The pairwise test misses 126 of the 4,140 small tables. Finding a local obstruction for each token does not make a table impossible, as the `(5,2)` table shows. Counting disjoint obstructions gives too few repairs on the two-token table. The verdict file runs each shortcut on tables chosen to expose it, and each scores zero there.

The verdict covers 139 tables, and no table is counted twice. The generator writes only raw witnesses. The verifier computes every score in the verdict from checks that it runs itself. It also transforms the scores in four ways, moving the table with them where needed, and checks that every new score keeps its interaction order.

## Running the checks

```
./r4.sh
```

This runs offline on a CPU. It needs `bash`, `python3`, `shasum` and the Lean toolchain named in `lean/lean-toolchain`. It takes several minutes, mostly for the cold Lean build and the kernel replay. The last line of a good run is `R4_ALL_CHECKS_PASSED`.

The script refuses to start if the bundle holds a symlink, an old `lean/.lake`, an unlisted file or a changed file. It leaves the bundle as it found it.

To run the parts alone:

```
python3 -I -B src/verify_i2_topid.py
python3 -I -B src/verify_i2_topid.py --fault-test
cd lean && lake build
```

The verifier compares every file with `SHA256SUMS` and with its own list of names. It returns 1 when a check fails and 2 when an input file is missing or empty. Run it before `lake build`, or remove `lean/.lake` first.

To rebuild the witnesses and the verdict, run these from the bundle directory, then renew `SHA256SUMS`:

```
python3 -I -B src/generate_i2_witnesses.py
python3 -I -B src/verify_i2_topid.py --emit-verdict > data/i2_verdict.json
```

The fault run plants 168 faults of 130 kinds. Each must be rejected with its own error kind. Each has a clean twin that must pass through the same function.

## Limits

The size cap in Theorem 3 is a real restriction. Tables where some token wins `C_k` corners or more need the general linear program.

A table is a set of winners at distinct corners with a fixed tie rule. Shared parameters across prompts are not modelled.

For `k` of 2, 3 and 4 the cap for a single ray is sharp. For `k >= 5` we do not know whether two different rays can share fewer than `3B/2` wins. We also do not know the smallest class size at which packing drops below repair.

## Prior work

A search of the literature found no match for Theorems 1, 3 and 4 or for Corollary 2 in the forms stated here. That search is not peer review. The bare bound of `2^k` positive entries is known and is not claimed.

The two closest papers are recent, and both treat integral arrays of bounded volume.

| Source | What it proves | How this study differs |
|---|---|---|
| J. Gray, "The gaps conjecture for trades with repeated blocks", Zenodo preprint, November 2026, 10.5281/zenodo.24600981 | Integral trades of volume below `2^(t+1)` have volumes `2^(t+1) - 2^j` | It needs integer entries and a bound on both signs. Here entries are real and only the count of positive points is bounded. Negative points and the `l1` norm are free. |
| S. Kaneko, "When does one extra bit suffice? Reconstruction from low-order binary marginals up to permutation", Zenodo preprint, December 2026, 10.5281/zenodo.25471573 | Integral arrays on exactly `t+2` bits, with `D(0) = 0` and volume at most `3*2^(t-1)` | Here every ambient dimension `m >= k+2` is covered. Entries are real, the bound is one-sided, and categorical alphabets are allowed. |
| E. Ghorbani, S. Kamali, G. B. Khosrovshahi and D. S. Krotov, "On the volumes and affine types of trades", Electron. J. Combin. 27(1), P1.29, 2020, 10.37236/8367, arXiv:1810.02296 | Volumes and affine types of simple trades, and small integral trades for `t` of 1 and 2 | Volume counts both signs together and arrays are integral. |
| D. S. Krotov, "On the gaps of the spectrum of volumes of trades", J. Combin. Des. 26(3), 119-126, 2018, 10.1002/jcd.21592, arXiv:1811.00015 | Gaps in the volumes of simple trades up to `2.5*2^t` | Simple trades have entries 0, 1 and -1. Here weights are arbitrary. |
| T. Kahle, "Neighborliness of marginal polytopes", Beitr. Algebra Geom. 51(1), 45-56, 2010, arXiv:0809.0786 | The one-sign lower bound `2^k` and the resulting neighborliness | We start from this bound and describe what lies above it. |
| J. Rauh, T. Kahle and N. Ay, "Support sets in exponential families and oriented matroid theory", Int. J. Approx. Reason. 52(5), 613-626, 2011, 10.1016/j.ijar.2011.01.013, arXiv:0906.5462 | A general facial test through oriented circuits | It does not list the circuits with few positive points. |
| A. Valyuzhenich, "Optimal functions with spectral constraints in hypercubes", Discrete Math. 347, 113816, 2024, arXiv:2303.10995 | Least total support under spectral constraints | Total support, not one-sided support. |
| M. Hirao, K. Imamura and H. Nozaki, "Null designs and switching in polynomial spaces", arXiv:2611.16178, 2026 | Null designs on spheres and lifted parity trades | No second gap on the cube. |

The remaining sources supply background results and methods.

| Source | Role |
|---|---|
| P. Frankl and J. Pach, "On the number of sets in a null t-design", Eur. J. Combin. 4(1), 21-23, 1983, 10.1016/s0195-6698(83)80004-3 | Least size of a null design |
| H. L. Hwang, "On the structure of (v,k,t) trades", J. Statist. Plann. Inference 13, 179-191, 1986, 10.1016/0378-3758(86)90131-X | Structure of minimum trades |
| E. S. Mahmoodian and N. Soltankhah, "On the existence of (v,k,t) trades", Australas. J. Combin. 6, 279-291, 1992 | First gap for trade volumes |
| T. Kasami and N. Tokura, IEEE Trans. Inform. Theory 16(6), 752-759, 1970, 10.1109/tit.1970.1054545 | Low weights of Reed-Muller codes, used in the integral case |
| D. Scott, J. Math. Psych. 1, 233-247, 1964 | Cancellation conditions for additive measurement |
| E. R. Barnes, A. J. Hoffman and U. G. Rothblum, Math. Program. 54, 69-86, 1992, 10.1007/bf01586042 | Separable partitions and partition polytopes |
| J. Aspnes, R. Beigel, M. Furst and S. Rudich, Combinatorica 14, 135-148, 1994, 10.1007/bf01215346 | Voting polynomials and error counts |
| J. Gleeson and J. Ryan, ORSA J. Comput. 2(1), 61-63, 1990 | Minimal infeasible subsystems |
| E. Amaldi, M. E. Pfetsch and L. E. Trotter, Math. Program. 95, 533-554, 2003 | Maximum feasible subsystems and hitting sets |
| Moissanite-Labs/interp, `papers/value-brake-bit-allocation/paper.md`, Section 4.1 | The additive winner-swap diagnostic extended here |

## Provenance

`data/i2_tandem_provenance.json` records the two rounds of drafting and the models that took part. `data/i2_ant_router_log.json` is a five-field summary of the planning log: the digest of the task, the route, the model, the time, and the fact that the task was not changed. The time is the file time of the full log, which is not included. The verifier pins both files. The Lean library, the checkers and these documents came later and are not covered by that record.

Regular Codex gpt-6.2-sol wrote no part of the proofs, code or text. It audited the first version from a clean room, and this version repairs the defects it reported.

`vendor/counterfactual_harness/` is an unmodified copy of a separate package under its own MIT licence. Its 12 files are pinned by digest. Its sandbox code uses clock times and random file names. The grading used here runs in its exact mode.
