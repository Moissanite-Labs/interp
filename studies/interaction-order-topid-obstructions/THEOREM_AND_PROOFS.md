# Theorems and proofs

This file states each result, proves it in words, and names the Lean theorem that checks it. It also marks every step that Lean does not check. The library is in `lean/TopIdObstructions/`, in the namespace `I2`.

## 1. Setup

**Points and arrays.** A point is an assignment of 0 or 1 to each coordinate. Coordinates come from any index set. An array is a finite list of distinct points with nonzero weights. Write `pos L` for its number of positive weights.

**Order.** An array has order `k` if its weighted sum against every product of at most `k` distinct coordinates is zero. The empty product 1 is included. Lean defines this by slicing on coordinates. The theorem `ann_iff_monomials` shows that the two definitions agree.

**Constants.** Write `chi(x) = (-1)^(x1+...+xn)`. Let `B = 2^k`, `T = 5B/4` and `U = 11B/8`. Let `C_k = T` for `k = 2, 3` and `C_k = U` for `k >= 4`. In Lean `C_k` is `cap k`.

**Low degree and parity.** On an `n`-cube, an order-`k` array is `chi` times a polynomial of degree at most `n-k-1`. This is the standard swap of Walsh characters with their complements.

**Low-degree counting.** Let `r < n` and let `f` be a nonzero polynomial of degree at most `r` on the `n`-cube. Then `chi*f` is positive on at least `2^(n-r-1)` points. This is the one-sided bound below, applied to order `n-r-1`. In Lean it is `violators`, whose parameter is `r+1` and must be at most `n`.

The condition `r < n` is needed. For `n = r = 1` and `f(x) = 2x-1`, the product `chi*f` is `-1` at both corners. So it has no positive corner.

**Integer and real weights.** Lean works with integer weights. Section 8 transfers the results to real weights.

## 2. The one-sided bound

**Theorem 2.1.** A nonzero array of order `k` has at least `2^k` positive weights. Lean: `one_sided`.

This bound is known. See Kahle (2010) for marginal polytopes and Frankl and Pach (1983) for null designs.

**Proof.** Use induction on `k`. For `k = 0` the weights sum to zero and are not all zero, so one is positive. For `k >= 1` pick a coordinate that is not constant on the array.

Each of its two slices is nonempty and has order `k-1`. So each slice has at least `2^(k-1)` positive weights. The slices are disjoint. This proves the bound.

If no coordinate varies, all points agree. The array then has one point with nonzero weight, and its sum is not zero. This is impossible.

**Lemma 2.2 (pivots).** Let `L` be a nonzero array of order `j`. Either it has at least `2^(j+1)` positive weights, or some `j+1` coordinates have a nonzero marginal. Lean: `pivots`.

**Proof.** Take a smallest set of coordinates with a nonzero marginal. All smaller marginals vanish, so neighbouring cells carry opposite weights. The marginal is therefore a nonzero multiple of parity on that set.

The set has at least `j+1` members because all marginals on `j` coordinates vanish. If it has `j+2` or more, half of its cells are positive. Each positive cell holds a positive weight. This gives at least `2^(j+1)` of them.

## 3. The first gap

**Theorem 3.1.** Let `k >= 2` and let `L` be a nonzero array of order `k` with `pos L < T`. Then `L` has exactly `2^(k+1)` points, with weights `c` and `-c`. There are `k+1` pivot coordinates on which `L` is `c*chi`. Every other coordinate is constant on `L` or copies a pivot up to complement.

Lean: `gap` and `gap_shape`. The bound is sharp in every order by `sharp` and `sharp_good`. These build arrays with exactly `T` positive and `T` negative weights.

**Proof, step 1: pivots.** Since `2B > T`, Lemma 2.2 gives exactly `k+1` pivots. The marginal on them is `c*chi(u)` with `c` not zero. Call the cell over a pivot pattern `u` a fibre. The `B` fibres with positive total are the positive fibres. Each holds a positive weight.

**Step 2: split by one more coordinate `y`.** The part of fibre `u` with `y = 1` has total `chi(u)A(u)`. The other part has total `chi(u)(c-A(u))`. Fixing `y` lowers the order by one, so `A` has degree at most one.

**Step 3: the split is flat.** Suppose `A(u)` is neither 0 nor `c` for some `u`. The product `A(c-A)` is then a nonzero polynomial of degree at most two. Low-degree counting on `k+1` bits gives at least `B/4` fibres where it adds a positive weight beyond the `B` already found.

The total would reach `B + B/4 = T`, which is excluded. So `A` takes only the values 0 and `c`. An affine function with two values on the cube is constant or is one coordinate up to complement.

**Step 4: no hidden points.** If `A` is constant, the points with the wrong value of `y` form an array of order `k-1`. If it were nonempty it would add at least `B/2` positive weights to the `B` on the right side.

If `A` copies a pivot, consider the points where `y` and the pivot disagree. They split into two arrays of order `k-2`. If either were nonempty it would add at least `B/4` positive weights. Both cases contradict `pos L < T`.

So each remaining coordinate is a function of the pivots on the points of `L`. Two points in one fibre agree everywhere, so they are the same point. This proves the theorem.

## 4. The second gap

**Theorem 4.1.** Let `k >= 4` and let `L` be a nonzero array of order `k` with `pos L < U`. Then one of the following holds. In each case `L` is supported on the nonzero cells, and every other coordinate is constant or copies a used coordinate up to complement.

| Lean name | Bits used | Weight at `u`, up to scale and flips | Positive | Negative |
|---|---|---|---:|---:|
| `Row1` | `k+1` | `chi(u)` | `B` | `B` |
| `Row2` | `k+2` | `chi(u)(u1+u2+u3-1)` | `T` | `T` |
| `Row3` | `k+2` | `chi(u)(u1+u2+u3+u4-2)` | `T` | `T` |

Lean: `second_gap`, with `k = j+4` and the bound written as `11*2^(j+1)`. The converse, that each row has order `k`, is `row1_ann`, `row2_ann` and `row3_ann`. The endpoint `U` is attained by `chi(u)(u1+...+u5-2)`. That is `endpoint`.

No size is assumed for the ambient cube. For `m >= k+2` the three least positive counts are `B`, `T` and `U`. For `m = k+1` only the first row occurs.

### 4.1 Pivots and one split

Since `2B > U`, there are exactly `d = k+1 >= 5` pivots with marginal `c*chi(u)`. Fix one more coordinate `y` and define the affine function `A` as in Section 3. The marginal on the pivots and `y` is parity times an affine form in `k+2` bits. The coefficient of `y` in this form is `c` or `-c`, so it is not zero.

**Lemma 4.2 (six active bits).** Let `f` be affine on the 6-cube with six nonzero coefficients. Then `chi*f` is positive on at least 22 of the 64 corners. Lean: `VL_six`.

**Proof.** Flip coordinates so that every coefficient is positive. This may change the global sign, so both signs are treated. The proof lists 22 disjoint pairs of neighbouring corners. In each pair one corner is `u` and the other is `u` with one more bit set.

The function `f` strictly increases along the pair, and the parity signs at its ends are opposite. The pairs are oriented so that `chi*f` equals `-f` at the lower corner and `f` at the upper corner. If both were at most zero, `f` would not increase. So each pair holds a positive corner. The two lists are in `six_false` and `six_true`.

**Lemma 4.3 (more active bits).** With `n >= 6` active bits the count is at least `(22/64)*2^n`. Lean: `VL_active`.

**Proof.** Slice on one coordinate. Both halves are affine forms with `n-1` active bits. Add their counts.

For `n = k+2` this bound is `(11/32)*4B = U`. So at least one of the `k+2` bits is inactive.

### 4.2 At most four active bits

An inactive bit flips the parity and fixes the form. So the positive and negative counts agree. Each equals the number of nonzero values of the form on the other `k+1` bits.

**Lemma 4.4 (zeros).** Let an affine form on `n` bits have all coefficients nonzero. If `n >= 5`, it has at least `(22/32)*2^n` nonzero values. If two coefficients differ in absolute value, at least three quarters of its values are nonzero. Lean: `NZ_active` and `NZ_unequal`.

**Proof.** Take two coefficients with different absolute values and fix the other bits. The four values have at most one zero. This gives the second claim.

For `n = 5` the second claim gives 24 nonzero values unless all coefficients agree up to sign. In that case flip bits to make them equal. The value then depends only on the number of ones, so at most one layer is zero. The largest layer has 10 corners, which leaves 22. Larger `n` follows by slicing.

If five or more bits were active, the count would be at least `(22/32)*2B = U`. So at most four bits are active. The count is below `U`, so the share of nonzero values is below `11/16`. This is less than `3/4`, so all active coefficients agree up to sign.

The number of active bits now fixes the zero layer. With four active bits the middle layer vanishes and 10 of 16 values are nonzero. With three, one of the two middle layers vanishes and 5 of 8 are nonzero. With one or two active bits, half the values are nonzero.

**Lemma 4.5 (shape of a split).** Every split `A` is flat, meaning that it takes only the values 0 and `c`, or it is exceptional. An exceptional split has one of the forms below for literals `l` on distinct pivots, up to replacing `A` by `c-A`. Its marginal has exactly `T` positive cells. Lean: `shape`.

```
A = c*(l1 + l2)
A = c*(l1 + l2 + l3 - 1)
```

A literal is a coordinate or its complement. The first form comes from three active bits, counting `y`. The second comes from four. Flat splits come from one or two.

### 4.3 Exceptional splits coincide

**Lemma 4.6.** Any two exceptional splits of the same array are equal or complementary. Lean: `agree`.

**Proof.** Each positive fibre holds a positive weight. Each negative fibre where `A` is not 0 or `c` holds one more. Call the second set of fibres the event of `A`. It is described by the polynomial `A(c-A)` of degree two. By low-degree counting it has at least `B/4` members.

Together these are `T` positive weights. Fewer than `U - T = B/8` remain. Suppose the event of a second split `A'` is not inside the event of `A`. The part outside is described by one or two nonzero polynomials of degree at most three. Low-degree counting gives at least `B/8` further fibres. This is too many.

So the two events contain each other and are equal. For the first form the event says that two literals both equal 1. For the second form it says that three literals agree. An event of one form cannot equal one of the other, because the first fixes a pivot and the second does not.

The events are only seen on negative fibres. With at least five pivots this is enough to recover the literals. In the second form they are recovered up to a common complement, which is the change from `A` to `c-A`. This proves the lemma.

### 4.4 No hidden points

**Constant split.** The points on the wrong side of `y` form an array of order `k-1`. If nonempty it adds at least `B/2` positive weights to the `B` on the right side. This exceeds `U`. Lean: `hidden_const`.

**Split that copies a pivot.** Consider the points where `y` and the pivot disagree. If they occur in both directions, each direction is an array of order `k-2`, and together they add at least `B/2`. If they occur in one direction only, the indicator of disagreement is a difference of two coordinates on the points of `L`.

That indicator has degree one. So the disagreeing points form an array of order `k-1` and again add at least `B/2`. Both cases exceed `U`. Lean: `flat_coord`.

**Two exceptional coordinates.** Let `y` and `z` both be exceptional. By Lemma 4.6 we may flip `z` so that their splits agree. The two off-diagonal parts of a fibre, `y=1, z=0` and `y=0, z=1`, then have the same total `h(u)`. The function `h` describes an array of order `k-2`.

If `h` is not zero, it adds at least `B/4` positive weights to the `T` from the common split. If `h` is zero but an off-diagonal part is nonempty, that part is a nonzero array of order `k-2` and again adds at least `B/4`. Both exceed `U`. So `y` and `z` agree on every point of `L`. Lean: `duplicate` and `twins`.

**Conclusion.** The pivots and at most one exceptional coordinate determine every point of `L`. Without an exceptional coordinate, `L` is the first row. With one, it is the second or third row by Lemma 4.5. This proves Theorem 4.1.

### 4.5 The route Lean takes

The first draft of this proof bounded the count in Lemma 4.3 by averaging over maximal chains. It used the fact that the largest binomial coefficient in row `n-1`, divided by `2^(n-1)`, is at most `10/32`. It then classified the zero sets as antichains by Sperner's theorem.

The Lean proof replaces both steps. The 22 pairs replace the chain average and give the same constant, since `22/64 = 11/32`. Lemma 4.4 replaces the antichain step. The draft compared events through subspaces over two elements. Lean compares them through low-degree counting. The statements are unchanged.

### 4.6 Uniqueness on each support

**Theorem 4.7.** Let `k >= 2` and let `M` be a nonzero order-`k` array with fewer than `C_k` positive weights. Every order-`k` array supported inside the support of `M` is a multiple of `M`. Lean: `support_circuit`.

**Proof.** By Theorems 3.1 and 4.1 the support of `M` is known. Another array on it is parity times an affine form `f` on the same bits. For the first row `f` is constant, which settles it.

For the other rows `f` vanishes on the zero layer of `M`. Changing an inactive bit stays inside that layer, so `f` ignores inactive bits. Swapping two active bits stays inside the layer, so the active coefficients agree. The layer then fixes the constant term. Lean: `rigid_const`, `rigid3` and `rigid4`.

The endpoint array with five active bits has the same property by the same argument. Lean: `rigid5`.

### 4.7 Categorical factors

Suppose each factor has a finite alphabet. Say that an array has order `k` if it sums to zero against every function of at most `k` factors. Encode a level of a factor by its indicator. Lean: `cann_iff` shows that the two notions of order agree.

**Theorem 4.8.** Let `k >= 2` and take a nonempty array of order `k`, with nonzero weights and fewer than `C_k` positive ones. Then the encoded array is one of the listed rows. Each factor uses at most two levels on the support. Lean: `categorical` and `two_levels`.

The empty array has no positive weights and is not a listed row, so it must be excluded.

**Proof.** The first claim is the Boolean theorem applied to the encoding. For the second, suppose a factor uses three levels. Each level is a slice of order `k-1` with at least `B/2` positive weights. The total is at least `3B/2`, which exceeds `C_k`.

### 4.8 Small orders

| Order | Fact | Lean |
|---|---|---|
| `k = 1` | Two different rays share the positive points 0 and 7 | `order_one_break` |
| `k = 2` | `chi(x)(s-2)` and `chi(x)(s-3)` on 4 bits share 5 positive points | `shared_sizes` |
| `k = 3` | The same pair on 5 bits shares 10 positive points | `shared_sizes` |
| `k = 4` | The same pair on 6 bits shares 22 positive points | `shared_sizes` |

Here `s = x1+...+xn`. The factors `s-2` and `s-3` have the same sign except at `s = 2` and `s = 3`. Neither array is positive there. So the positive points agree, by `shared_positive`. The arrays are different by `shared_rays`. So the size limit for a unique ray is sharp for `k` of 2, 3 and 4.

The constant `11/8` also cannot be raised for all `k >= 4` at once, because the case `k = 4` meets it.

## 5. Corollary 2: small non-faces

**Corollary 5.1.** Let `k >= 2` and let `Y` be a set of fewer than `C_k` points of a cube. The points of `Y` span a face of the order-`k` marginal polytope exactly when no listed array has all its positive points in `Y`.

The listed arrays are the first row for `k` of 2 and 3, and all three rows for `k >= 4`.

**Proof.** A face exists exactly when some function of order `k` is zero on `Y` and positive off `Y`. By the alternative of Gordan this fails exactly when some order-`k` array is nonpositive off `Y` and nonzero there. Every array with its positive points in `Y` has fewer than `C_k` of them, so it is listed.

A listed array has at least `2B` points, and `2B > C_k`. So it always has a negative point outside `Y`. This proves both directions.

Lean checks the array side. The theorem `small_nonface` says that arrays positive only inside `Y` exist exactly when listed ones do, and that none lies inside `Y`. The theorem `face_no_array` shows that a supporting function rules out such arrays. The existence of the supporting function is the quoted Gordan step.

## 6. Theorem 3: recognition and repair

### 6.1 Setting

Let `P` be a finite set of observed points. Each point has a winning token. Let `W_i` be the points won by token `i`. An explanation of order `k` gives each token a score of order `k` such that the winner is strictly ahead at every observed point.

**Certificate.** A certificate assigns to each token an order-`k` array on `P`. The array of token `i` is at least 0 on `W_i` and at most 0 elsewhere. The arrays sum to zero at every point and are not all zero. In Lean this is `Cert`.

**Theorem 6.1.** If a certificate exists, no explanation exists. Lean: `cert_blocks`.

**Proof.** Pair each token's array with its score and add. Each array has order `k`, so the total is zero. At each point the positive mass sits on the winner and equals the negative mass on the losers. A strict winner makes the contribution of the point positive wherever the mass is not zero. The total would be positive, which is impossible.

The converse is Gordan's alternative for the finite system of winner-minus-loser inequalities. It is quoted, not checked in Lean.

### 6.2 One ray per token

**Theorem 6.2.** Let `k >= 2` and let token `i` win fewer than `C_k` points. Then any two nonzero order-`k` arrays with the sign pattern of token `i` are positive multiples of each other. Lean: `single_ray`.

**Proof.** Their sum has the same sign pattern, so nothing cancels. Its positive points lie in `W_i`, so there are fewer than `C_k`. By Theorem 4.7 both arrays are multiples of the sum. The signs make the multiples positive.

So each token has one ray `v_i` or none. Lean takes a choice of rays as given data, called `Rays`. A token without a ray gets the zero array. Finding the rays is a finite rational computation.

### 6.3 Balance

**Graph.** Draw an edge from `i` to `j` if `v_i` is negative at some point where `v_j` is positive. A core group is a set `Q` of tokens with three properties. No edge leaves it. It is strongly connected. Some positive multiples of its rays sum to zero at every point. In Lean this is `Comp`.

The core of `Q` is the set of points where some ray of `Q` is positive.

**Theorem 6.3.** Assume each token wins fewer than `C_k` points and `k >= 2`. A certificate exists exactly when a core group exists. Lean: `recognition`.

**Proof.** By Theorem 6.2 a certificate is a family of multipliers `l_i >= 0` with the sum of `l_i*v_i` equal to zero at every point. Lean: `cert_sol`. Call a token active if `l_i > 0`.

At a point where an active ray is negative, some active ray must be positive. Only the winner can be positive there. So every edge out of an active token ends at an active token. Lean: `no_leak` and `closed`.

Now take a set `R` of active tokens that no edge leaves. Restrict the multipliers to `R`. At a point won by a token of `R`, the dropped terms are at most zero. So the restricted sum is at least the full sum, which is zero. At any other point no ray of `R` is positive. None is negative either, since the edge would lead to an active winner outside `R`.

So the restricted sum is never negative. Each ray sums to zero over all points, so the restricted sum has total zero. It therefore vanishes everywhere. So the restriction is again a solution. Lean: `restrict`. It also follows that no edge enters `R` from an active token outside. Lean: `no_inflow`.

Take the set reached from one active token. It is such an `R`. Choosing it as small as possible gives a strongly connected set. This is a core group. Lean: `component`. The converse is immediate, by `comp_cert`.

**Theorem 6.4.** Assume rays with the sign patterns above. The core groups are pairwise disjoint and so are their cores. Within one group the multipliers are unique up to a positive factor. Removing a group from a solution leaves a solution. Lean: `comp_eq`, `cores_disjoint`, `comp_unique` and `complement`.

**Proof.** Two groups that share a token contain everything reachable from it, so they are equal. Each point has one winner, so different groups have disjoint cores.

For uniqueness take two solutions on one group. Subtract the largest multiple of the second that keeps the first nonnegative. Some multiplier becomes zero. The rest is still a solution, and its active set is closed under edges. Strong connection makes the active set empty.

So every solution is a unique nonnegative combination of the core groups. The certificates form a cone with one ray for each group.

### 6.4 The unweighted case

**Theorem 6.5.** Assume `k >= 2`, that each token wins fewer than `C_k` points, and that every ray has entries only -1, 0 and 1. Then a certificate exists exactly when the rays of some nonempty set of tokens sum to zero at every point. At each point where one of these rays is negative, exactly one of them is positive and exactly one is negative. Lean: `partition_iff` and `partition_tiles`.

**Proof.** In a solution the multiplier cannot decrease along an edge, because the receiver must cancel the sender. In a strongly connected set it is constant. Lean: `comp_unit`. When fewer than `T` points are won, Theorem 3.1 shows that every ray has this form after scaling. Lean: `unit_ray`.

**The size limit is needed.** Take `k = 2` on the 4-cube and let the parity of the first three bits name the winner, 0 for even and 1 for odd. Each token wins 8 points, which is more than `C_2 = 5`. Let `A` and `B` be that parity sign, `A` on the half where the fourth bit is 0 and `B` on the other half.

Then `A` is a valid ray for token 0 and `-B` is a valid ray for token 1. No nonempty set of these two rays sums to zero, yet `(A, -A)` is a certificate. Without the limit a token can have several rays, and a fixed choice can miss the certificate.

### 6.5 Exact repair

**Theorem 6.6.** Assume each token wins fewer than `C_k` points and `k >= 2`. Let `h` be the number of core groups.

| Part | Statement |
|---|---|
| Recognition | An explanation exists exactly when `h = 0` |
| Repair | The least number of winners to change is `h` |
| Packing | The largest number of disjoint observed sets without an explanation is `h` |
| Weights | With a nonnegative cost for each point, the least total cost of a deleted set is the sum over groups of the cheapest point in the core |

**Proof of the lower bounds.** The core of a group has no explanation by itself. Lean: `core_obstructs`. So any set of points outside which the scores are right must hit each core. Lean: `errors_hit`. The cores are disjoint, so at least `h` points are needed, and the weighted bound follows. Lean: `repair_lower`, `repair_count` and `relabel_count`.

**Proof of the upper bounds.** Delete one point from each core. A certificate on the remaining points extends by zero to all of `P`. It would contain a whole core group, but a point of that core is gone. So no certificate remains. Lean: `deletion` proves that a deleted set removes all certificates exactly when it hits every core.

Gordan's alternative now gives strict scores on the remaining points. Change the constants of the scores slightly so that no deleted point is tied. Give each deleted point the token that wins there. This changes at most `h` winners. Both of these steps are outside Lean.

**Proof for packing.** A set without an explanation has a certificate, so it contains a core. Disjoint sets contain different cores. This gives at most `h` disjoint sets, and the cores themselves give `h`.

## 7. Theorem 4: limits of the repair theorem

### 7.1 Two tokens, repair two, packing one

Number the points of the 4-cube by integers, with bit 0 the least significant. The first token wins `{0, 8, 13, 14}` and the second wins `{1, 4, 10, 12}`. For order `k` add `k-1` bits `z`. Observe all choices of `z`, and swap the two winners when `chi(z) = -1`. Each token wins `2B` points. Lean: `table` and `table_size`.

**Theorem 7.1.** For every `k >= 1` this table needs exactly two repairs, and any two sets without an explanation share a point. Lean: `two_label`.

The three obstructions are the squares below, multiplied by `chi(z)`.

| Positive | Negative |
|---|---|
| 0, 13 | 1, 12 |
| 8, 14 | 10, 12 |
| 0, 14 | 4, 10 |

**Obstructions.** In each row the two sides have the same coordinate sums, so the square has order 1. Multiplying by `chi(z)` raises the order by `k-1`. Lean: `sq_obst`. The squares meet in pairs at 12, 0 and 10. No point lies in all three. Lean: `sq_meet`.

**At least two repairs.** One changed point would have to lie in all three obstructions. No point does. Lean: `two_needed`.

**Packing one.** No nonzero array of order `k+1` lives on the table. Lean: `rank_full`. So every order-`k` array on it is `chi(z)` times an order-1 array `m` on the eight base points. Lean: `complete`.

The array `m` lies in the span of the three squares. The points 13, 8 and 4 each belong to one square only. The sign pattern makes all three coefficients nonnegative. So every obstruction contains one of the squares, and any two of them meet. Lean: `packing_one`. By Gordan's alternative a set without an explanation carries an obstruction, so two such sets share a point.

**Two repairs suffice.** Give the second token the score zero. Let `a`, `b` and `c` be bits 0, 1 and 2. Give the first token this score.

```
chi(z)*(-3 + 2a + 2b + 2c)
  + 4*(1 - a - b - c + ac + bc)*(chi(z) - 2^(k-1)*[z = 0])
```

The last bracket has degree at most `k-2`, because its top coefficient cancels. For `k = 1` it is zero. So the score has order `k`. Lean: `best_order`. It is wrong only at the base points 0 and 8 with `z = 0`. Lean: `two_enough`.

This table is partial. The result says nothing about tables that list every corner.

### 7.2 The number of tokens in a contradiction

**Theorem 7.2.** Let `k <= m`. A certificate on at most `2^m` points in which every token is active has at most `2^(m-k)` tokens. Lean: `token_law` and `cube_size`.

**Proof.** Each active array is nonzero of order `k`, so it has at least `2^k` positive points. Those points are won by its token. The winning sets are disjoint. Divide.

For tables this means that a contradiction on `m` switches always restricts to at most `2^(m-k)` tokens. To see this, keep the active tokens and the points they win. At a point won by an inactive token no array is positive, so all arrays vanish there.

### 7.3 The Gray cycle

Let `r = m-k >= 1`. List the corners of the `r`-cube in reflected Gray order `g_0, ..., g_(N-1)` with `N = 2^r`. Neighbours in this cyclic list differ in one bit. Lean: `gray_cycle`, with `gray_idx` and `idx_gray` showing that each corner appears once.

**The table.** Split the `m` bits into `g` and `w`, with `w` of length `k`. At the corner `(g_i, w)` the winner is token `i` if `chi(w) = 1` and token `i-1` otherwise, taken around the cycle. Lean: `win`. There are `N` tokens and each wins `2^k` corners.

**Theorem 7.3.** This table has no order-`k` explanation. Lean: `gray_blocks`.

**Proof.** For a score `s` let `a(s, g)` be the alternating sum of `s(g, w)` over `w`. If `s` has order `k` and `g` and `g'` differ in one bit, then `a(s, g) = a(s, g')`. This is because the two copies form a face of dimension `k+1`. Lean: `face`.

Compare tokens `i` and `i-1` at `g_i`. Token `i` leads where `chi(w) = 1` and token `i-1` leads where `chi(w) = -1`. So `a(s_i, g_i) > a(s_(i-1), g_i)`. By the face identity `a(s_(i-1), g_i) = a(s_(i-1), g_(i-1))`. The numbers `a(s_i, g_i)` would increase strictly around a cycle. This is impossible.

**Theorem 7.4.** For `k >= 1`, delete any one corner of this table. The remaining corners have an order-`k` explanation. Lean: `gray_restore`.

**Proof.** Ask for winning margin 1 at each kept corner and margin `1 - 2^m` at the deleted corner. The margins then sum to zero over the whole cube. At each `g_i` the margin is shared between tokens `i` and `i-1`, which are the only two active there.

Let `e` be the unit mass at `w = 0`. Set `b_0 = 0`, and let `b_(i+1)` be `b_i` plus the sum of the margins at `g_i`. At its first corner `g_i`, token `i` receives the margins plus `b_i*e`. At its last corner `g_(i+1)` it receives `-b_(i+1)*e`. The last carry is zero, so the cycle closes.

The entries of each token sum to zero. Multiply them by `chi(w)`, with one sign at `g_i` and the other at `g_(i+1)`. The result is a function on a face of dimension `k+1` whose top coefficient is zero. So it has degree at most `k`.

Extend the function to the whole cube by ignoring the fixed bits. Then subtract a large multiple of the number of fixed bits that are violated. That number has degree one, and `k >= 1`. At each kept corner the winner now leads its neighbour by its margin and leads all other tokens by the penalty.

## 8. Steps outside Lean

**Real weights.** Let `mu` be a nonzero real array of order `k` with support `S`. The arrays of order `k` on `S` form the solution space of a linear system with rational coefficients. Rational solutions are dense in it. So some rational solution has the same signs as `mu`. Clear denominators to get an integer array.

That array has the same positive and negative counts as `mu`, so Theorems 2.1, 3.1 and 4.1 apply to it.

Now assume also that `k >= 2` and that `mu` has fewer than `C_k` positive weights. By Theorem 4.7 its support carries a space of integer arrays of dimension one. The rank of a rational system is the same over the reals. So `mu` is a real multiple of the listed array.

The second step fails without the limit. For `k = 2` the array `chi(x)(x1+2*x2+4*x3+8*x4)` is nonzero at every corner of the 4-cube except 0, so it has 7 or 8 positive weights. Its support carries every `chi*f` with `f` linear and `f(0) = 0`. That space has dimension 4.

**Gordan alternative.** For finitely many vectors, either some linear functional is strictly positive on all of them, or some nonzero nonnegative combination of them is zero. The scores of order `k` form a finite-dimensional space once the observed points are fixed. All coefficients here are rational, so a certificate can be taken with integer weights.

**Continuity.** A strict inequality on finitely many points survives a small change of the constants. Such a change can be chosen to break any finite set of ties.

**Search for rays.** The existence of a choice of rays is a finite case split over the tokens. Lean states the theorems for any valid choice. The Python verifier computes one exactly in each shipped table.

## 9. Finite computations

These are exact computations on finite cases. They support the statements above and do not replace the proofs.

| Computation | Result |
|---|---|
| Oriented circuits at `(m,k) = (4,2)` | 280, with positive sizes 4, 5 and 7 |
| Oriented circuits at `(5,3)` | 6,508, with positive sizes 8 and 10 to 15, and none of size 9 |
| Affine forms on 6 bits with weights up to 6, `k = 4` | Positive sizes below 22 are 16 and 20 |
| Tables at `(3,1)` up to token names | 4,140, of which 1,466 have certificates |
| Tables that pass every pairwise test and still fail | 126 of those 4,140 |
| Four-point sets at `(4,2)` | 1,780 faces and 40 non-faces |
| Two-token table, `k = 1` to `6` | Null space of dimension 3, repair 2, packing 1 |
| Gray cycles for `1 <= k < m <= 8` | 28 cases and 3,076 single deletions |

**A failed guess.** An early draft guessed that every positive count below `3B/2` has the form `B` or `3*2^(k-1) - 2^i`. This is false. The array `chi(x)(w.x - t)` gives counterexamples.

| `k` | Weights `w` | `t` | Positive | Negative |
|---:|---|---:|---:|---:|
| 5 | 2,2,2,2,3,3,3 | 8 | 45 after a sign change | 70 |
| 6 | 0,1,1,1,1,1,1,1 | 3 | 93 | 93 |
| 7 | 0,0,1,1,1,1,1,1,1 | 3 | 186 | 186 |

**A smaller table.** The three-token table `00122101` on three switches, with tokens 0, 1 and 2, also needs two repairs with packing one. It has four minimal obstructions, on the corners `2345`, `1346`, `1256` and `023467`. The first three already force two repairs.

## 10. Relation to earlier work

The bare bound `2^k` is known. The question here is what lies above it when only the positive points are counted.

**Gray (November 2026)** proves the gap conjecture for integral trades with repeated blocks. The volume is half the `l1` norm and must be below `2^(t+1)`. The proof needs integer entries, because it reduces modulo two. Theorems 3.1 and 4.1 need neither integer entries nor any bound on the negative points or on the `l1` norm.

**Kaneko (December 2026)** treats arrays on exactly `t+2` bits with integer entries, `D(0) = 0` and volume at most `3*2^(t-1)`. Theorem 4.1 covers every ambient dimension `m >= k+2`, real entries and a one-sided bound. Theorem 4.8 covers categorical alphabets.

**Ghorbani, Kamali, Khosrovshahi and Krotov (2020)** and **Krotov (2018)** study volumes of simple and small integral trades. Earlier results on minimum trades are due to Frankl and Pach (1983), Hwang (1986) and Mahmoodian and Soltankhah (1992). The integral proofs use the low weights of Reed-Muller codes from Kasami and Tokura (1970).

**Kahle (2010)** and **Rauh, Kahle and Ay (2011)** give the lower bound and a general facial test for marginal polytopes. They do not list the small circuits. **Valyuzhenich (2024)** bounds the total support, not one side of it. **Hirao, Imamura and Nozaki (2026)** treat null designs on spheres.

**Methods.** Scott (1964) gives cancellation conditions for additive orders. Barnes, Hoffman and Rothblum (1992) study separable partitions. Aspnes, Beigel, Furst and Rudich (1994) count errors of voting polynomials. Gleeson and Ryan (1990) and Amaldi, Pfetsch and Trotter (2003) study minimal infeasible systems. For general systems, repair can exceed packing. Theorem 6.6 gives a class where they agree.

The additive diagnostic extended here is in Section 4.1 of `papers/value-brake-bit-allocation/paper.md`. Full references are in `README.md`.

## 11. Open questions

For `k >= 5`, can two different rays share fewer than `3B/2` positive points? The pair used at `k = 4` loses its common positive points when one more parity bit is added.

What is the smallest largest class size at which packing drops below repair? It is at least `C_k` by Theorem 6.6 and at most `2B` by Theorem 7.1. Tables that list every corner may behave differently.
