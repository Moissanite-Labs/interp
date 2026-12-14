import SpectralPhaseObstruction.IntArith

/-!
# Exact Lipschitz Control-Plane Perturbation Cap Theorem & Rank-1 Blowup Witness

Pure-`Init` (zero-axiom) formalization of the complementary control-plane bound
required alongside spatial low-pass filtering:
- Arbitrary-dimension Frobenius operator norm bound `||A h||_2^2 <= ||A||_F^2 ||h||_2^2`.
- Exact radial ball projection specification `RadialCapWitness` (contraction + cap)
  with constructive witnesses for both interior (`||u|| <= R`) and boundary-scaled
  (`||u|| > R`) projections.
- Exact multiplicative non-explosion theorem for
  `h' = h + gamma * proj_{||u|| <= R}(A h)`:
  `||(d_g d_L) h + (g d_L) v||_2^2 <= (d_g d_L + g l)^2 ||h||_2^2`,
  i.e. `||h'||_2 <= (1 + gamma * L) ||h||_2`.
- Exact additive radial cap theorem `||h'||_2 <= ||h||_2 + gamma * R` holding
  even when `||A||_op` is arbitrarily large.
- Exact `T`-layer geometric envelope `(1 + gamma * L)^T`.
- Constructive universally quantified unbounded rank-1 blowup counterexample when
  the radial cap is omitted (`forall M, exists k, ||h'|| > M ||h||`), and exact
  proof that enabling the radial cap collapses the entire rank-1 family to a
  uniform constant norm independent of `k`.
-/

namespace SpectralPhaseObstruction

/-- Natural exponentiation (defined explicitly to avoid any axiom-bearing library lemmas). -/
def natPow (base : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => base * natPow base n

theorem natPow_zero (b : Nat) : natPow b 0 = 1 := rfl
theorem natPow_succ (b n : Nat) : natPow b (n + 1) = b * natPow b n := rfl

theorem zVecScale_length (k : Nat) : ∀ u : List ZInt, (zVecScale k u).length = u.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (zVecScale_length k xs)

theorem zVecScale_mul_eqv (a b : Nat) :
    ∀ u : List ZInt, zVecScale (a * b) u = zVecScale a (zVecScale b u)
  | [] => rfl
  | x :: xs => by
      show zScale (a * b) x :: zVecScale (a * b) xs =
           zScale a (zScale b x) :: zVecScale a (zVecScale b xs)
      rw [zVecScale_mul_eqv a b xs]
      unfold zScale
      rw [NatAlg.mul_assoc_own a b x.pos, NatAlg.mul_assoc_own a b x.neg]

theorem zMatVec_length (rows : List (List ZInt)) (h : List ZInt) :
    (zMatVec rows h).length = rows.length := by
  induction rows with
  | nil => rfl
  | cons _ rs ih => exact congrArg Nat.succ ih

-- ============================================================================
-- Section 1: Arbitrary-Dimension Matrix Operator / Frobenius Bound
-- ============================================================================

/-- Exact Frobenius-norm operator bound in arbitrary finite dimension:
`||A h||_2^2 <= ||A||_F^2 * ||h||_2^2`. -/
theorem zMatVec_normSq_le_frob :
    ∀ (rows : List (List ZInt)) (h : List ZInt),
      zNormSq (zMatVec rows h) ≤ zMatFrobSq rows * zNormSq h
  | [], _ => by
      show 0 ≤ 0 * zNormSq _
      rw [Nat.zero_mul]
      exact Nat.le_refl 0
  | r :: rs, h => by
      show zSq (zDot r h) + zNormSq (zMatVec rs h) ≤ (zNormSq r + zMatFrobSq rs) * zNormSq h
      rw [NatAlg.add_mul_own]
      exact NatAlg.add_le_add_own (zDot_cs_le r h) (zMatVec_normSq_le_frob rs h)

-- ============================================================================
-- Section 2: Exact Radial-Ball Projection Cap Witness
-- ============================================================================

/-- Exact algebraic witness that `v = proj_{||u|| <= R}(u)` is a radial-ball
projection of `u` with radius `R`: preserves dimension, is origin-contractive
(`||v||_2 <= ||u||_2`), and enforces the explicit cap `||v||_2 <= R`. -/
structure RadialCapWitness (u v : List ZInt) (R : Nat) : Prop where
  hlen : v.length = u.length
  hcontract : zNormSq v ≤ zNormSq u
  hcap : zNormSq v ≤ R * R

/-- Interior branch (`||u||_2 <= R`): identity projection satisfies `RadialCapWitness`. -/
theorem radialCap_of_inside (u : List ZInt) (R : Nat) (h : zNormSq u ≤ R * R) :
    RadialCapWitness u u R :=
  ⟨rfl, Nat.le_refl _, h⟩

/-- Boundary-scaled branch (`||u||_2 > R`): any rational contraction factor `alpha / beta`
with `alpha <= beta` and `alpha^2 ||u||_2^2 <= beta^2 R^2` yields an exact
cleared-denominator `RadialCapWitness` on `beta * u` with radius `beta * R`. -/
theorem radialCap_of_scaled (u : List ZInt) (R alpha beta : Nat)
    (h_ab : alpha ≤ beta)
    (h_cap : alpha * alpha * zNormSq u ≤ beta * beta * (R * R)) :
    RadialCapWitness (zVecScale beta u) (zVecScale alpha u) (beta * R) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [zVecScale_length, zVecScale_length]
  · rw [zNormSq_scale alpha u, zNormSq_scale beta u]
    exact NatAlg.mul_le_mul_right_own (zNormSq u) (Nat.mul_le_mul h_ab h_ab)
  · rw [zNormSq_scale alpha u, NatAlg.pow_nat_mul_sq beta R]
    exact h_cap

-- ============================================================================
-- Section 3: Exact Residual Control-Plane Perturbation Non-Explosion
-- ============================================================================

/-- Exact multiplicative non-explosion theorem for a Lipschitz-bounded residual
control-plane step `h' = h + (g / d_g) * v` where `||v||_2 <= (l / d_L) ||h||_2`
(cleared denominator: `d_L^2 ||v||_2^2 <= l^2 ||h||_2^2`):
`||(d_g d_L) h + (g d_L) v||_2^2 <= (d_g d_L + g l)^2 ||h||_2^2`,
i.e. `||h'||_2 <= (1 + gamma * L) ||h||_2`. -/
theorem control_plane_multiplicative_nonexplosion
    (g d_g l d_L : Nat) (h v : List ZInt)
    (hlen : v.length = h.length)
    (hop : d_L * d_L * zNormSq v ≤ l * l * zNormSq h) :
    zNormSq (zVecAdd (zVecScale (d_g * d_L) h) (zVecScale (g * d_L) v)) ≤
      (d_g * d_L + g * l) * (d_g * d_L + g * l) * zNormSq h := by
  let w := zVecScale d_L v
  have hw_len : h.length = w.length := by
    rw [zVecScale_length d_L v]
    exact Eq.symm hlen
  have hw_norm : zNormSq w ≤ l * l * zNormSq h := by
    change zNormSq (zVecScale d_L v) ≤ l * l * zNormSq h
    rw [zNormSq_scale d_L v]
    exact hop
  have hcs : zSq (zDot h w) ≤ (l * zNormSq h) * (l * zNormSq h) := by
    have h1 := zDot_cs_le h w
    have h2 : zNormSq h * zNormSq w ≤ zNormSq h * (l * l * zNormSq h) :=
      NatAlg.mul_le_mul_left_own (zNormSq h) hw_norm
    have h3 : zNormSq h * (l * l * zNormSq h) = (l * zNormSq h) * (l * zNormSq h) := by
      rw [NatAlg.pow_nat_mul_sq l (zNormSq h),
          NatAlg.mul_left_comm_own (zNormSq h) (l * l) (zNormSq h)]
    exact Nat.le_trans h1 (by rw [← h3]; exact h2)
  have hcomb := zNormSq_lincomb_le (d_g * d_L) g (l * zNormSq h) h w hw_len hcs
  have hscale_eq : zVecScale (g * d_L) v = zVecScale g w := zVecScale_mul_eqv g d_L v
  rw [hscale_eq]
  have hstep1 :
      (d_g * d_L) * (d_g * d_L) * zNormSq h + g * g * zNormSq w + 2 * (d_g * d_L) * g * (l * zNormSq h) ≤
      (d_g * d_L) * (d_g * d_L) * zNormSq h + g * g * (l * l * zNormSq h) + 2 * (d_g * d_L) * g * (l * zNormSq h) :=
    NatAlg.add_le_add_own
      (NatAlg.add_le_add_own (Nat.le_refl _) (NatAlg.mul_le_mul_left_own (g * g) hw_norm))
      (Nat.le_refl _)
  have hfactor :
      (d_g * d_L) * (d_g * d_L) * zNormSq h + g * g * (l * l * zNormSq h) + 2 * (d_g * d_L) * g * (l * zNormSq h) =
      (d_g * d_L + g * l) * (d_g * d_L + g * l) * zNormSq h := by
    let A := d_g * d_L
    let B := g * l
    let E := zNormSq h
    change A * A * E + g * g * (l * l * E) + 2 * A * g * (l * E) = (A + B) * (A + B) * E
    have hB2 : g * g * (l * l * E) = B * B * E := by
      rw [← NatAlg.mul_assoc_own (g * g) (l * l) E, ← NatAlg.pow_nat_mul_sq g l]
    have h2AB : 2 * A * g * (l * E) = 2 * A * B * E := by
      rw [← NatAlg.mul_assoc_own (2 * A * g) l E, NatAlg.mul_assoc_own (2 * A) g l]
    have hexp : (A + B) * (A + B) = A * A + B * B + 2 * A * B := by
      rw [Nat.mul_add, NatAlg.add_mul_own, NatAlg.add_mul_own, Nat.mul_comm B A,
          Nat.add_assoc (A * A), ← Nat.add_assoc (A * B) (A * B) (B * B),
          Nat.add_comm (A * B + A * B) (B * B), ← Nat.add_assoc,
          ← Nat.two_mul (A * B), ← NatAlg.mul_assoc_own 2 A B]
    rw [hB2, h2AB, hexp, NatAlg.add_mul_own, NatAlg.add_mul_own]
  exact Nat.le_trans hcomb (by rw [← hfactor]; exact hstep1)

/-- Full combined theorem for `h' = h + gamma * proj_{||u|| <= R}(A h)` with
Frobenius-bounded operator `||A||_F <= l / d_L` and radial projection cap `R`. -/
theorem control_plane_frob_radial_nonexplosion
    (g d_g l d_L R : Nat) (A : List (List ZInt)) (h v : List ZInt)
    (hrows : A.length = h.length)
    (hfrob : d_L * d_L * zMatFrobSq A ≤ l * l)
    (hproj : RadialCapWitness (zMatVec A h) v R) :
    zNormSq (zVecAdd (zVecScale (d_g * d_L) h) (zVecScale (g * d_L) v)) ≤
      (d_g * d_L + g * l) * (d_g * d_L + g * l) * zNormSq h := by
  have hlen : v.length = h.length := by
    rw [hproj.hlen, zMatVec_length A h, hrows]
  have hop : d_L * d_L * zNormSq v ≤ l * l * zNormSq h := by
    have h1 : d_L * d_L * zNormSq v ≤ d_L * d_L * zNormSq (zMatVec A h) :=
      NatAlg.mul_le_mul_left_own (d_L * d_L) hproj.hcontract
    have h2 : d_L * d_L * zNormSq (zMatVec A h) ≤ d_L * d_L * (zMatFrobSq A * zNormSq h) :=
      NatAlg.mul_le_mul_left_own (d_L * d_L) (zMatVec_normSq_le_frob A h)
    have h3 : d_L * d_L * (zMatFrobSq A * zNormSq h) ≤ l * l * zNormSq h := by
      rw [← NatAlg.mul_assoc_own (d_L * d_L) (zMatFrobSq A) (zNormSq h)]
      exact NatAlg.mul_le_mul_right_own (zNormSq h) hfrob
    exact Nat.le_trans h1 (Nat.le_trans h2 h3)
  exact control_plane_multiplicative_nonexplosion g d_g l d_L h v hlen hop

/-- Exact additive radial-cap bound independent of operator norm `||A||_op`:
if `||h||_2 <= H` and `||v||_2 <= R`, then `||d_g h + g v||_2 <= d_g H + g R`
(i.e. `||h'||_2 <= ||h||_2 + gamma * R`). -/
theorem control_plane_additive_cap
    (g d_g H R : Nat) (h v : List ZInt)
    (hlen : h.length = v.length)
    (hh : zNormSq h ≤ H * H)
    (hv : zNormSq v ≤ R * R) :
    zNormSq (zVecAdd (zVecScale d_g h) (zVecScale g v)) ≤
      (d_g * H + g * R) * (d_g * H + g * R) := by
  have hcs : zSq (zDot h v) ≤ (H * R) * (H * R) := by
    rw [NatAlg.pow_nat_mul_sq H R]
    exact Nat.le_trans (zDot_cs_le h v) (Nat.mul_le_mul hh hv)
  have hcomb := zNormSq_lincomb_le d_g g (H * R) h v hlen hcs
  have hstep :
      d_g * d_g * zNormSq h + g * g * zNormSq v + 2 * d_g * g * (H * R) ≤
      d_g * d_g * (H * H) + g * g * (R * R) + 2 * d_g * g * (H * R) :=
    NatAlg.add_le_add_own
      (NatAlg.add_le_add_own
        (NatAlg.mul_le_mul_left_own (d_g * d_g) hh)
        (NatAlg.mul_le_mul_left_own (g * g) hv))
      (Nat.le_refl _)
  have hfactor :
      d_g * d_g * (H * H) + g * g * (R * R) + 2 * d_g * g * (H * R) =
      (d_g * H + g * R) * (d_g * H + g * R) := by
    let A := d_g * H
    let B := g * R
    have hA2 : d_g * d_g * (H * H) = A * A := Eq.symm (NatAlg.pow_nat_mul_sq d_g H)
    have hB2 : g * g * (R * R) = B * B := Eq.symm (NatAlg.pow_nat_mul_sq g R)
    have h2AB : 2 * d_g * g * (H * R) = 2 * A * B := by
      rw [NatAlg.mul_assoc_own 2 d_g g, NatAlg.mul_assoc_own 2 (d_g * g) (H * R),
          NatAlg.mul_assoc_own 2 A B]
      apply congrArg (2 * ·)
      rw [NatAlg.mul_assoc_own d_g g (H * R), NatAlg.mul_left_comm_own g H R,
          ← NatAlg.mul_assoc_own d_g H (g * R)]
    rw [hA2, hB2, h2AB]
    change A * A + B * B + 2 * A * B = (A + B) * (A + B)
    apply Eq.symm
    rw [Nat.mul_add, NatAlg.add_mul_own, NatAlg.add_mul_own, Nat.mul_comm B A,
        Nat.add_assoc (A * A), ← Nat.add_assoc (A * B) (A * B) (B * B),
        Nat.add_comm (A * B + A * B) (B * B), ← Nat.add_assoc,
        ← Nat.two_mul (A * B), ← NatAlg.mul_assoc_own 2 A B]
  exact Nat.le_trans hcomb (by rw [← hfactor]; exact hstep)

/-- Exact `T`-layer multi-step geometric non-explosion envelope:
if every layer satisfies `D^2 * E(t+1) <= B^2 * E(t)`, then
`(D^T)^2 * E(T) <= (B^T)^2 * E(0)` (corresponding to `||h_T|| <= (1 + gamma L)^T ||h_0||`). -/
theorem control_plane_multistep_envelope (D B : Nat) (E : Nat → Nat)
    (hstep : ∀ t : Nat, D * D * E (t + 1) ≤ B * B * E t) :
    ∀ T : Nat, (natPow D T * natPow D T) * E T ≤ (natPow B T * natPow B T) * E 0
  | 0 => by
      show (1 * 1) * E 0 ≤ (1 * 1) * E 0
      exact Nat.le_refl _
  | T + 1 => by
      have ih := control_plane_multistep_envelope D B E hstep T
      have hs := hstep T
      have hL : (natPow D (T + 1) * natPow D (T + 1)) * E (T + 1) =
          (natPow D T * natPow D T) * (D * D * E (T + 1)) := by
        rw [natPow_succ, NatAlg.pow_nat_mul_sq D (natPow D T),
            NatAlg.mul_assoc_own (D * D) (natPow D T * natPow D T) (E (T + 1)),
            NatAlg.mul_left_comm_own (D * D) (natPow D T * natPow D T) (E (T + 1))]
      have hR : (natPow B (T + 1) * natPow B (T + 1)) * E 0 =
          (B * B) * ((natPow B T * natPow B T) * E 0) := by
        rw [natPow_succ, NatAlg.pow_nat_mul_sq B (natPow B T),
            NatAlg.mul_assoc_own (B * B) (natPow B T * natPow B T) (E 0)]
      have h1 : (natPow D T * natPow D T) * (D * D * E (T + 1)) ≤
                (natPow D T * natPow D T) * (B * B * E T) :=
        NatAlg.mul_le_mul_left_own (natPow D T * natPow D T) hs
      have h2 : (natPow D T * natPow D T) * (B * B * E T) =
                (B * B) * ((natPow D T * natPow D T) * E T) :=
        NatAlg.mul_left_comm_own (natPow D T * natPow D T) (B * B) (E T)
      have h3 : (B * B) * ((natPow D T * natPow D T) * E T) ≤
                (B * B) * ((natPow B T * natPow B T) * E 0) :=
        NatAlg.mul_le_mul_left_own (B * B) ih
      rw [hL, hR]
      exact Nat.le_trans h1 (by rw [h2]; exact h3)

-- ============================================================================
-- Section 4: Unbounded Rank-1 Blowup Without Radial Cap & Exact Cap Collapse
-- ============================================================================

/-- Unit probe vector `h0 = [1, 0]` with `||h0||_2^2 = 1`. -/
def unitProbe2 : List ZInt := [zOne, zZero]

/-- Rank-1 operator family `A_k = [[k, 0], [0, 0]]` with `||A_k||_F^2 = k^2`. -/
def rank1Mat (k : Nat) : List (List ZInt) :=
  [[zOfNat k, zZero], [zZero, zZero]]

/-- Uncapped control-plane update `d_g * h0 + g * (A_k h0)` (no radial cap). -/
def rank1UncappedStep (g d_g k : Nat) : List ZInt :=
  zVecAdd (zVecScale d_g unitProbe2) (zVecScale g (zMatVec (rank1Mat k) unitProbe2))

/-- Radially capped perturbation vector `[R, 0]` for `A_k h0` when `k >= R`. -/
def rank1CappedPerturb (R : Nat) : List ZInt := [zOfNat R, zZero]

/-- Radially capped control-plane update `d_g * h0 + g * proj_{||u|| <= R}(A_k h0)`. -/
def rank1CappedStep (g d_g R : Nat) : List ZInt :=
  zVecAdd (zVecScale d_g unitProbe2) (zVecScale g (rank1CappedPerturb R))

theorem unitProbe2_normSq : zNormSq unitProbe2 = 1 := rfl

theorem rank1Mat_frobSq (k : Nat) : zMatFrobSq (rank1Mat k) = k * k := by
  show zSq (zOfNat k) + (zSq zZero + 0) + ((zSq zZero + (zSq zZero + 0)) + 0) = k * k
  rw [zSq_ofNat k, zSq_zero, Nat.add_zero]

theorem rank1Mat_apply_normSq (k : Nat) :
    zNormSq (zMatVec (rank1Mat k) unitProbe2) = k * k := by
  have hrow0 : zEqv (zDot [zOfNat k, zZero] unitProbe2) (zOfNat k) := by
    show ((k * 1 + 0) + 0) + 0 = k + ((k * 0 + 0) + 0)
    rw [Nat.mul_one, Nat.mul_zero, Nat.add_zero]
  have hrow1 : zEqv (zDot [zZero, zZero] unitProbe2) zZero := rfl
  show zSq (zDot [zOfNat k, zZero] unitProbe2) + (zSq (zDot [zZero, zZero] unitProbe2) + 0) = k * k
  rw [zEqv_zSq hrow0, zEqv_zSq hrow1, zSq_ofNat k, zSq_zero, Nat.add_zero]

/-- Exact squared norm of the uncapped rank-1 update:
`||d_g h0 + g A_k h0||_2^2 = (d_g + g k)^2`. -/
theorem rank1_uncapped_normSq_exact (g d_g k : Nat) :
    zNormSq (rank1UncappedStep g d_g k) = (d_g + g * k) * (d_g + g * k) := by
  have hrow0 : zEqv (zDot [zOfNat k, zZero] unitProbe2) (zOfNat k) := by
    show ((k * 1 + 0) + 0) + 0 = k + ((k * 0 + 0) + 0)
    rw [Nat.mul_one, Nat.mul_zero, Nat.add_zero]
  have h0 : zEqv (zAdd (zScale d_g zOne) (zScale g (zDot [zOfNat k, zZero] unitProbe2)))
                 (zOfNat (d_g + g * k)) := by
    have h1 : zEqv (zScale d_g zOne) (zOfNat d_g) := by
      show d_g * 1 + 0 = d_g + d_g * 0
      rw [Nat.mul_one, Nat.mul_zero, Nat.add_zero]
    have h2 : zEqv (zScale g (zDot [zOfNat k, zZero] unitProbe2)) (zOfNat (g * k)) :=
      zEqv_zScale g hrow0
    exact zEqv_trans (zEqv_zAdd h1 h2) (zEqv_symm (zOfNat_add d_g (g * k)))
  have h1 : zEqv (zAdd (zScale d_g zZero) (zScale g (zDot [zZero, zZero] unitProbe2))) zZero := by
    show (d_g * 0 + g * 0) + 0 = 0 + (d_g * 0 + g * 0)
    rw [Nat.mul_zero, Nat.mul_zero]
  show zSq (zAdd (zScale d_g zOne) (zScale g (zDot [zOfNat k, zZero] unitProbe2))) +
       (zSq (zAdd (zScale d_g zZero) (zScale g (zDot [zZero, zZero] unitProbe2))) + 0) =
       (d_g + g * k) * (d_g + g * k)
  rw [zEqv_zSq h0, zEqv_zSq h1, zSq_ofNat (d_g + g * k), zSq_zero, Nat.add_zero]

/-- Explicit unbounded rank-1 blowup counterexample when the radial cap is omitted:
for EVERY positive step `g / d_g` and EVERY finite amplification target `M`,
there exists a rank-1 operator `A_k` causing `||h'||_2 > M * ||h0||_2`. -/
theorem rank1_uncapped_unbounded_blowup (g d_g M : Nat) (hg : 0 < g) (hd : 0 < d_g) :
    ∃ k : Nat, (M * d_g) * (M * d_g) * zNormSq unitProbe2 < zNormSq (rank1UncappedStep g d_g k) := by
  refine ⟨M * d_g, ?_⟩
  rw [unitProbe2_normSq, Nat.mul_one, rank1_uncapped_normSq_exact g d_g (M * d_g)]
  have hge1 : 1 ≤ g := hg
  have hgk : M * d_g ≤ g * (M * d_g) := by
    have h := NatAlg.mul_le_mul_right_own (M * d_g) hge1
    rw [Nat.one_mul] at h
    exact h
  have hlt : M * d_g < d_g + g * (M * d_g) := by
    have h1 : 1 + M * d_g ≤ d_g + g * (M * d_g) := NatAlg.add_le_add_own hd hgk
    rw [Nat.add_comm 1 (M * d_g)] at h1
    exact h1
  have hle_sq : (M * d_g + 1) * (M * d_g + 1) ≤ (d_g + g * (M * d_g)) * (d_g + g * (M * d_g)) :=
    Nat.mul_le_mul hlt hlt
  have hstrict : (M * d_g) * (M * d_g) < (M * d_g + 1) * (M * d_g + 1) := by
    have hexp : (M * d_g + 1) * (M * d_g + 1) = (M * d_g) * (M * d_g) + (2 * (M * d_g) + 1) := by
      rw [Nat.mul_succ, NatAlg.add_mul_own, Nat.one_mul, Nat.two_mul, Nat.add_assoc, Nat.add_assoc]
    rw [hexp]
    exact NatAlg.add_le_add_own (Nat.le_refl _) (Nat.succ_le_succ (Nat.zero_le (2 * (M * d_g))))
  exact Nat.lt_of_lt_of_le hstrict hle_sq

/-- Valid radial-cap witness for the rank-1 family whenever `R <= k`. -/
theorem rank1_radial_cap_witness (k R : Nat) (hRk : R ≤ k) :
    RadialCapWitness (zMatVec (rank1Mat k) unitProbe2) (rank1CappedPerturb R) R := by
  have hc_norm : zNormSq (rank1CappedPerturb R) = R * R := by
    show zSq (zOfNat R) + (zSq zZero + 0) = R * R
    rw [zSq_ofNat R, zSq_zero, Nat.add_zero]
  refine ⟨rfl, ?_, ?_⟩
  · rw [hc_norm, rank1Mat_apply_normSq k]
    exact Nat.mul_le_mul hRk hRk
  · rw [hc_norm]
    exact Nat.le_refl _

/-- Enabling the radial cap collapses the entire unbounded rank-1 blowup family
to a uniform constant norm `(d_g + g R)^2`, completely independent of `k`. -/
theorem rank1_radial_cap_uniform_bound (g d_g R : Nat) :
    zNormSq (rank1CappedStep g d_g R) = (d_g + g * R) * (d_g + g * R) := by
  have h0 : zEqv (zAdd (zScale d_g zOne) (zScale g (zOfNat R))) (zOfNat (d_g + g * R)) := by
    have h1 : zEqv (zScale d_g zOne) (zOfNat d_g) := by
      show d_g * 1 + 0 = d_g + d_g * 0
      rw [Nat.mul_one, Nat.mul_zero, Nat.add_zero]
    have h2 : zEqv (zScale g (zOfNat R)) (zOfNat (g * R)) := by
      show g * R + 0 = g * R + g * 0
      rw [Nat.mul_zero, Nat.add_zero]
    exact zEqv_trans (zEqv_zAdd h1 h2) (zEqv_symm (zOfNat_add d_g (g * R)))
  have h1 : zEqv (zAdd (zScale d_g zZero) (zScale g zZero)) zZero := by
    show (d_g * 0 + g * 0) + 0 = 0 + (d_g * 0 + g * 0)
    rw [Nat.mul_zero, Nat.mul_zero]
  show zSq (zAdd (zScale d_g zOne) (zScale g (zOfNat R))) +
       (zSq (zAdd (zScale d_g zZero) (zScale g zZero)) + 0) =
       (d_g + g * R) * (d_g + g * R)
  rw [zEqv_zSq h0, zEqv_zSq h1, zSq_ofNat (d_g + g * R), zSq_zero, Nat.add_zero]

end SpectralPhaseObstruction
