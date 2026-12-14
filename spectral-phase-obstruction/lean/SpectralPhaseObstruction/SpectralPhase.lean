import SpectralPhaseObstruction.HaarBox2D

/-!
# Exact Spectral Phase-Only Obstruction Theorem & Low-Pass Survival Witness

Pure-`Init` (zero-axiom) formalization of the structural barrier between
linear isotropic spatial/frequency low-pass defenses and phase-only spectral
perturbations (honestly citing `arXiv:2609.00788` as prior art):
- Rational Pythagorean half-angle rotations `(c, s) = ((q^2 - p^2)/D, 2pq/D)`
  with `D = q^2 + p^2` satisfying `C^2 + S^2 = D^2`.
- Exact per-bin and arbitrary radial-weighted power-spectrum invariance
  (`|Y_k|^2 = |X_k|^2`), proving zero distinguishability for every radial energy
  detector and every isotropic magnitude low-pass filter.
- Exact chordal spatial divergence identity
  `||Y_k - X_k||^2 = 2(1 - c_k)|X_k|^2 = (4 t_k^2 / (1 + t_k^2)) |X_k|^2 > 0`
  for every `t_k != 0`, universal `<= 4 |X_k|^2` ceiling, exact `90°`
  orthogonality (`2 |X_k|^2`), and exact `200%` amplitude inversion (`4 |X_k|^2`)
  at `theta_k = pi`.
- Exact rotation composition closure (tangent addition law).
- Constructive strictly low-frequency 2D quadrature witness (`quadStrip`) whose
  `LH = HL = HH = 0` everywhere, whose 4-macro-column DFT power spectrum is
  identically invariant at every bin, and whose phase-perturbed difference
  passes `box2x2` with `100%` survival (`0%` attenuation, `0` residual).
-/

namespace SpectralPhaseObstruction

structure SpecBin where
  re : ZInt
  im : ZInt

def binEqv (x y : SpecBin) : Prop := zEqv x.re y.re ∧ zEqv x.im y.im
def binZero : SpecBin := ⟨zZero, zZero⟩
def binAdd (x y : SpecBin) : SpecBin := ⟨zAdd x.re y.re, zAdd x.im y.im⟩
def binSub (x y : SpecBin) : SpecBin := ⟨zSub x.re y.re, zSub x.im y.im⟩
def binNeg (x : SpecBin) : SpecBin := ⟨zNeg x.re, zNeg x.im⟩
def binScale (k : Nat) (x : SpecBin) : SpecBin := ⟨zScale k x.re, zScale k x.im⟩

def binPower (x : SpecBin) : Nat := zSq x.re + zSq x.im
def binDistSq (x y : SpecBin) : Nat := binPower (binSub x y)
def binDot (x y : SpecBin) : ZInt := zAdd (zMul x.re y.re) (zMul x.im y.im)

/-- Cleared-denominator rational Pythagorean rotation parameters for `t = p / q`. -/
def pythDen (p q : ZInt) : Nat := zSq q + zSq p
def pythCos (p q : ZInt) : ZInt := zSub (zMul q q) (zMul p p)
def pythSin (p q : ZInt) : ZInt := zMul (zOfNat 2) (zMul p q)

/-- Cleared-denominator rotation `D * R(theta) * x` for `t = tan(theta/2) = p / q`. -/
def pythRot (p q : ZInt) (x : SpecBin) : SpecBin :=
  ⟨ zSub (zMul (pythCos p q) x.re) (zMul (pythSin p q) x.im),
    zAdd (zMul (pythSin p q) x.re) (zMul (pythCos p q) x.im) ⟩

/-- Exact `theta = pi` phase inversion (`c = -1, s = 0`). -/
def phaseInvert (x : SpecBin) : SpecBin := binNeg x

def specWeightedPower : List Nat → List SpecBin → Nat
  | [], _ => 0
  | _, [] => 0
  | w :: ws, x :: xs => w * binPower x + specWeightedPower ws xs

def specPhaseRotate (p q : ZInt) (xs : List SpecBin) : List SpecBin :=
  xs.map (pythRot p q)

def specPhaseInvert (xs : List SpecBin) : List SpecBin :=
  xs.map phaseInvert

/-- Heterogeneous per-bin rotation weighted power with bin-wise parameter list. -/
def specHeteroRotPower : List (Nat × ZInt × ZInt × SpecBin) → Nat
  | [] => 0
  | (w, p, q, x) :: rest => w * binPower (pythRot p q x) + specHeteroRotPower rest

def specHeteroOrigPower : List (Nat × ZInt × ZInt × SpecBin) → Nat
  | [] => 0
  | (w, p, q, x) :: rest =>
      w * ((pythDen p q * pythDen p q) * binPower x) + specHeteroOrigPower rest

theorem binEqv_power {x y : SpecBin} (h : binEqv x y) : binPower x = binPower y := by
  unfold binPower
  rw [zEqv_zSq h.1, zEqv_zSq h.2]

theorem binPower_scale (k : Nat) (x : SpecBin) : binPower (binScale k x) = k * k * binPower x := by
  unfold binPower binScale
  rw [zSq_scale, zSq_scale, Nat.mul_add]

theorem binPower_neg (x : SpecBin) : binPower (binNeg x) = binPower x := by
  unfold binPower binNeg
  rw [zSq_neg, zSq_neg]

-- ============================================================================
-- Section 1: Pythagorean Unit Circle & Exact Power-Spectrum Invariance
-- ============================================================================

private def pEnv (p q a b : ZInt) : Nat → ZInt
  | 0 => p | 1 => q | 2 => a | _ => b

private def ep : ZPoly.ZExpr := ZPoly.ZExpr.var 0
private def eq_ : ZPoly.ZExpr := ZPoly.ZExpr.var 1
private def ea : ZPoly.ZExpr := ZPoly.ZExpr.var 2
private def eb : ZPoly.ZExpr := ZPoly.ZExpr.var 3
private def eC : ZPoly.ZExpr := ZPoly.ZExpr.sub (ZPoly.ZExpr.mul eq_ eq_) (ZPoly.ZExpr.mul ep ep)
private def eS : ZPoly.ZExpr := ZPoly.ZExpr.mul (ZPoly.ZExpr.const (zOfNat 2)) (ZPoly.ZExpr.mul ep eq_)
private def eD : ZPoly.ZExpr := ZPoly.ZExpr.add (ZPoly.ZExpr.mul eq_ eq_) (ZPoly.ZExpr.mul ep ep)
private def pSq (e : ZPoly.ZExpr) : ZPoly.ZExpr := ZPoly.ZExpr.mul e e

private theorem zEqv_ofNat_pythDen (p q : ZInt) :
    zEqv (zOfNat (pythDen p q)) (zAdd (zMul q q) (zMul p p)) :=
  zEqv_trans (zOfNat_add _ _) (zEqv_zAdd (zEqv_ofNat_zSq q) (zEqv_ofNat_zSq p))

private theorem zEqv_ofNat_binPower (x : SpecBin) :
    zEqv (zOfNat (binPower x)) (zAdd (zMul x.re x.re) (zMul x.im x.im)) :=
  zEqv_trans (zOfNat_add _ _) (zEqv_zAdd (zEqv_ofNat_zSq x.re) (zEqv_ofNat_zSq x.im))

/-- Exact rational Pythagorean unit-circle identity: `C^2 + S^2 = D^2`. -/
theorem pyth_unit_circle (p q : ZInt) :
    zSq (pythCos p q) + zSq (pythSin p q) = pythDen p q * pythDen p q := by
  apply zOfNat_inj
  have hL : zEqv (zOfNat (zSq (pythCos p q) + zSq (pythSin p q)))
                 (zAdd (zMul (pythCos p q) (pythCos p q)) (zMul (pythSin p q) (pythSin p q))) :=
    zEqv_trans (zOfNat_add _ _) (zEqv_zAdd (zEqv_ofNat_zSq _) (zEqv_ofNat_zSq _))
  have hR : zEqv (zOfNat (pythDen p q * pythDen p q))
                 (zMul (zAdd (zMul q q) (zMul p p)) (zAdd (zMul q q) (zMul p p))) :=
    zEqv_trans (zOfNat_mul _ _) (zEqv_zMul (zEqv_ofNat_pythDen p q) (zEqv_ofNat_pythDen p q))
  have hP : zEqv (ZPoly.evalExpr (pEnv p q zZero zZero) (ZPoly.ZExpr.add (pSq eC) (pSq eS)))
                 (ZPoly.evalExpr (pEnv p q zZero zZero) (pSq eD)) :=
    ZPoly.zPoly_eqv (pEnv p q zZero zZero) _ _ rfl
  exact zEqv_trans hL (zEqv_trans hP (zEqv_symm hR))

/-- Exact per-bin power-spectrum invariance: `|D * R(theta) X_k|^2 = D^2 * |X_k|^2`. -/
theorem pythRot_power_invariant (p q : ZInt) (x : SpecBin) :
    binPower (pythRot p q x) = (pythDen p q * pythDen p q) * binPower x := by
  have hb := zSq_brahmagupta (pythCos p q) (pythSin p q) x.re x.im
  unfold binPower pythRot
  rw [hb, pyth_unit_circle p q]

theorem phaseInvert_power_invariant (x : SpecBin) :
    binPower (phaseInvert x) = binPower x :=
  binPower_neg x

/-- Exact radial power-spectrum invariance for ANY isotropic radial weight mask `ws`. -/
theorem spec_radial_power_invariant (p q : ZInt) :
    ∀ (ws : List Nat) (xs : List SpecBin),
      specWeightedPower ws (specPhaseRotate p q xs) =
        (pythDen p q * pythDen p q) * specWeightedPower ws xs
  | [], _ => Eq.symm (Nat.mul_zero _)
  | _ :: _, [] => Eq.symm (Nat.mul_zero _)
  | w :: ws, x :: xs => by
      show w * binPower (pythRot p q x) + specWeightedPower ws (specPhaseRotate p q xs) =
           (pythDen p q * pythDen p q) * (w * binPower x + specWeightedPower ws xs)
      rw [pythRot_power_invariant p q x, spec_radial_power_invariant p q ws xs, Nat.mul_add,
          NatAlg.mul_left_comm_own w (pythDen p q * pythDen p q) (binPower x)]

/-- Exact per-bin heterogeneous radial power invariance (independent angle `theta_k` per bin). -/
theorem spec_heterogeneous_radial_power_invariant :
    ∀ items : List (Nat × ZInt × ZInt × SpecBin),
      specHeteroRotPower items = specHeteroOrigPower items
  | [] => rfl
  | (w, p, q, x) :: rest => by
      show w * binPower (pythRot p q x) + specHeteroRotPower rest =
           w * ((pythDen p q * pythDen p q) * binPower x) + specHeteroOrigPower rest
      rw [pythRot_power_invariant p q x, spec_heterogeneous_radial_power_invariant rest]

/-- Exact isotropic low-pass / radial detector indistinguishability under `theta = pi` inversion. -/
theorem spec_phaseInvert_radial_power_invariant :
    ∀ (ws : List Nat) (xs : List SpecBin),
      specWeightedPower ws (specPhaseInvert xs) = specWeightedPower ws xs
  | [], _ => rfl
  | _ :: _, [] => rfl
  | w :: ws, x :: xs => by
      show w * binPower (phaseInvert x) + specWeightedPower ws (specPhaseInvert xs) =
           w * binPower x + specWeightedPower ws xs
      rw [phaseInvert_power_invariant x, spec_phaseInvert_radial_power_invariant ws xs]

-- ============================================================================
-- Section 2: Exact Chordal Spatial Divergence Identity & Sharp 200% Ceiling
-- ============================================================================

/-- Exact chordal spatial divergence identity (cleared denominator `D^2`):
`||D * R(theta) x - D * x||^2 = 4 * p^2 * D * |x|^2`, equivalent to
`||R(theta) x - x||^2 = (4 t^2 / (1 + t^2)) |x|^2`. -/
theorem pythRot_chordal_divergence_exact (p q : ZInt) (x : SpecBin) :
    binDistSq (pythRot p q x) (binScale (pythDen p q) x) =
      4 * zSq p * pythDen p q * binPower x := by
  apply zOfNat_inj
  have hD : zEqv (zOfNat (pythDen p q)) (zAdd (zMul q q) (zMul p p)) := zEqv_ofNat_pythDen p q
  have hScRe : zEqv (zScale (pythDen p q) x.re) (zMul (zAdd (zMul q q) (zMul p p)) x.re) :=
    zEqv_trans (zScale_eq_zMul _ _) (zEqv_zMul_left x.re hD)
  have hScIm : zEqv (zScale (pythDen p q) x.im) (zMul (zAdd (zMul q q) (zMul p p)) x.im) :=
    zEqv_trans (zScale_eq_zMul _ _) (zEqv_zMul_left x.im hD)
  have hL : zEqv (zOfNat (binDistSq (pythRot p q x) (binScale (pythDen p q) x)))
                 (zAdd (zMul (zSub (zSub (zMul (pythCos p q) x.re) (zMul (pythSin p q) x.im))
                                   (zMul (zAdd (zMul q q) (zMul p p)) x.re))
                             (zSub (zSub (zMul (pythCos p q) x.re) (zMul (pythSin p q) x.im))
                                   (zMul (zAdd (zMul q q) (zMul p p)) x.re)))
                       (zMul (zSub (zAdd (zMul (pythSin p q) x.re) (zMul (pythCos p q) x.im))
                                   (zMul (zAdd (zMul q q) (zMul p p)) x.im))
                             (zSub (zAdd (zMul (pythSin p q) x.re) (zMul (pythCos p q) x.im))
                                   (zMul (zAdd (zMul q q) (zMul p p)) x.im)))) :=
    zEqv_trans (zOfNat_add _ _)
      (zEqv_zAdd
        (zEqv_trans (zEqv_ofNat_zSq _)
          (zEqv_zMul (zEqv_zSub (zEqv_refl _) hScRe) (zEqv_zSub (zEqv_refl _) hScRe)))
        (zEqv_trans (zEqv_ofNat_zSq _)
          (zEqv_zMul (zEqv_zSub (zEqv_refl _) hScIm) (zEqv_zSub (zEqv_refl _) hScIm))))
  have hR : zEqv (zOfNat (4 * zSq p * pythDen p q * binPower x))
                 (zMul (zMul (zMul (zOfNat 4) (zMul p p)) (zAdd (zMul q q) (zMul p p)))
                       (zAdd (zMul x.re x.re) (zMul x.im x.im))) :=
    zEqv_trans (zOfNat_mul _ _)
      (zEqv_zMul
        (zEqv_trans (zOfNat_mul _ _)
          (zEqv_zMul
            (zEqv_trans (zOfNat_mul _ _) (zEqv_zMul (zEqv_refl _) (zEqv_ofNat_zSq p)))
            hD))
        (zEqv_ofNat_binPower x))
  let dRe := ZPoly.ZExpr.sub (ZPoly.ZExpr.sub (ZPoly.ZExpr.mul eC ea) (ZPoly.ZExpr.mul eS eb))
                             (ZPoly.ZExpr.mul eD ea)
  let dIm := ZPoly.ZExpr.sub (ZPoly.ZExpr.add (ZPoly.ZExpr.mul eS ea) (ZPoly.ZExpr.mul eC eb))
                             (ZPoly.ZExpr.mul eD eb)
  let exprL := ZPoly.ZExpr.add (pSq dRe) (pSq dIm)
  let exprR := ZPoly.ZExpr.mul
    (ZPoly.ZExpr.mul (ZPoly.ZExpr.mul (ZPoly.ZExpr.const (zOfNat 4)) (pSq ep)) eD)
    (ZPoly.ZExpr.add (pSq ea) (pSq eb))
  have hP : zEqv (ZPoly.evalExpr (pEnv p q x.re x.im) exprL)
                 (ZPoly.evalExpr (pEnv p q x.re x.im) exprR) :=
    ZPoly.zPoly_eqv (pEnv p q x.re x.im) exprL exprR rfl
  exact zEqv_trans hL (zEqv_trans hP (zEqv_symm hR))

/-- Exact cosine form of the chordal identity:
`||D * R(theta) x - D * x||^2 = 2 * D * (D - C) * |x|^2`, i.e. `2(1 - c_k) |X_k|^2`. -/
theorem pythRot_chordal_cosine_form (p q : ZInt) (x : SpecBin) :
    zEqv (zOfNat (binDistSq (pythRot p q x) (binScale (pythDen p q) x)))
         (zMul (zMul (zOfNat 2) (zMul (zOfNat (pythDen p q))
                                      (zSub (zOfNat (pythDen p q)) (pythCos p q))))
               (zOfNat (binPower x))) := by
  rw [pythRot_chordal_divergence_exact p q x]
  have hD := zEqv_ofNat_pythDen p q
  have hPwr := zEqv_ofNat_binPower x
  have hL : zEqv (zOfNat (4 * zSq p * pythDen p q * binPower x))
                 (zMul (zMul (zMul (zOfNat 4) (zMul p p)) (zAdd (zMul q q) (zMul p p)))
                       (zAdd (zMul x.re x.re) (zMul x.im x.im))) :=
    zEqv_trans (zOfNat_mul _ _)
      (zEqv_zMul
        (zEqv_trans (zOfNat_mul _ _)
          (zEqv_zMul
            (zEqv_trans (zOfNat_mul _ _) (zEqv_zMul (zEqv_refl _) (zEqv_ofNat_zSq p)))
            hD))
        hPwr)
  have hR : zEqv (zMul (zMul (zOfNat 2) (zMul (zOfNat (pythDen p q))
                                              (zSub (zOfNat (pythDen p q)) (pythCos p q))))
                       (zOfNat (binPower x)))
                 (zMul (zMul (zOfNat 2) (zMul (zAdd (zMul q q) (zMul p p))
                                              (zSub (zAdd (zMul q q) (zMul p p)) (pythCos p q))))
                       (zAdd (zMul x.re x.re) (zMul x.im x.im))) :=
    zEqv_zMul (zEqv_zMul (zEqv_refl _) (zEqv_zMul hD (zEqv_zSub hD (zEqv_refl _)))) hPwr
  let exprL := ZPoly.ZExpr.mul
    (ZPoly.ZExpr.mul (ZPoly.ZExpr.mul (ZPoly.ZExpr.const (zOfNat 4)) (pSq ep)) eD)
    (ZPoly.ZExpr.add (pSq ea) (pSq eb))
  let exprR := ZPoly.ZExpr.mul
    (ZPoly.ZExpr.mul (ZPoly.ZExpr.const (zOfNat 2)) (ZPoly.ZExpr.mul eD (ZPoly.ZExpr.sub eD eC)))
    (ZPoly.ZExpr.add (pSq ea) (pSq eb))
  have hP : zEqv (ZPoly.evalExpr (pEnv p q x.re x.im) exprL)
                 (ZPoly.evalExpr (pEnv p q x.re x.im) exprR) :=
    ZPoly.zPoly_eqv (pEnv p q x.re x.im) exprL exprR rfl
  exact zEqv_trans hL (zEqv_trans hP (zEqv_symm hR))

/-- Strict positivity: EVERY non-zero phase rotation (`p != 0`) on a non-zero bin produces
strictly positive spatial divergence while keeping power invariant. -/
theorem pythRot_chordal_pos (p q : ZInt) (x : SpecBin)
    (hp : 0 < zSq p) (hx : 0 < binPower x) :
    0 < binDistSq (pythRot p q x) (binScale (pythDen p q) x) := by
  rw [pythRot_chordal_divergence_exact p q x]
  have hD : 0 < pythDen p q := Nat.lt_of_lt_of_le hp (Nat.le_add_left (zSq p) (zSq q))
  have h4p : 0 < 4 * zSq p := NatAlg.mul_pos_own (Nat.succ_le_succ (Nat.zero_le 3)) hp
  exact NatAlg.mul_pos_own (NatAlg.mul_pos_own h4p hD) hx

/-- Universal chordal divergence ceiling: `||Y - X||^2 <= 4 |X|^2` for all phase angles. -/
theorem pythRot_chordal_le_4x (p q : ZInt) (x : SpecBin) :
    binDistSq (pythRot p q x) (binScale (pythDen p q) x) ≤
      4 * (pythDen p q * pythDen p q) * binPower x := by
  rw [pythRot_chordal_divergence_exact p q x]
  have hpD : zSq p ≤ pythDen p q := Nat.le_add_left (zSq p) (zSq q)
  have hstep : 4 * zSq p * pythDen p q ≤ 4 * (pythDen p q * pythDen p q) := by
    rw [NatAlg.mul_assoc_own 4 (zSq p) (pythDen p q)]
    exact NatAlg.mul_le_mul_left_own 4 (NatAlg.mul_le_mul_right_own (pythDen p q) hpD)
  exact NatAlg.mul_le_mul_right_own (binPower x) hstep

/-- Exact `200%` amplitude inversion (`4x` energy) at `theta = pi` (`Y = -X`). -/
theorem phaseInvert_chordal_4x (x : SpecBin) :
    binDistSq (phaseInvert x) x = 4 * binPower x := by
  apply zOfNat_inj
  have hL : zEqv (zOfNat (binDistSq (phaseInvert x) x))
                 (zAdd (zMul (zSub (zNeg x.re) x.re) (zSub (zNeg x.re) x.re))
                       (zMul (zSub (zNeg x.im) x.im) (zSub (zNeg x.im) x.im))) :=
    zEqv_trans (zOfNat_add _ _) (zEqv_zAdd (zEqv_ofNat_zSq _) (zEqv_ofNat_zSq _))
  have hR : zEqv (zOfNat (4 * binPower x))
                 (zMul (zOfNat 4) (zAdd (zMul x.re x.re) (zMul x.im x.im))) :=
    zEqv_trans (zOfNat_mul _ _) (zEqv_zMul (zEqv_refl _) (zEqv_ofNat_binPower x))
  let exprL := ZPoly.ZExpr.add (pSq (ZPoly.ZExpr.sub (ZPoly.ZExpr.neg ea) ea))
                               (pSq (ZPoly.ZExpr.sub (ZPoly.ZExpr.neg eb) eb))
  let exprR := ZPoly.ZExpr.mul (ZPoly.ZExpr.const (zOfNat 4)) (ZPoly.ZExpr.add (pSq ea) (pSq eb))
  have hP : zEqv (ZPoly.evalExpr (pEnv zZero zZero x.re x.im) exprL)
                 (ZPoly.evalExpr (pEnv zZero zZero x.re x.im) exprR) :=
    ZPoly.zPoly_eqv (pEnv zZero zZero x.re x.im) exprL exprR rfl
  exact zEqv_trans hL (zEqv_trans hP (zEqv_symm hR))

/-- Exact `90°` phase rotation (`p = q = 1`, `t = 1`): rotated vector is orthogonal to `x`. -/
theorem pythRot_90deg_orthogonal (x : SpecBin) :
    zEqv (binDot (pythRot zOne zOne x) x) zZero := by
  let env : Nat → ZInt := fun | 0 => x.re | _ => x.im
  let u0 := ZPoly.ZExpr.var 0
  let u1 := ZPoly.ZExpr.var 1
  let c1 := ZPoly.ZExpr.sub (ZPoly.ZExpr.mul (ZPoly.ZExpr.const zOne) (ZPoly.ZExpr.const zOne))
                            (ZPoly.ZExpr.mul (ZPoly.ZExpr.const zOne) (ZPoly.ZExpr.const zOne))
  let s1 := ZPoly.ZExpr.mul (ZPoly.ZExpr.const (zOfNat 2))
                            (ZPoly.ZExpr.mul (ZPoly.ZExpr.const zOne) (ZPoly.ZExpr.const zOne))
  let exprL := ZPoly.ZExpr.add
    (ZPoly.ZExpr.mul (ZPoly.ZExpr.sub (ZPoly.ZExpr.mul c1 u0) (ZPoly.ZExpr.mul s1 u1)) u0)
    (ZPoly.ZExpr.mul (ZPoly.ZExpr.add (ZPoly.ZExpr.mul s1 u0) (ZPoly.ZExpr.mul c1 u1)) u1)
  exact ZPoly.zPoly_eqv env exprL (ZPoly.ZExpr.const zZero) rfl

/-- Exact `90°` chordal divergence equals `2 * |X|^2` (midpoint of the `[0, 4]` range). -/
theorem pythRot_90deg_chordal_2x (x : SpecBin) :
    binDistSq (pythRot zOne zOne x) (binScale (pythDen zOne zOne) x) =
      2 * (pythDen zOne zOne * pythDen zOne zOne) * binPower x := by
  rw [pythRot_chordal_divergence_exact zOne zOne x]
  rfl

/-- Exact rational cosine angle-addition law for Pythagorean half-angle parameters. -/
theorem pythCos_add_angle (p1 q1 p2 q2 : ZInt) :
    zEqv (zSub (zMul (pythCos p2 q2) (pythCos p1 q1))
               (zMul (pythSin p2 q2) (pythSin p1 q1)))
         (pythCos (zAdd (zMul p1 q2) (zMul q1 p2)) (zSub (zMul q1 q2) (zMul p1 p2))) := by
  let envPQ : Nat → ZInt := fun | 0 => p1 | 1 => q1 | 2 => p2 | _ => q2
  let ep1 := ZPoly.ZExpr.var 0; let eq1 := ZPoly.ZExpr.var 1
  let ep2 := ZPoly.ZExpr.var 2; let eq2 := ZPoly.ZExpr.var 3
  let e2 := ZPoly.ZExpr.const (zOfNat 2)
  let c1 := ZPoly.ZExpr.sub (pSq eq1) (pSq ep1)
  let s1 := ZPoly.ZExpr.mul e2 (ZPoly.ZExpr.mul ep1 eq1)
  let c2 := ZPoly.ZExpr.sub (pSq eq2) (pSq ep2)
  let s2 := ZPoly.ZExpr.mul e2 (ZPoly.ZExpr.mul ep2 eq2)
  let ep3 := ZPoly.ZExpr.add (ZPoly.ZExpr.mul ep1 eq2) (ZPoly.ZExpr.mul eq1 ep2)
  let eq3 := ZPoly.ZExpr.sub (ZPoly.ZExpr.mul eq1 eq2) (ZPoly.ZExpr.mul ep1 ep2)
  let c3 := ZPoly.ZExpr.sub (pSq eq3) (pSq ep3)
  exact ZPoly.zPoly_eqv envPQ (ZPoly.ZExpr.sub (ZPoly.ZExpr.mul c2 c1) (ZPoly.ZExpr.mul s2 s1)) c3 rfl

/-- Exact rational sine angle-addition law for Pythagorean half-angle parameters. -/
theorem pythSin_add_angle (p1 q1 p2 q2 : ZInt) :
    zEqv (zAdd (zMul (pythSin p2 q2) (pythCos p1 q1))
               (zMul (pythCos p2 q2) (pythSin p1 q1)))
         (pythSin (zAdd (zMul p1 q2) (zMul q1 p2)) (zSub (zMul q1 q2) (zMul p1 p2))) := by
  let envPQ : Nat → ZInt := fun | 0 => p1 | 1 => q1 | 2 => p2 | _ => q2
  let ep1 := ZPoly.ZExpr.var 0; let eq1 := ZPoly.ZExpr.var 1
  let ep2 := ZPoly.ZExpr.var 2; let eq2 := ZPoly.ZExpr.var 3
  let e2 := ZPoly.ZExpr.const (zOfNat 2)
  let c1 := ZPoly.ZExpr.sub (pSq eq1) (pSq ep1)
  let s1 := ZPoly.ZExpr.mul e2 (ZPoly.ZExpr.mul ep1 eq1)
  let c2 := ZPoly.ZExpr.sub (pSq eq2) (pSq ep2)
  let s2 := ZPoly.ZExpr.mul e2 (ZPoly.ZExpr.mul ep2 eq2)
  let ep3 := ZPoly.ZExpr.add (ZPoly.ZExpr.mul ep1 eq2) (ZPoly.ZExpr.mul eq1 ep2)
  let eq3 := ZPoly.ZExpr.sub (ZPoly.ZExpr.mul eq1 eq2) (ZPoly.ZExpr.mul ep1 ep2)
  let s3 := ZPoly.ZExpr.mul e2 (ZPoly.ZExpr.mul ep3 eq3)
  exact ZPoly.zPoly_eqv envPQ (ZPoly.ZExpr.add (ZPoly.ZExpr.mul s2 c1) (ZPoly.ZExpr.mul c2 s1)) s3 rfl

/-- Exact composition closure of rational Pythagorean phase rotations (tangent addition law):
`R(t_2) (R(t_1) x) = R((t_1 + t_2)/(1 - t_1 t_2)) x`. -/
theorem pythRot_compose_eqv (p1 q1 p2 q2 : ZInt) (x : SpecBin) :
    binEqv (pythRot p2 q2 (pythRot p1 q1 x))
           (pythRot (zAdd (zMul p1 q2) (zMul q1 p2)) (zSub (zMul q1 q2) (zMul p1 p2)) x) := by
  let envR : Nat → ZInt := fun
    | 0 => pythCos p1 q1 | 1 => pythSin p1 q1
    | 2 => pythCos p2 q2 | 3 => pythSin p2 q2
    | 4 => x.re | _ => x.im
  let ec1 := ZPoly.ZExpr.var 0; let es1 := ZPoly.ZExpr.var 1
  let ec2 := ZPoly.ZExpr.var 2; let es2 := ZPoly.ZExpr.var 3
  let exr := ZPoly.ZExpr.var 4; let exi := ZPoly.ZExpr.var 5
  let y1r := ZPoly.ZExpr.sub (ZPoly.ZExpr.mul ec1 exr) (ZPoly.ZExpr.mul es1 exi)
  let y1i := ZPoly.ZExpr.add (ZPoly.ZExpr.mul es1 exr) (ZPoly.ZExpr.mul ec1 exi)
  let y2r := ZPoly.ZExpr.sub (ZPoly.ZExpr.mul ec2 y1r) (ZPoly.ZExpr.mul es2 y1i)
  let y2i := ZPoly.ZExpr.add (ZPoly.ZExpr.mul es2 y1r) (ZPoly.ZExpr.mul ec2 y1i)
  let cc := ZPoly.ZExpr.sub (ZPoly.ZExpr.mul ec2 ec1) (ZPoly.ZExpr.mul es2 es1)
  let ss := ZPoly.ZExpr.add (ZPoly.ZExpr.mul es2 ec1) (ZPoly.ZExpr.mul ec2 es1)
  let mr := ZPoly.ZExpr.sub (ZPoly.ZExpr.mul cc exr) (ZPoly.ZExpr.mul ss exi)
  let mi := ZPoly.ZExpr.add (ZPoly.ZExpr.mul ss exr) (ZPoly.ZExpr.mul cc exi)
  have hRe1 : zEqv (pythRot p2 q2 (pythRot p1 q1 x)).re (ZPoly.evalExpr envR mr) :=
    ZPoly.zPoly_eqv envR y2r mr rfl
  have hIm1 : zEqv (pythRot p2 q2 (pythRot p1 q1 x)).im (ZPoly.evalExpr envR mi) :=
    ZPoly.zPoly_eqv envR y2i mi rfl
  have hCos := pythCos_add_angle p1 q1 p2 q2
  have hSin := pythSin_add_angle p1 q1 p2 q2
  refine ⟨?_, ?_⟩
  · exact zEqv_trans hRe1 (zEqv_zSub (zEqv_zMul_left x.re hCos) (zEqv_zMul_left x.im hSin))
  · exact zEqv_trans hIm1 (zEqv_zAdd (zEqv_zMul_left x.re hSin) (zEqv_zMul_left x.im hCos))

-- ============================================================================
-- Section 3: Constructive Strictly Low-Frequency Survival Witness (`quadStrip`)
-- ============================================================================

/-- Explicit strictly low-frequency 4-block quadrature spatial strip (8 pixels wide,
4 macro-blocks of constant `2x2` values `(a, b, -a, -b)`):
`LH = HL = HH = 0` everywhere, `box2x2` passes `100%` unchanged, and its 4-macro-column
DFT lives purely in the fundamental frequency `k ∈ {1, 3}` with power `4(a^2 + b^2)`. -/
def quadStrip (x : SpecBin) : List Block2x2 :=
  [constBlock x.re, constBlock x.im, constBlock (zNeg x.re), constBlock (zNeg x.im)]

/-- Exact 4-point Gaussian-integer DFT of the 4 macro-column values `(v0, v1, v2, v3)`
for `quadStrip x` (`v0 = x.re, v1 = x.im, v2 = -x.re, v3 = -x.im`):
- `k = 0`: `v0 + v1 + v2 + v3`
- `k = 1`: `(v0 - v2) + i (-v1 + v3)` (with `omega_4 = -i`)
- `k = 2`: `v0 - v1 + v2 - v3`
- `k = 3`: `(v0 - v2) + i (v1 - v3)` (with `omega_4^3 = +i`). -/
def quadDft4Bin0 (x : SpecBin) : SpecBin :=
  ⟨zAdd (zAdd x.re x.im) (zAdd (zNeg x.re) (zNeg x.im)), zZero⟩

def quadDft4Bin1 (x : SpecBin) : SpecBin :=
  ⟨zSub x.re (zNeg x.re), zSub (zNeg x.im) x.im⟩

def quadDft4Bin2 (x : SpecBin) : SpecBin :=
  ⟨zAdd (zSub x.re x.im) (zSub (zNeg x.re) (zNeg x.im)), zZero⟩

def quadDft4Bin3 (x : SpecBin) : SpecBin :=
  ⟨zSub x.re (zNeg x.re), zSub x.im (zNeg x.im)⟩

def quadDft4All (x : SpecBin) : List SpecBin :=
  [quadDft4Bin0 x, quadDft4Bin1 x, quadDft4Bin2 x, quadDft4Bin3 x]

theorem gridHighFreqEnergy_constMap :
    ∀ vs : List ZInt, gridHighFreqEnergy (vs.map constBlock) = 0
  | [] => rfl
  | v :: vs => by
      show highFreqEnergy (constBlock v) + gridHighFreqEnergy (vs.map constBlock) = 0
      rw [ocr_constBlock_highFreq_zero v, gridHighFreqEnergy_constMap vs]

theorem quadStrip_highFreq_zero (x : SpecBin) :
    gridHighFreqEnergy (quadStrip x) = 0 :=
  gridHighFreqEnergy_constMap [x.re, x.im, zNeg x.re, zNeg x.im]

theorem quadStrip_energy_exact (x : SpecBin) :
    gridEnergy (quadStrip x) = 8 * binPower x := by
  show blockEnergy (constBlock x.re) +
       (blockEnergy (constBlock x.im) +
        (blockEnergy (constBlock (zNeg x.re)) +
         (blockEnergy (constBlock (zNeg x.im)) + 0))) =
       8 * (zSq x.re + zSq x.im)
  rw [blockEnergy_const x.re, blockEnergy_const x.im,
      blockEnergy_const (zNeg x.re), blockEnergy_const (zNeg x.im),
      zSq_neg x.re, zSq_neg x.im, Nat.add_zero]
  have h8 : ∀ u v : Nat, 4 * u + (4 * v + (4 * u + 4 * v)) = 8 * (u + v) := fun u v => by
    rw [← Nat.add_assoc (4 * u) (4 * v), ← Nat.mul_add 4 u v, ← NatAlg.add_mul_own 4 4 (u + v)]
  exact h8 (zSq x.re) (zSq x.im)

theorem quadDft4_bin0_power (x : SpecBin) : binPower (quadDft4Bin0 x) = 0 := by
  unfold binPower quadDft4Bin0
  have h0 : zEqv (zAdd (zAdd x.re x.im) (zAdd (zNeg x.re) (zNeg x.im))) zZero := by
    let env : Nat → ZInt := fun | 0 => x.re | _ => x.im
    let u0 := ZPoly.ZExpr.var 0; let u1 := ZPoly.ZExpr.var 1
    exact ZPoly.zPoly_eqv env
      (ZPoly.ZExpr.add (ZPoly.ZExpr.add u0 u1) (ZPoly.ZExpr.add (ZPoly.ZExpr.neg u0) (ZPoly.ZExpr.neg u1)))
      (ZPoly.ZExpr.const zZero) rfl
  rw [zEqv_zSq h0]
  rfl

theorem quadDft4_bin2_power (x : SpecBin) : binPower (quadDft4Bin2 x) = 0 := by
  unfold binPower quadDft4Bin2
  have h0 : zEqv (zAdd (zSub x.re x.im) (zSub (zNeg x.re) (zNeg x.im))) zZero := by
    let env : Nat → ZInt := fun | 0 => x.re | _ => x.im
    let u0 := ZPoly.ZExpr.var 0; let u1 := ZPoly.ZExpr.var 1
    exact ZPoly.zPoly_eqv env
      (ZPoly.ZExpr.add (ZPoly.ZExpr.sub u0 u1) (ZPoly.ZExpr.sub (ZPoly.ZExpr.neg u0) (ZPoly.ZExpr.neg u1)))
      (ZPoly.ZExpr.const zZero) rfl
  rw [zEqv_zSq h0]
  rfl

theorem quadDft4_bin1_power (x : SpecBin) : binPower (quadDft4Bin1 x) = 4 * binPower x := by
  apply zOfNat_inj
  have hL : zEqv (zOfNat (binPower (quadDft4Bin1 x)))
                 (zAdd (zMul (zSub x.re (zNeg x.re)) (zSub x.re (zNeg x.re)))
                       (zMul (zSub (zNeg x.im) x.im) (zSub (zNeg x.im) x.im))) :=
    zEqv_trans (zOfNat_add _ _) (zEqv_zAdd (zEqv_ofNat_zSq _) (zEqv_ofNat_zSq _))
  have hR : zEqv (zOfNat (4 * binPower x))
                 (zMul (zOfNat 4) (zAdd (zMul x.re x.re) (zMul x.im x.im))) :=
    zEqv_trans (zOfNat_mul _ _) (zEqv_zMul (zEqv_refl _) (zEqv_ofNat_binPower x))
  let exprL := ZPoly.ZExpr.add (pSq (ZPoly.ZExpr.sub ea (ZPoly.ZExpr.neg ea)))
                               (pSq (ZPoly.ZExpr.sub (ZPoly.ZExpr.neg eb) eb))
  let exprR := ZPoly.ZExpr.mul (ZPoly.ZExpr.const (zOfNat 4)) (ZPoly.ZExpr.add (pSq ea) (pSq eb))
  have hP : zEqv (ZPoly.evalExpr (pEnv zZero zZero x.re x.im) exprL)
                 (ZPoly.evalExpr (pEnv zZero zZero x.re x.im) exprR) :=
    ZPoly.zPoly_eqv (pEnv zZero zZero x.re x.im) exprL exprR rfl
  exact zEqv_trans hL (zEqv_trans hP (zEqv_symm hR))

theorem quadDft4_bin3_power (x : SpecBin) : binPower (quadDft4Bin3 x) = 4 * binPower x := by
  apply zOfNat_inj
  have hL : zEqv (zOfNat (binPower (quadDft4Bin3 x)))
                 (zAdd (zMul (zSub x.re (zNeg x.re)) (zSub x.re (zNeg x.re)))
                       (zMul (zSub x.im (zNeg x.im)) (zSub x.im (zNeg x.im)))) :=
    zEqv_trans (zOfNat_add _ _) (zEqv_zAdd (zEqv_ofNat_zSq _) (zEqv_ofNat_zSq _))
  have hR : zEqv (zOfNat (4 * binPower x))
                 (zMul (zOfNat 4) (zAdd (zMul x.re x.re) (zMul x.im x.im))) :=
    zEqv_trans (zOfNat_mul _ _) (zEqv_zMul (zEqv_refl _) (zEqv_ofNat_binPower x))
  let exprL := ZPoly.ZExpr.add (pSq (ZPoly.ZExpr.sub ea (ZPoly.ZExpr.neg ea)))
                               (pSq (ZPoly.ZExpr.sub eb (ZPoly.ZExpr.neg eb)))
  let exprR := ZPoly.ZExpr.mul (ZPoly.ZExpr.const (zOfNat 4)) (ZPoly.ZExpr.add (pSq ea) (pSq eb))
  have hP : zEqv (ZPoly.evalExpr (pEnv zZero zZero x.re x.im) exprL)
                 (ZPoly.evalExpr (pEnv zZero zZero x.re x.im) exprR) :=
    ZPoly.zPoly_eqv (pEnv zZero zZero x.re x.im) exprL exprR rfl
  exact zEqv_trans hL (zEqv_trans hP (zEqv_symm hR))

/-- Exact bin-by-bin 4-macro-column DFT power invariance of `quadStrip` under ANY rational
phase rotation `pythRot p q`. -/
theorem quadStrip_dft4_all_bins_power_invariant (p q : ZInt) (x : SpecBin) :
    binPower (quadDft4Bin0 (pythRot p q x)) = (pythDen p q * pythDen p q) * binPower (quadDft4Bin0 x) ∧
    binPower (quadDft4Bin1 (pythRot p q x)) = (pythDen p q * pythDen p q) * binPower (quadDft4Bin1 x) ∧
    binPower (quadDft4Bin2 (pythRot p q x)) = (pythDen p q * pythDen p q) * binPower (quadDft4Bin2 x) ∧
    binPower (quadDft4Bin3 (pythRot p q x)) = (pythDen p q * pythDen p q) * binPower (quadDft4Bin3 x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [quadDft4_bin0_power, quadDft4_bin0_power, Nat.mul_zero]
  · rw [quadDft4_bin1_power, quadDft4_bin1_power, pythRot_power_invariant p q x,
        NatAlg.mul_left_comm_own 4 (pythDen p q * pythDen p q) (binPower x)]
  · rw [quadDft4_bin2_power, quadDft4_bin2_power, Nat.mul_zero]
  · rw [quadDft4_bin3_power, quadDft4_bin3_power, pythRot_power_invariant p q x,
        NatAlg.mul_left_comm_own 4 (pythDen p q * pythDen p q) (binPower x)]

/-- Difference grid `delta = quadStrip y - quadStrip x` is literally `quadStrip (y - x)`
(up to entrywise `zEqv`). -/
theorem quadStrip_sub_is_quadStrip (x y : SpecBin) :
    gridEnergy (gridSub (quadStrip y) (quadStrip x)) = 8 * binDistSq y x := by
  have hneg : ∀ u v : ZInt, zEqv (zSub (zNeg u) (zNeg v)) (zNeg (zSub u v)) := fun u v => by
    let env : Nat → ZInt := fun | 0 => u | _ => v
    let e0 := ZPoly.ZExpr.var 0; let e1 := ZPoly.ZExpr.var 1
    exact ZPoly.zPoly_eqv env
      (ZPoly.ZExpr.sub (ZPoly.ZExpr.neg e0) (ZPoly.ZExpr.neg e1))
      (ZPoly.ZExpr.neg (ZPoly.ZExpr.sub e0 e1)) rfl
  show blockEnergy (constBlock (zSub y.re x.re)) +
       (blockEnergy (constBlock (zSub y.im x.im)) +
        (blockEnergy (constBlock (zSub (zNeg y.re) (zNeg x.re))) +
         (blockEnergy (constBlock (zSub (zNeg y.im) (zNeg x.im))) + 0))) =
       8 * (zSq (zSub y.re x.re) + zSq (zSub y.im x.im))
  rw [blockEnergy_const, blockEnergy_const, blockEnergy_const, blockEnergy_const,
      zEqv_zSq (hneg y.re x.re), zEqv_zSq (hneg y.im x.im),
      zSq_neg, zSq_neg, Nat.add_zero]
  have h8 : ∀ u v : Nat, 4 * u + (4 * v + (4 * u + 4 * v)) = 8 * (u + v) := fun u v => by
    rw [← Nat.add_assoc (4 * u) (4 * v), ← Nat.mul_add 4 u v, ← NatAlg.add_mul_own 4 4 (u + v)]
  exact h8 (zSq (zSub y.re x.re)) (zSq (zSub y.im x.im))

/-- Exact low-pass survival theorem (arbitrary rational phase rotation):
`box2x2` passes `100%` of the phase-only perturbation `Y - X` unchanged (`0%` attenuation,
`0` residual energy), while EVERY DFT bin power is invariant and perturbation energy is
`32 * p^2 * D * |x|^2 > 0`. -/
theorem quadStrip_phase_perturbation_zero_attenuation (p q : ZInt) (x : SpecBin) :
    let delta := gridSub (quadStrip (pythRot p q x)) (quadStrip (binScale (pythDen p q) x))
    gridHighFreqEnergy delta = 0 ∧
    gridEnergy (gridBoxProj4 delta) = 16 * gridEnergy delta ∧
    gridEnergy (gridBoxResid4 delta) = 0 ∧
    gridEnergy delta = 32 * zSq p * pythDen p q * binPower x := by
  intro delta
  let vals : List ZInt := [
      zSub (pythRot p q x).re (binScale (pythDen p q) x).re,
      zSub (pythRot p q x).im (binScale (pythDen p q) x).im,
      zSub (zNeg (pythRot p q x).re) (zNeg (binScale (pythDen p q) x).re),
      zSub (zNeg (pythRot p q x).im) (zNeg (binScale (pythDen p q) x).im)
    ]
  have hdelta_eq : delta = vals.map constBlock := rfl
  have hhf : gridHighFreqEnergy delta = 0 := by
    rw [hdelta_eq]
    exact gridHighFreqEnergy_constMap vals
  have hproj : gridEnergy (gridBoxProj4 delta) = 16 * gridEnergy delta := by
    rw [hdelta_eq]
    exact ocr_grid_preserved_exact vals
  have hres : gridEnergy (gridBoxResid4 delta) = 0 := by
    rw [hdelta_eq]
    exact ocr_grid_resid_zero vals
  have hen : gridEnergy delta = 32 * zSq p * pythDen p q * binPower x := by
    change gridEnergy (gridSub (quadStrip (pythRot p q x)) (quadStrip (binScale (pythDen p q) x))) = _
    rw [quadStrip_sub_is_quadStrip (binScale (pythDen p q) x) (pythRot p q x),
        pythRot_chordal_divergence_exact p q x,
        ← NatAlg.mul_assoc_own 8 (4 * zSq p * pythDen p q) (binPower x),
        ← NatAlg.mul_assoc_own 8 (4 * zSq p) (pythDen p q),
        ← NatAlg.mul_assoc_own 8 4 (zSq p)]
  exact ⟨hhf, hproj, hres, hen⟩

/-- Exact low-pass survival theorem at `theta = pi` (phase inversion):
`0%` box-pool attenuation, `0` residual, `0%` DFT power change, and `400%` perturbation energy
(`200%` amplitude inversion) passing completely through `box2x2`. -/
theorem quadStrip_invert_zero_attenuation_4x_energy (x : SpecBin) :
    let delta := gridSub (quadStrip (phaseInvert x)) (quadStrip x)
    gridHighFreqEnergy delta = 0 ∧
    gridEnergy (gridBoxProj4 delta) = 16 * gridEnergy delta ∧
    gridEnergy (gridBoxResid4 delta) = 0 ∧
    gridEnergy delta = 4 * gridEnergy (quadStrip x) := by
  intro delta
  let vals : List ZInt := [
      zSub (phaseInvert x).re x.re,
      zSub (phaseInvert x).im x.im,
      zSub (zNeg (phaseInvert x).re) (zNeg x.re),
      zSub (zNeg (phaseInvert x).im) (zNeg x.im)
    ]
  have hdelta_eq : delta = vals.map constBlock := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hdelta_eq]; exact gridHighFreqEnergy_constMap vals
  · rw [hdelta_eq]; exact ocr_grid_preserved_exact vals
  · rw [hdelta_eq]; exact ocr_grid_resid_zero vals
  · change gridEnergy (gridSub (quadStrip (phaseInvert x)) (quadStrip x)) = _
    rw [quadStrip_sub_is_quadStrip x (phaseInvert x), phaseInvert_chordal_4x x,
        quadStrip_energy_exact x,
        NatAlg.mul_left_comm_own 8 4 (binPower x)]

end SpectralPhaseObstruction
