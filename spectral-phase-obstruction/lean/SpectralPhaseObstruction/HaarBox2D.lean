import SpectralPhaseObstruction.IntArith

/-!
# Exact Discrete 2x2 Box-Pool vs 2D Haar / Walsh-Hadamard Carrier Annihilation

Pure-`Init` (zero-axiom) formalization of the orthogonal 2D Haar / Walsh-Hadamard
decomposition `(LL, LH, HL, HH)` on arbitrary `2N x 2N` integer/rational vision
patch grids (`List Block2x2`) and the exact `2x2` box-pooling projection:
- Exact single-block and arbitrary-grid 2D Parseval identities.
- Exact inverse reconstruction `invHaar4 (haarTransform b) = 4 * b`.
- Mutual orthogonality of the 4 canonical 2D Haar basis blocks.
- Exact `2x2` box-pooling annihilation: `LH = HL = HH = 0` identically (`100%`
  high-frequency attenuation), `100%` `LL` preservation, idempotence, linearity,
  and exact orthogonal Pythagorean decomposition `16 ||X||_F^2 = ||4 P(X)||_F^2 + ||4 (I-P)(X)||_F^2`.
- Exact Nyquist checkerboard (`(-1)^{i+j}`), `LH`, and `HL` carrier annihilation
  (`100%` attenuation on arbitrary grids).
- Exact preservation of block-constant OCR strokes (`0%` attenuation) and exact
  recovery of `OCR + Nyquist` superpositions.
-/

namespace SpectralPhaseObstruction

structure Block2x2 where
  x00 : ZInt
  x01 : ZInt
  x10 : ZInt
  x11 : ZInt

structure HaarCoeffs where
  ll : ZInt
  lh : ZInt
  hl : ZInt
  hh : ZInt

def blockEqv (a b : Block2x2) : Prop :=
  zEqv a.x00 b.x00 ∧ zEqv a.x01 b.x01 ∧ zEqv a.x10 b.x10 ∧ zEqv a.x11 b.x11

def blockZero : Block2x2 := ⟨zZero, zZero, zZero, zZero⟩

def blockAdd (a b : Block2x2) : Block2x2 :=
  ⟨zAdd a.x00 b.x00, zAdd a.x01 b.x01, zAdd a.x10 b.x10, zAdd a.x11 b.x11⟩

def blockSub (a b : Block2x2) : Block2x2 :=
  ⟨zSub a.x00 b.x00, zSub a.x01 b.x01, zSub a.x10 b.x10, zSub a.x11 b.x11⟩

def blockScale (k : Nat) (b : Block2x2) : Block2x2 :=
  ⟨zScale k b.x00, zScale k b.x01, zScale k b.x10, zScale k b.x11⟩

def blockEnergy (b : Block2x2) : Nat :=
  zSq b.x00 + zSq b.x01 + zSq b.x10 + zSq b.x11

def blockDot (a b : Block2x2) : ZInt :=
  zAdd (zAdd (zMul a.x00 b.x00) (zMul a.x01 b.x01))
       (zAdd (zMul a.x10 b.x10) (zMul a.x11 b.x11))

def haarLL (b : Block2x2) : ZInt := zAdd (zAdd b.x00 b.x01) (zAdd b.x10 b.x11)
def haarLH (b : Block2x2) : ZInt := zSub (zAdd b.x00 b.x01) (zAdd b.x10 b.x11)
def haarHL (b : Block2x2) : ZInt := zSub (zAdd b.x00 b.x10) (zAdd b.x01 b.x11)
def haarHH (b : Block2x2) : ZInt := zSub (zAdd b.x00 b.x11) (zAdd b.x01 b.x10)

def haarTransform (b : Block2x2) : HaarCoeffs :=
  ⟨haarLL b, haarLH b, haarHL b, haarHH b⟩

def haarEnergy (c : HaarCoeffs) : Nat :=
  zSq c.ll + zSq c.lh + zSq c.hl + zSq c.hh

def highFreqEnergy (b : Block2x2) : Nat :=
  zSq (haarLH b) + zSq (haarHL b) + zSq (haarHH b)

def invHaar4 (c : HaarCoeffs) : Block2x2 :=
  ⟨ zAdd (zAdd c.ll c.lh) (zAdd c.hl c.hh),
    zSub (zAdd c.ll c.lh) (zAdd c.hl c.hh),
    zAdd (zSub c.ll c.lh) (zSub c.hl c.hh),
    zSub (zSub c.ll c.lh) (zSub c.hl c.hh) ⟩

def constBlock (v : ZInt) : Block2x2 := ⟨v, v, v, v⟩
def nyquistBlock (v : ZInt) : Block2x2 := ⟨v, zNeg v, zNeg v, v⟩
def lhBlock (v : ZInt) : Block2x2 := ⟨v, v, zNeg v, zNeg v⟩
def hlBlock (v : ZInt) : Block2x2 := ⟨v, zNeg v, v, zNeg v⟩

def basisLL : Block2x2 := constBlock zOne
def basisLH : Block2x2 := lhBlock zOne
def basisHL : Block2x2 := hlBlock zOne
def basisHH : Block2x2 := nyquistBlock zOne

/-- Cleared-denominator `4 * box2x2(b)` projection onto the `LL` subspace. -/
def boxProj4 (b : Block2x2) : Block2x2 := constBlock (haarLL b)

/-- Cleared-denominator orthogonal residual `4 * (b - box2x2(b))`. -/
def boxResid4 (b : Block2x2) : Block2x2 := blockSub (blockScale 4 b) (boxProj4 b)

def gridEnergy : List Block2x2 → Nat
  | [] => 0
  | b :: bs => blockEnergy b + gridEnergy bs

def gridLLEnergy : List Block2x2 → Nat
  | [] => 0
  | b :: bs => zSq (haarLL b) + gridLLEnergy bs

def gridLHEnergy : List Block2x2 → Nat
  | [] => 0
  | b :: bs => zSq (haarLH b) + gridLHEnergy bs

def gridHLEnergy : List Block2x2 → Nat
  | [] => 0
  | b :: bs => zSq (haarHL b) + gridHLEnergy bs

def gridHHEnergy : List Block2x2 → Nat
  | [] => 0
  | b :: bs => zSq (haarHH b) + gridHHEnergy bs

def gridHighFreqEnergy : List Block2x2 → Nat
  | [] => 0
  | b :: bs => highFreqEnergy b + gridHighFreqEnergy bs

def gridBoxProj4 (g : List Block2x2) : List Block2x2 := g.map boxProj4
def gridBoxResid4 (g : List Block2x2) : List Block2x2 := g.map boxResid4

def gridSub : List Block2x2 → List Block2x2 → List Block2x2
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => blockSub a b :: gridSub as bs

def gridScale (k : Nat) (g : List Block2x2) : List Block2x2 := g.map (blockScale k)

-- ============================================================================
-- Helper: 4-variable block environment for ZPoly ring reflection
-- ============================================================================

private def blockEnv (b : Block2x2) : Nat → ZInt
  | 0 => b.x00
  | 1 => b.x01
  | 2 => b.x10
  | _ => b.x11

private def e0 : ZPoly.ZExpr := ZPoly.ZExpr.var 0
private def e1 : ZPoly.ZExpr := ZPoly.ZExpr.var 1
private def e2 : ZPoly.ZExpr := ZPoly.ZExpr.var 2
private def e3 : ZPoly.ZExpr := ZPoly.ZExpr.var 3
private def eLL : ZPoly.ZExpr := ZPoly.ZExpr.add (ZPoly.ZExpr.add e0 e1) (ZPoly.ZExpr.add e2 e3)
private def eLH : ZPoly.ZExpr := ZPoly.ZExpr.sub (ZPoly.ZExpr.add e0 e1) (ZPoly.ZExpr.add e2 e3)
private def eHL : ZPoly.ZExpr := ZPoly.ZExpr.sub (ZPoly.ZExpr.add e0 e2) (ZPoly.ZExpr.add e1 e3)
private def eHH : ZPoly.ZExpr := ZPoly.ZExpr.sub (ZPoly.ZExpr.add e0 e3) (ZPoly.ZExpr.add e1 e2)
private def eSq (e : ZPoly.ZExpr) : ZPoly.ZExpr := ZPoly.ZExpr.mul e e
private def eNat (n : Nat) : ZPoly.ZExpr := ZPoly.ZExpr.const (zOfNat n)

private theorem zOfNat_add4 (a b c d : Nat) :
    zEqv (zOfNat (a + b + c + d))
         (zAdd (zAdd (zAdd (zOfNat a) (zOfNat b)) (zOfNat c)) (zOfNat d)) :=
  zEqv_trans (zOfNat_add (a + b + c) d)
    (zEqv_zAdd
      (zEqv_trans (zOfNat_add (a + b) c) (zEqv_zAdd (zOfNat_add a b) (zEqv_refl _)))
      (zEqv_refl _))

private theorem zOfNat_add3 (a b c : Nat) :
    zEqv (zOfNat (a + b + c))
         (zAdd (zAdd (zOfNat a) (zOfNat b)) (zOfNat c)) :=
  zEqv_trans (zOfNat_add (a + b) c) (zEqv_zAdd (zOfNat_add a b) (zEqv_refl _))

theorem blockEqv_energy {a b : Block2x2} (h : blockEqv a b) : blockEnergy a = blockEnergy b := by
  unfold blockEnergy
  rw [zEqv_zSq h.1, zEqv_zSq h.2.1, zEqv_zSq h.2.2.1, zEqv_zSq h.2.2.2]

theorem blockEnergy_zero : blockEnergy blockZero = 0 := rfl

theorem blockEnergy_scale (k : Nat) (b : Block2x2) :
    blockEnergy (blockScale k b) = k * k * blockEnergy b := by
  unfold blockEnergy blockScale
  rw [zSq_scale, zSq_scale, zSq_scale, zSq_scale,
      Nat.mul_add, Nat.mul_add, Nat.mul_add]

theorem blockEnergy_const (v : ZInt) : blockEnergy (constBlock v) = 4 * zSq v := by
  unfold blockEnergy constBlock
  have h4 : ∀ n : Nat, n + n + n + n = 4 * n := fun n => by
    rw [← Nat.two_mul n, Nat.add_assoc (2 * n) n n, ← Nat.two_mul n, ← NatAlg.add_mul_own 2 2 n]
  exact h4 (zSq v)

-- ============================================================================
-- Section 1: 2D Haar / Walsh-Hadamard Basis Orthogonality, Parseval & Inverse
-- ============================================================================

theorem haar_basis_orthogonal_LL_LH : zEqv (blockDot basisLL basisLH) zZero := rfl
theorem haar_basis_orthogonal_LL_HL : zEqv (blockDot basisLL basisHL) zZero := rfl
theorem haar_basis_orthogonal_LL_HH : zEqv (blockDot basisLL basisHH) zZero := rfl
theorem haar_basis_orthogonal_LH_HL : zEqv (blockDot basisLH basisHL) zZero := rfl
theorem haar_basis_orthogonal_LH_HH : zEqv (blockDot basisLH basisHH) zZero := rfl
theorem haar_basis_orthogonal_HL_HH : zEqv (blockDot basisHL basisHH) zZero := rfl

theorem haar_basis_energy_all :
    blockEnergy basisLL = 4 ∧ blockEnergy basisLH = 4 ∧
    blockEnergy basisHL = 4 ∧ blockEnergy basisHH = 4 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Exact 2D Haar / Walsh-Hadamard Parseval theorem for any `2x2` integer block. -/
theorem haar_parseval_block (b : Block2x2) :
    4 * blockEnergy b = haarEnergy (haarTransform b) := by
  apply zOfNat_inj
  have hL : zEqv (zOfNat (4 * blockEnergy b))
                 (zMul (zOfNat 4)
                   (zAdd (zAdd (zAdd (zMul b.x00 b.x00) (zMul b.x01 b.x01))
                               (zMul b.x10 b.x10))
                         (zMul b.x11 b.x11))) :=
    zEqv_trans (zOfNat_mul 4 (blockEnergy b))
      (zEqv_zMul (zEqv_refl _)
        (zEqv_trans (zOfNat_add4 _ _ _ _)
          (zEqv_zAdd
            (zEqv_zAdd
              (zEqv_zAdd (zEqv_ofNat_zSq b.x00) (zEqv_ofNat_zSq b.x01))
              (zEqv_ofNat_zSq b.x10))
            (zEqv_ofNat_zSq b.x11))))
  have hR : zEqv (zOfNat (haarEnergy (haarTransform b)))
                 (zAdd (zAdd (zAdd (zMul (haarLL b) (haarLL b)) (zMul (haarLH b) (haarLH b)))
                             (zMul (haarHL b) (haarHL b)))
                       (zMul (haarHH b) (haarHH b))) :=
    zEqv_trans (zOfNat_add4 _ _ _ _)
      (zEqv_zAdd
        (zEqv_zAdd
          (zEqv_zAdd (zEqv_ofNat_zSq (haarLL b)) (zEqv_ofNat_zSq (haarLH b)))
          (zEqv_ofNat_zSq (haarHL b)))
        (zEqv_ofNat_zSq (haarHH b)))
  let exprL := ZPoly.ZExpr.mul (eNat 4)
    (ZPoly.ZExpr.add (ZPoly.ZExpr.add (ZPoly.ZExpr.add (eSq e0) (eSq e1)) (eSq e2)) (eSq e3))
  let exprR := ZPoly.ZExpr.add (ZPoly.ZExpr.add (ZPoly.ZExpr.add (eSq eLL) (eSq eLH)) (eSq eHL)) (eSq eHH)
  have hP : zEqv (ZPoly.evalExpr (blockEnv b) exprL) (ZPoly.evalExpr (blockEnv b) exprR) :=
    ZPoly.zPoly_eqv (blockEnv b) exprL exprR rfl
  exact zEqv_trans hL (zEqv_trans hP (zEqv_symm hR))

/-- Exact 2D Haar Parseval theorem on an arbitrary `2N x 2N` patch grid. -/
theorem haar_parseval_grid :
    ∀ g : List Block2x2,
      4 * gridEnergy g = gridLLEnergy g + gridLHEnergy g + gridHLEnergy g + gridHHEnergy g
  | [] => rfl
  | b :: bs => by
      have hb := haar_parseval_block b
      have ih := haar_parseval_grid bs
      show 4 * (blockEnergy b + gridEnergy bs) =
           (zSq (haarLL b) + gridLLEnergy bs) + (zSq (haarLH b) + gridLHEnergy bs) +
           (zSq (haarHL b) + gridHLEnergy bs) + (zSq (haarHH b) + gridHHEnergy bs)
      rw [Nat.mul_add, hb, ih]
      unfold haarEnergy haarTransform
      show (zSq (haarLL b) + zSq (haarLH b) + zSq (haarHL b) + zSq (haarHH b)) +
           (gridLLEnergy bs + gridLHEnergy bs + gridHLEnergy bs + gridHHEnergy bs) =
           (zSq (haarLL b) + gridLLEnergy bs) + (zSq (haarLH b) + gridLHEnergy bs) +
           (zSq (haarHL b) + gridHLEnergy bs) + (zSq (haarHH b) + gridHHEnergy bs)
      have h4 : ∀ a1 a2 a3 a4 b1 b2 b3 b4 : Nat,
          (a1 + a2 + a3 + a4) + (b1 + b2 + b3 + b4) =
          (a1 + b1) + (a2 + b2) + (a3 + b3) + (a4 + b4) := fun a1 a2 a3 a4 b1 b2 b3 b4 => by
        have h2 : ∀ x1 x2 y1 y2 : Nat, (x1 + x2) + (y1 + y2) = (x1 + y1) + (x2 + y2) :=
          fun x1 x2 y1 y2 => by
            rw [Nat.add_assoc x1 x2 (y1 + y2), Nat.add_left_comm x2 y1 y2, ← Nat.add_assoc]
        rw [h2 (a1 + a2 + a3) a4 (b1 + b2 + b3) b4,
            h2 (a1 + a2) a3 (b1 + b2) b3,
            h2 a1 a2 b1 b2]
      exact h4 _ _ _ _ _ _ _ _

/-- Exact inverse reconstruction of the 2D Haar transform: `invHaar4 (haarTransform b) = 4 * b`. -/
theorem haar_inverse_exact (b : Block2x2) :
    blockEqv (invHaar4 (haarTransform b)) (blockScale 4 b) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hP : zEqv (ZPoly.evalExpr (blockEnv b) (ZPoly.ZExpr.add (ZPoly.ZExpr.add eLL eLH) (ZPoly.ZExpr.add eHL eHH)))
                   (ZPoly.evalExpr (blockEnv b) (ZPoly.ZExpr.mul (eNat 4) e0)) :=
      ZPoly.zPoly_eqv (blockEnv b) _ _ rfl
    exact zEqv_trans hP (zEqv_symm (zScale_eq_zMul 4 b.x00))
  · have hP : zEqv (ZPoly.evalExpr (blockEnv b) (ZPoly.ZExpr.sub (ZPoly.ZExpr.add eLL eLH) (ZPoly.ZExpr.add eHL eHH)))
                   (ZPoly.evalExpr (blockEnv b) (ZPoly.ZExpr.mul (eNat 4) e1)) :=
      ZPoly.zPoly_eqv (blockEnv b) _ _ rfl
    exact zEqv_trans hP (zEqv_symm (zScale_eq_zMul 4 b.x01))
  · have hP : zEqv (ZPoly.evalExpr (blockEnv b) (ZPoly.ZExpr.add (ZPoly.ZExpr.sub eLL eLH) (ZPoly.ZExpr.sub eHL eHH)))
                   (ZPoly.evalExpr (blockEnv b) (ZPoly.ZExpr.mul (eNat 4) e2)) :=
      ZPoly.zPoly_eqv (blockEnv b) _ _ rfl
    exact zEqv_trans hP (zEqv_symm (zScale_eq_zMul 4 b.x10))
  · have hP : zEqv (ZPoly.evalExpr (blockEnv b) (ZPoly.ZExpr.sub (ZPoly.ZExpr.sub eLL eLH) (ZPoly.ZExpr.sub eHL eHH)))
                   (ZPoly.evalExpr (blockEnv b) (ZPoly.ZExpr.mul (eNat 4) e3)) :=
      ZPoly.zPoly_eqv (blockEnv b) _ _ rfl
    exact zEqv_trans hP (zEqv_symm (zScale_eq_zMul 4 b.x11))

-- ============================================================================
-- Section 2: Exact 2x2 Box-Pooling Subband Annihilation & Projection Geometry
-- ============================================================================

theorem constBlock_haarLL (v : ZInt) : zEqv (haarLL (constBlock v)) (zScale 4 v) := by
  let env : Nat → ZInt := fun _ => v
  let ev := ZPoly.ZExpr.var 0
  have hP : zEqv (ZPoly.evalExpr env (ZPoly.ZExpr.add (ZPoly.ZExpr.add ev ev) (ZPoly.ZExpr.add ev ev)))
                 (ZPoly.evalExpr env (ZPoly.ZExpr.mul (eNat 4) ev)) :=
    ZPoly.zPoly_eqv env _ _ rfl
  exact zEqv_trans hP (zEqv_symm (zScale_eq_zMul 4 v))

theorem constBlock_haarLH (v : ZInt) : zEqv (haarLH (constBlock v)) zZero := by
  let env : Nat → ZInt := fun _ => v
  let ev := ZPoly.ZExpr.var 0
  exact ZPoly.zPoly_eqv env
    (ZPoly.ZExpr.sub (ZPoly.ZExpr.add ev ev) (ZPoly.ZExpr.add ev ev))
    (ZPoly.ZExpr.const zZero) rfl

theorem constBlock_haarHL (v : ZInt) : zEqv (haarHL (constBlock v)) zZero := by
  let env : Nat → ZInt := fun _ => v
  let ev := ZPoly.ZExpr.var 0
  exact ZPoly.zPoly_eqv env
    (ZPoly.ZExpr.sub (ZPoly.ZExpr.add ev ev) (ZPoly.ZExpr.add ev ev))
    (ZPoly.ZExpr.const zZero) rfl

theorem constBlock_haarHH (v : ZInt) : zEqv (haarHH (constBlock v)) zZero := by
  let env : Nat → ZInt := fun _ => v
  let ev := ZPoly.ZExpr.var 0
  exact ZPoly.zPoly_eqv env
    (ZPoly.ZExpr.sub (ZPoly.ZExpr.add ev ev) (ZPoly.ZExpr.add ev ev))
    (ZPoly.ZExpr.const zZero) rfl

theorem boxProj4_annihilates_LH (b : Block2x2) : zEqv (haarLH (boxProj4 b)) zZero :=
  constBlock_haarLH (haarLL b)

theorem boxProj4_annihilates_HL (b : Block2x2) : zEqv (haarHL (boxProj4 b)) zZero :=
  constBlock_haarHL (haarLL b)

theorem boxProj4_annihilates_HH (b : Block2x2) : zEqv (haarHH (boxProj4 b)) zZero :=
  constBlock_haarHH (haarLL b)

theorem boxProj4_highFreq_zero (b : Block2x2) : highFreqEnergy (boxProj4 b) = 0 := by
  unfold highFreqEnergy
  rw [zEqv_zSq (boxProj4_annihilates_LH b),
      zEqv_zSq (boxProj4_annihilates_HL b),
      zEqv_zSq (boxProj4_annihilates_HH b)]
  rfl

theorem boxProj4_preserves_LL (b : Block2x2) : zEqv (haarLL (boxProj4 b)) (zScale 4 (haarLL b)) :=
  constBlock_haarLL (haarLL b)

theorem boxProj4_energy_exact (b : Block2x2) : blockEnergy (boxProj4 b) = 4 * zSq (haarLL b) :=
  blockEnergy_const (haarLL b)

theorem boxProj4_idempotent (b : Block2x2) :
    blockEqv (boxProj4 (boxProj4 b)) (blockScale 4 (boxProj4 b)) := by
  have h := boxProj4_preserves_LL b
  exact ⟨h, h, h, h⟩

theorem boxResid4_LL_zero (b : Block2x2) : zEqv (haarLL (boxResid4 b)) zZero := by
  have hScale : ∀ x : ZInt, zEqv (zScale 4 x) (zMul (zOfNat 4) x) := zScale_eq_zMul 4
  have h1 : zEqv (haarLL (boxResid4 b))
                 (zAdd (zAdd (zSub (zMul (zOfNat 4) b.x00) (haarLL b))
                             (zSub (zMul (zOfNat 4) b.x01) (haarLL b)))
                       (zAdd (zSub (zMul (zOfNat 4) b.x10) (haarLL b))
                             (zSub (zMul (zOfNat 4) b.x11) (haarLL b)))) :=
    zEqv_zAdd
      (zEqv_zAdd (zEqv_zSub (hScale b.x00) (zEqv_refl _)) (zEqv_zSub (hScale b.x01) (zEqv_refl _)))
      (zEqv_zAdd (zEqv_zSub (hScale b.x10) (zEqv_refl _)) (zEqv_zSub (hScale b.x11) (zEqv_refl _)))
  let r0 := ZPoly.ZExpr.sub (ZPoly.ZExpr.mul (eNat 4) e0) eLL
  let r1 := ZPoly.ZExpr.sub (ZPoly.ZExpr.mul (eNat 4) e1) eLL
  let r2 := ZPoly.ZExpr.sub (ZPoly.ZExpr.mul (eNat 4) e2) eLL
  let r3 := ZPoly.ZExpr.sub (ZPoly.ZExpr.mul (eNat 4) e3) eLL
  have hP : zEqv (ZPoly.evalExpr (blockEnv b) (ZPoly.ZExpr.add (ZPoly.ZExpr.add r0 r1) (ZPoly.ZExpr.add r2 r3)))
                 (ZPoly.evalExpr (blockEnv b) (ZPoly.ZExpr.const zZero)) :=
    ZPoly.zPoly_eqv (blockEnv b) _ _ rfl
  exact zEqv_trans h1 hP

theorem boxProj4_resid_orthogonal (b : Block2x2) :
    zEqv (blockDot (boxProj4 b) (boxResid4 b)) zZero := by
  let m := haarLL b
  let r0 := (boxResid4 b).x00
  let r1 := (boxResid4 b).x01
  let r2 := (boxResid4 b).x10
  let r3 := (boxResid4 b).x11
  have hfact : zEqv (zAdd (zAdd (zMul m r0) (zMul m r1)) (zAdd (zMul m r2) (zMul m r3)))
                    (zMul m (zAdd (zAdd r0 r1) (zAdd r2 r3))) :=
    zEqv_trans
      (zEqv_zAdd (zEqv_symm (zMul_add m r0 r1)) (zEqv_symm (zMul_add m r2 r3)))
      (zEqv_symm (zMul_add m (zAdd r0 r1) (zAdd r2 r3)))
  exact zEqv_trans hfact
    (zEqv_trans (zEqv_zMul (zEqv_refl m) (boxResid4_LL_zero b)) (zMul_zero m))

private theorem zSq_add_split_zEqv (m x : ZInt) :
    zEqv (zAdd (zAdd (zMul m m) (zMul (zSub x m) (zSub x m)))
               (zMul (zOfNat 2) (zMul m (zSub x m))))
         (zMul x x) := by
  let env : Nat → ZInt := fun | 0 => m | _ => x
  let em := ZPoly.ZExpr.var 0
  let ex := ZPoly.ZExpr.var 1
  let er := ZPoly.ZExpr.sub ex em
  let exprL := ZPoly.ZExpr.add (ZPoly.ZExpr.add (eSq em) (eSq er))
                               (ZPoly.ZExpr.mul (eNat 2) (ZPoly.ZExpr.mul em er))
  exact ZPoly.zPoly_eqv env exprL (eSq ex) rfl

/-- Exact orthogonal Pythagorean decomposition for `2x2` box pooling:
`16 * ||b||_F^2 = ||boxProj4 b||_F^2 + ||boxResid4 b||_F^2`. -/
theorem boxProj4_pythagorean_block (b : Block2x2) :
    16 * blockEnergy b = blockEnergy (boxProj4 b) + blockEnergy (boxResid4 b) := by
  apply zOfNat_inj
  let m := haarLL b
  let r0 := (boxResid4 b).x00
  let r1 := (boxResid4 b).x01
  let r2 := (boxResid4 b).x10
  let r3 := (boxResid4 b).x11
  have h16 : 16 * blockEnergy b = blockEnergy (blockScale 4 b) :=
    Eq.symm (blockEnergy_scale 4 b)
  rw [h16]
  have hsum4 : ∀ a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : ZInt,
      zEqv (zAdd (zAdd (zAdd (zAdd (zAdd a0 b0) c0) (zAdd (zAdd a1 b1) c1))
                       (zAdd (zAdd a2 b2) c2))
                 (zAdd (zAdd a3 b3) c3))
           (zAdd (zAdd (zAdd (zAdd (zAdd a0 a1) a2) a3)
                       (zAdd (zAdd (zAdd b0 b1) b2) b3))
                 (zAdd (zAdd c0 c1) (zAdd c2 c3))) := fun a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 => by
    have hpair : ∀ x1 y1 x2 y2 : ZInt,
        zEqv (zAdd (zAdd x1 y1) (zAdd x2 y2)) (zAdd (zAdd x1 x2) (zAdd y1 y2)) :=
      fun x1 y1 x2 y2 =>
        zEqv_trans (zAdd_assoc x1 y1 (zAdd x2 y2))
          (zEqv_trans (zEqv_zAdd (zEqv_refl x1)
            (zEqv_trans (zEqv_symm (zAdd_assoc y1 x2 y2))
              (zEqv_trans (zEqv_zAdd (zAdd_comm y1 x2) (zEqv_refl y2))
                (zAdd_assoc x2 y1 y2))))
            (zEqv_symm (zAdd_assoc x1 x2 (zAdd y1 y2))))
    have h01 := hpair (zAdd a0 b0) c0 (zAdd a1 b1) c1
    have h01' := zEqv_trans h01 (zEqv_zAdd (hpair a0 b0 a1 b1) (zEqv_refl _))
    have h23 := hpair (zAdd a2 b2) c2 (zAdd a3 b3) c3
    have h23' := zEqv_trans h23 (zEqv_zAdd (hpair a2 b2 a3 b3) (zEqv_refl _))
    have hall := zEqv_trans (zEqv_zAdd h01' h23')
      (hpair (zAdd (zAdd a0 a1) (zAdd b0 b1)) (zAdd c0 c1)
             (zAdd (zAdd a2 a3) (zAdd b2 b3)) (zAdd c2 c3))
    have hab := hpair (zAdd a0 a1) (zAdd b0 b1) (zAdd a2 a3) (zAdd b2 b3)
    have ha_assoc : zEqv (zAdd (zAdd a0 a1) (zAdd a2 a3)) (zAdd (zAdd (zAdd a0 a1) a2) a3) :=
      zEqv_symm (zAdd_assoc (zAdd a0 a1) a2 a3)
    have hb_assoc : zEqv (zAdd (zAdd b0 b1) (zAdd b2 b3)) (zAdd (zAdd (zAdd b0 b1) b2) b3) :=
      zEqv_symm (zAdd_assoc (zAdd b0 b1) b2 b3)
    have hcomb := zEqv_zAdd (zEqv_trans hab (zEqv_zAdd ha_assoc hb_assoc))
                            (zEqv_refl (zAdd (zAdd c0 c1) (zAdd c2 c3)))
    exact zEqv_trans
      (zAdd_assoc (zAdd (zAdd (zAdd a0 b0) c0) (zAdd (zAdd a1 b1) c1))
                  (zAdd (zAdd a2 b2) c2) (zAdd (zAdd a3 b3) c3))
      (zEqv_trans hall hcomb)
  have hS0 := zSq_add_split_zEqv m (zScale 4 b.x00)
  have hS1 := zSq_add_split_zEqv m (zScale 4 b.x01)
  have hS2 := zSq_add_split_zEqv m (zScale 4 b.x10)
  have hS3 := zSq_add_split_zEqv m (zScale 4 b.x11)
  have hLHS_sq : zEqv (zOfNat (blockEnergy (blockScale 4 b)))
                      (zAdd (zAdd (zAdd (zMul (zScale 4 b.x00) (zScale 4 b.x00))
                                        (zMul (zScale 4 b.x01) (zScale 4 b.x01)))
                                  (zMul (zScale 4 b.x10) (zScale 4 b.x10)))
                            (zMul (zScale 4 b.x11) (zScale 4 b.x11))) :=
    zEqv_trans (zOfNat_add4 _ _ _ _)
      (zEqv_zAdd (zEqv_zAdd (zEqv_zAdd (zEqv_ofNat_zSq _) (zEqv_ofNat_zSq _))
                            (zEqv_ofNat_zSq _)) (zEqv_ofNat_zSq _))
  have hSumEq : zEqv (zAdd (zAdd (zAdd (zMul (zScale 4 b.x00) (zScale 4 b.x00))
                                       (zMul (zScale 4 b.x01) (zScale 4 b.x01)))
                                 (zMul (zScale 4 b.x10) (zScale 4 b.x10)))
                           (zMul (zScale 4 b.x11) (zScale 4 b.x11)))
                     (zAdd (zAdd (zAdd (zAdd (zAdd (zMul m m) (zMul m m)) (zMul m m)) (zMul m m))
                                 (zAdd (zAdd (zAdd (zMul r0 r0) (zMul r1 r1)) (zMul r2 r2)) (zMul r3 r3)))
                           (zAdd (zAdd (zMul (zOfNat 2) (zMul m r0)) (zMul (zOfNat 2) (zMul m r1)))
                                 (zAdd (zMul (zOfNat 2) (zMul m r2)) (zMul (zOfNat 2) (zMul m r3))))) :=
    zEqv_trans
      (zEqv_symm (zEqv_zAdd (zEqv_zAdd (zEqv_zAdd hS0 hS1) hS2) hS3))
      (hsum4 _ _ _ _ _ _ _ _ _ _ _ _)
  have hCross0 : zEqv (zAdd (zAdd (zMul (zOfNat 2) (zMul m r0)) (zMul (zOfNat 2) (zMul m r1)))
                            (zAdd (zMul (zOfNat 2) (zMul m r2)) (zMul (zOfNat 2) (zMul m r3))))
                      zZero := by
    have h2 : zEqv (zAdd (zAdd (zMul (zOfNat 2) (zMul m r0)) (zMul (zOfNat 2) (zMul m r1)))
                         (zAdd (zMul (zOfNat 2) (zMul m r2)) (zMul (zOfNat 2) (zMul m r3))))
                   (zMul (zOfNat 2) (blockDot (boxProj4 b) (boxResid4 b))) :=
      zEqv_trans
        (zEqv_zAdd (zEqv_symm (zMul_add (zOfNat 2) (zMul m r0) (zMul m r1)))
                   (zEqv_symm (zMul_add (zOfNat 2) (zMul m r2) (zMul m r3))))
        (zEqv_symm (zMul_add (zOfNat 2) _ _))
    exact zEqv_trans h2 (zEqv_trans (zEqv_zMul (zEqv_refl _) (boxProj4_resid_orthogonal b)) (zMul_zero _))
  have hRHS_sq : zEqv (zOfNat (blockEnergy (boxProj4 b) + blockEnergy (boxResid4 b)))
                      (zAdd (zAdd (zAdd (zAdd (zMul m m) (zMul m m)) (zMul m m)) (zMul m m))
                            (zAdd (zAdd (zAdd (zMul r0 r0) (zMul r1 r1)) (zMul r2 r2)) (zMul r3 r3))) :=
    zEqv_trans (zOfNat_add _ _)
      (zEqv_zAdd
        (zEqv_trans (zOfNat_add4 _ _ _ _)
          (zEqv_zAdd (zEqv_zAdd (zEqv_zAdd (zEqv_ofNat_zSq m) (zEqv_ofNat_zSq m)) (zEqv_ofNat_zSq m)) (zEqv_ofNat_zSq m)))
        (zEqv_trans (zOfNat_add4 _ _ _ _)
          (zEqv_zAdd (zEqv_zAdd (zEqv_zAdd (zEqv_ofNat_zSq r0) (zEqv_ofNat_zSq r1)) (zEqv_ofNat_zSq r2)) (zEqv_ofNat_zSq r3))))
  exact zEqv_trans hLHS_sq
    (zEqv_trans hSumEq
      (zEqv_trans (zEqv_zAdd (zEqv_refl _) hCross0)
        (zEqv_trans (zAdd_zero _) (zEqv_symm hRHS_sq))))

theorem boxResid4_energy_exact (b : Block2x2) :
    blockEnergy (boxResid4 b) = 4 * highFreqEnergy b := by
  have hpyth := boxProj4_pythagorean_block b
  have hpars := haar_parseval_block b
  rw [boxProj4_energy_exact b] at hpyth
  have h16 : 16 * blockEnergy b = 4 * zSq (haarLL b) + 4 * highFreqEnergy b := by
    have hmul : 16 * blockEnergy b = 4 * (4 * blockEnergy b) :=
      NatAlg.mul_assoc_own 4 4 (blockEnergy b)
    rw [hmul, hpars]
    unfold haarEnergy haarTransform highFreqEnergy
    rw [Nat.add_assoc (zSq (haarLL b)), Nat.add_assoc (zSq (haarLL b)), Nat.mul_add]
  have heq : 4 * zSq (haarLL b) + blockEnergy (boxResid4 b) =
             4 * zSq (haarLL b) + 4 * highFreqEnergy b :=
    Eq.trans (Eq.symm hpyth) h16
  exact NatAlg.add_left_cancel_own heq

theorem boxProj4_linear_sub (a b : Block2x2) :
    blockEqv (boxProj4 (blockSub a b)) (blockSub (boxProj4 a) (boxProj4 b)) := by
  have hLL : zEqv (haarLL (blockSub a b)) (zSub (haarLL a) (haarLL b)) := by
    let env : Nat → ZInt := fun
      | 0 => a.x00 | 1 => a.x01 | 2 => a.x10 | 3 => a.x11
      | 4 => b.x00 | 5 => b.x01 | 6 => b.x10 | _ => b.x11
    let ea0 := ZPoly.ZExpr.var 0; let ea1 := ZPoly.ZExpr.var 1
    let ea2 := ZPoly.ZExpr.var 2; let ea3 := ZPoly.ZExpr.var 3
    let eb0 := ZPoly.ZExpr.var 4; let eb1 := ZPoly.ZExpr.var 5
    let eb2 := ZPoly.ZExpr.var 6; let eb3 := ZPoly.ZExpr.var 7
    let exprL := ZPoly.ZExpr.add
      (ZPoly.ZExpr.add (ZPoly.ZExpr.sub ea0 eb0) (ZPoly.ZExpr.sub ea1 eb1))
      (ZPoly.ZExpr.add (ZPoly.ZExpr.sub ea2 eb2) (ZPoly.ZExpr.sub ea3 eb3))
    let exprR := ZPoly.ZExpr.sub
      (ZPoly.ZExpr.add (ZPoly.ZExpr.add ea0 ea1) (ZPoly.ZExpr.add ea2 ea3))
      (ZPoly.ZExpr.add (ZPoly.ZExpr.add eb0 eb1) (ZPoly.ZExpr.add eb2 eb3))
    exact ZPoly.zPoly_eqv env exprL exprR rfl
  exact ⟨hLL, hLL, hLL, hLL⟩

-- ============================================================================
-- Section 3: Arbitrary 2N x 2N Grid Theorems
-- ============================================================================

theorem grid_boxProj4_highFreq_zero :
    ∀ g : List Block2x2, gridHighFreqEnergy (gridBoxProj4 g) = 0
  | [] => rfl
  | b :: bs => by
      show highFreqEnergy (boxProj4 b) + gridHighFreqEnergy (gridBoxProj4 bs) = 0
      rw [boxProj4_highFreq_zero b, grid_boxProj4_highFreq_zero bs]

theorem grid_boxProj4_pythagorean :
    ∀ g : List Block2x2,
      16 * gridEnergy g = gridEnergy (gridBoxProj4 g) + gridEnergy (gridBoxResid4 g)
  | [] => rfl
  | b :: bs => by
      show 16 * (blockEnergy b + gridEnergy bs) =
           (blockEnergy (boxProj4 b) + gridEnergy (gridBoxProj4 bs)) +
           (blockEnergy (boxResid4 b) + gridEnergy (gridBoxResid4 bs))
      rw [Nat.mul_add, boxProj4_pythagorean_block b, grid_boxProj4_pythagorean bs,
          Nat.add_assoc (blockEnergy (boxProj4 b)),
          Nat.add_left_comm (blockEnergy (boxResid4 b)) (gridEnergy (gridBoxProj4 bs)),
          ← Nat.add_assoc]

theorem grid_boxProj4_energy_le (g : List Block2x2) :
    gridEnergy (gridBoxProj4 g) ≤ 16 * gridEnergy g := by
  rw [grid_boxProj4_pythagorean g]
  exact Nat.le_add_right _ _

-- ============================================================================
-- Section 4: Nyquist Checkerboard / LH / HL Annihilation vs OCR Preservation
-- ============================================================================

theorem nyquist_checkerboard_haarLL_zero (v : ZInt) : zEqv (haarLL (nyquistBlock v)) zZero := by
  let env : Nat → ZInt := fun _ => v
  let ev := ZPoly.ZExpr.var 0
  exact ZPoly.zPoly_eqv env
    (ZPoly.ZExpr.add (ZPoly.ZExpr.add ev (ZPoly.ZExpr.neg ev))
                     (ZPoly.ZExpr.add (ZPoly.ZExpr.neg ev) ev))
    (ZPoly.ZExpr.const zZero) rfl

theorem nyquist_checkerboard_annihilated (v : ZInt) :
    blockEqv (boxProj4 (nyquistBlock v)) blockZero :=
  let h := nyquist_checkerboard_haarLL_zero v
  ⟨h, h, h, h⟩

theorem nyquist_checkerboard_proj_energy_zero (v : ZInt) :
    blockEnergy (boxProj4 (nyquistBlock v)) = 0 :=
  blockEqv_energy (nyquist_checkerboard_annihilated v)

theorem nyquist_checkerboard_energy_exact (v : ZInt) :
    blockEnergy (nyquistBlock v) = 4 * zSq v := by
  unfold blockEnergy nyquistBlock
  rw [zSq_neg v]
  exact blockEnergy_const v

theorem nyquist_checkerboard_all_energy_in_HH (v : ZInt) :
    zSq (haarHH (nyquistBlock v)) = 4 * blockEnergy (nyquistBlock v) := by
  have hHH : zEqv (haarHH (nyquistBlock v)) (zScale 4 v) := by
    let env : Nat → ZInt := fun _ => v
    let ev := ZPoly.ZExpr.var 0
    have hP : zEqv (ZPoly.evalExpr env
                     (ZPoly.ZExpr.sub (ZPoly.ZExpr.add ev ev)
                                      (ZPoly.ZExpr.add (ZPoly.ZExpr.neg ev) (ZPoly.ZExpr.neg ev))))
                   (ZPoly.evalExpr env (ZPoly.ZExpr.mul (eNat 4) ev)) :=
      ZPoly.zPoly_eqv env _ _ rfl
    exact zEqv_trans hP (zEqv_symm (zScale_eq_zMul 4 v))
  rw [zEqv_zSq hHH, zSq_scale, nyquist_checkerboard_energy_exact v, NatAlg.mul_assoc_own 4 4 (zSq v)]

theorem lh_carrier_annihilated (v : ZInt) : blockEqv (boxProj4 (lhBlock v)) blockZero := by
  have h : zEqv (haarLL (lhBlock v)) zZero := by
    let env : Nat → ZInt := fun _ => v
    let ev := ZPoly.ZExpr.var 0
    exact ZPoly.zPoly_eqv env
      (ZPoly.ZExpr.add (ZPoly.ZExpr.add ev ev)
                       (ZPoly.ZExpr.add (ZPoly.ZExpr.neg ev) (ZPoly.ZExpr.neg ev)))
      (ZPoly.ZExpr.const zZero) rfl
  exact ⟨h, h, h, h⟩

theorem hl_carrier_annihilated (v : ZInt) : blockEqv (boxProj4 (hlBlock v)) blockZero := by
  have h : zEqv (haarLL (hlBlock v)) zZero := by
    let env : Nat → ZInt := fun _ => v
    let ev := ZPoly.ZExpr.var 0
    exact ZPoly.zPoly_eqv env
      (ZPoly.ZExpr.add (ZPoly.ZExpr.add ev (ZPoly.ZExpr.neg ev))
                       (ZPoly.ZExpr.add ev (ZPoly.ZExpr.neg ev)))
      (ZPoly.ZExpr.const zZero) rfl
  exact ⟨h, h, h, h⟩

theorem nyquist_grid_annihilated :
    ∀ amps : List ZInt, gridEnergy (gridBoxProj4 (amps.map nyquistBlock)) = 0
  | [] => rfl
  | v :: vs => by
      show blockEnergy (boxProj4 (nyquistBlock v)) +
           gridEnergy (gridBoxProj4 (vs.map nyquistBlock)) = 0
      rw [nyquist_checkerboard_proj_energy_zero v, nyquist_grid_annihilated vs]

theorem ocr_constBlock_preserved (v : ZInt) :
    blockEqv (boxProj4 (constBlock v)) (blockScale 4 (constBlock v)) :=
  let h := constBlock_haarLL v
  ⟨h, h, h, h⟩

theorem ocr_constBlock_highFreq_zero (v : ZInt) : highFreqEnergy (constBlock v) = 0 := by
  unfold highFreqEnergy
  rw [zEqv_zSq (constBlock_haarLH v), zEqv_zSq (constBlock_haarHL v), zEqv_zSq (constBlock_haarHH v)]
  rfl

theorem ocr_constBlock_energy_preserved (v : ZInt) :
    blockEnergy (boxProj4 (constBlock v)) = 16 * blockEnergy (constBlock v) := by
  rw [blockEqv_energy (ocr_constBlock_preserved v), blockEnergy_scale 4 (constBlock v)]

theorem ocr_constBlock_resid_zero (v : ZInt) :
    blockEnergy (boxResid4 (constBlock v)) = 0 := by
  rw [boxResid4_energy_exact (constBlock v), ocr_constBlock_highFreq_zero v]

theorem ocr_grid_preserved_exact :
    ∀ strokes : List ZInt,
      gridEnergy (gridBoxProj4 (strokes.map constBlock)) = 16 * gridEnergy (strokes.map constBlock)
  | [] => rfl
  | v :: vs => by
      show blockEnergy (boxProj4 (constBlock v)) + gridEnergy (gridBoxProj4 (vs.map constBlock)) =
           16 * (blockEnergy (constBlock v) + gridEnergy (vs.map constBlock))
      rw [ocr_constBlock_energy_preserved v, ocr_grid_preserved_exact vs, Nat.mul_add]

theorem ocr_grid_resid_zero :
    ∀ strokes : List ZInt,
      gridEnergy (gridBoxResid4 (strokes.map constBlock)) = 0
  | [] => rfl
  | v :: vs => by
      show blockEnergy (boxResid4 (constBlock v)) + gridEnergy (gridBoxResid4 (vs.map constBlock)) = 0
      rw [ocr_constBlock_resid_zero v, ocr_grid_resid_zero vs]

/-- Exact linear separation: `box2x2` removes a Nyquist carrier superimposed on a
piecewise-constant OCR stroke with zero distortion of the underlying stroke. -/
theorem ocr_plus_nyquist_exact_recovery (v w : ZInt) :
    blockEqv (boxProj4 (blockAdd (constBlock v) (nyquistBlock w))) (blockScale 4 (constBlock v)) := by
  have hLL : zEqv (haarLL (blockAdd (constBlock v) (nyquistBlock w))) (zScale 4 v) := by
    let env : Nat → ZInt := fun | 0 => v | _ => w
    let ev := ZPoly.ZExpr.var 0
    let ew := ZPoly.ZExpr.var 1
    let exprL := ZPoly.ZExpr.add
      (ZPoly.ZExpr.add (ZPoly.ZExpr.add ev ew) (ZPoly.ZExpr.add ev (ZPoly.ZExpr.neg ew)))
      (ZPoly.ZExpr.add (ZPoly.ZExpr.add ev (ZPoly.ZExpr.neg ew)) (ZPoly.ZExpr.add ev ew))
    have hP : zEqv (ZPoly.evalExpr env exprL) (ZPoly.evalExpr env (ZPoly.ZExpr.mul (eNat 4) ev)) :=
      ZPoly.zPoly_eqv env exprL (ZPoly.ZExpr.mul (eNat 4) ev) rfl
    exact zEqv_trans hP (zEqv_symm (zScale_eq_zMul 4 v))
  exact ⟨hLL, hLL, hLL, hLL⟩

end SpectralPhaseObstruction
