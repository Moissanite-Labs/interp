-- SPDX-License-Identifier: Apache-2.0
-- Exact Cauchy-Schwarz inequality over arbitrary signed lists (List ZZ),
-- 2x2 box-filter Nyquist annihilation and exact L2 contraction,
-- seam attenuation contraction, and radial-clipping energy bounds.
import VisualTaint.ZZ

namespace VisualTaint

-- Constructive Nat monotonicity helpers (empty axiom lists)

theorem not_succ_le_self_own : ∀ (n : Nat), n + 1 ≤ n → False := by
  intro n
  induction n with
  | zero => intro h; cases h
  | succ n ih => intro h; exact ih (Nat.le_of_succ_le_succ h)

theorem mul_le_mul_left_own (k a b : Nat) (h : a ≤ b) : k * a ≤ k * b := by
  have heq : (b - a) + a = b := sub_add_cancel_own b a h
  rw [← heq, Nat.mul_add, Nat.add_comm]
  exact Nat.le_add_right (k * a) (k * (b - a))

theorem mul_le_mul_right_own (a b k : Nat) (h : a ≤ b) : a * k ≤ b * k := by
  rw [Nat.mul_comm a k, Nat.mul_comm b k]
  exact mul_le_mul_left_own k a b h

theorem mul_le_mul_own (a b c d : Nat) (hab : a ≤ b) (hcd : c ≤ d) :
    a * c ≤ b * d :=
  Nat.le_trans (mul_le_mul_right_own a b c hab) (mul_le_mul_left_own b c d hcd)

theorem add_le_add_own (a b c d : Nat) (hab : a ≤ b) (hcd : c ≤ d) :
    a + c ≤ b + d := by
  have h1 : (b - a) + a = b := sub_add_cancel_own b a hab
  have h2 : (d - c) + c = d := sub_add_cancel_own d c hcd
  rw [← h1, ← h2]
  have hr : ((b - a) + a) + ((d - c) + c) = (a + c) + ((b - a) + (d - c)) :=
    calc ((b - a) + a) + ((d - c) + c)
        = ((b - a) + (d - c)) + (a + c) := add_four_swap (b - a) a (d - c) c
      _ = (a + c) + ((b - a) + (d - c)) := Nat.add_comm _ _
  rw [hr]
  exact Nat.le_add_right (a + c) ((b - a) + (d - c))

theorem le_of_sq_le_sq (a b : Nat) (h : a * a ≤ b * b) : a ≤ b := by
  cases Nat.le_total a b with
  | inl hab => exact hab
  | inr hba =>
    cases Nat.eq_or_lt_of_le hba with
    | inl heq =>
      rw [heq]
      exact Nat.le_refl a
    | inr hlt =>
      have hsq : (b + 1) * (b + 1) ≤ a * a := mul_le_mul_own (b + 1) a (b + 1) a hlt hlt
      have hle : (b + 1) * (b + 1) ≤ b * b := Nat.le_trans hsq h
      have hexp : (b + 1) * (b + 1) = (b * b + (b + b)) + 1 := by
        rw [sq_add_expand, Nat.mul_one, Nat.mul_one, two_mul_own]
        calc b * b + 1 + (b + b)
            = b * b + (1 + (b + b)) := Nat.add_assoc _ _ _
          _ = b * b + ((b + b) + 1) := congrArg (fun t => b * b + t) (Nat.add_comm 1 (b + b))
          _ = (b * b + (b + b)) + 1 := (Nat.add_assoc _ _ _).symm
      rw [hexp] at hle
      have hle2 : b * b + 1 ≤ (b * b + (b + b)) + 1 :=
        add_le_add_own (b * b) (b * b + (b + b)) 1 1 (Nat.le_add_right _ _) (Nat.le_refl 1)
      exact (not_succ_le_self_own (b * b) (Nat.le_trans hle2 hle)).elim

-- Lagrange identity and 2-term / 4-term Cauchy-Schwarz over Nat

theorem cs_identity (a b c d : Nat) :
    (a * a + c * c) * (b * b + d * d)
      = (a * b + c * d) * (a * b + c * d)
        + ((a * d - b * c) * (a * d - b * c)
          + (b * c - a * d) * (b * c - a * d)) := by
  have hM : (a * d) * (b * c) = (a * b) * (c * d) :=
    Eq.trans (mul24 a d b c)
      (congrArg (fun t => (a * b) * t) (Nat.mul_comm d c))
  have hsq := sq_trunc (a * d) (b * c)
  rw [hM] at hsq
  have eL : (a * a + c * c) * (b * b + d * d)
      = (a * b) * (a * b)
        + ((a * d) * (a * d) + ((b * c) * (b * c) + (c * d) * (c * d))) := by
    rw [add_mul_distrib, Nat.mul_add, Nat.mul_add,
      mul24 a a b b, mul24 a a d d, mul24 c c b b, mul24 c c d d,
      Nat.mul_comm c b,
      Nat.add_assoc ((a * b) * (a * b)) ((a * d) * (a * d))
        ((b * c) * (b * c) + (c * d) * (c * d))]
  have e1 : (a * b + c * d) * (a * b + c * d)
      = (a * b) * (a * b) + (c * d) * (c * d) + 2 * ((a * b) * (c * d)) := by
    rw [add_mul_distrib, Nat.mul_add, Nat.mul_add,
      Nat.mul_comm (c * d) (a * b), two_mul_own]
    exact sum_rearr3 _ _ _
  have eR : (a * b + c * d) * (a * b + c * d)
        + ((a * d - b * c) * (a * d - b * c)
          + (b * c - a * d) * (b * c - a * d))
      = (a * b) * (a * b)
        + ((a * d) * (a * d) + ((b * c) * (b * c) + (c * d) * (c * d))) := by
    rw [e1]
    calc ((a * b) * (a * b) + (c * d) * (c * d) + 2 * ((a * b) * (c * d)))
          + ((a * d - b * c) * (a * d - b * c)
            + (b * c - a * d) * (b * c - a * d))
        = ((a * b) * (a * b) + (c * d) * (c * d))
          + (2 * ((a * b) * (c * d))
            + ((a * d - b * c) * (a * d - b * c)
              + (b * c - a * d) * (b * c - a * d))) := Nat.add_assoc _ _ _
      _ = ((a * b) * (a * b) + (c * d) * (c * d))
          + ((a * d) * (a * d) + (b * c) * (b * c)) :=
          congrArg (fun t => ((a * b) * (a * b) + (c * d) * (c * d)) + t)
            (Eq.trans (Nat.add_comm _ _) hsq.symm)
      _ = (a * b) * (a * b)
          + ((a * d) * (a * d) + ((b * c) * (b * c) + (c * d) * (c * d))) :=
          Eq.trans (Nat.add_assoc _ _ _)
            (congrArg (fun t => (a * b) * (a * b) + t)
              (Eq.trans (Nat.add_left_comm ((c * d) * (c * d)) ((a * d) * (a * d))
                  ((b * c) * (b * c)))
                (congrArg (fun t => (a * d) * (a * d) + t)
                  (Nat.add_comm ((c * d) * (c * d)) ((b * c) * (b * c))))))
  rw [eL, eR]

theorem cs_le (a b c d : Nat) :
    (a * b + c * d) * (a * b + c * d)
      ≤ (a * a + c * c) * (b * b + d * d) := by
  rw [cs_identity]
  exact Nat.le_add_right _ _

theorem cs_two_le (a b : Nat) :
    (a + b) * (a + b) ≤ 2 * (a * a + b * b) := by
  have h := cs_le a 1 b 1
  rw [Nat.mul_one, Nat.mul_one] at h
  have h2 : (a * a + b * b) * (1 * 1 + 1 * 1) = 2 * (a * a + b * b) := by
    show (a * a + b * b) * 2 = 2 * (a * a + b * b)
    exact Nat.mul_comm _ _
  rw [h2] at h
  exact h

theorem four_mul_le_add_sq (u v : Nat) :
    4 * (u * v) ≤ (u + v) * (u + v) := by
  rw [sq_add_expand, sq_trunc u v]
  have h4 : 4 * (u * v) = 2 * (u * v) + 2 * (u * v) := by
    show (2 + 2) * (u * v) = 2 * (u * v) + 2 * (u * v)
    exact add_mul_distrib 2 2 (u * v)
  rw [h4, Nat.add_assoc]
  exact Nat.le_add_left _ _

theorem cs_four_le (a b c d : Nat) :
    (a + b + c + d) * (a + b + c + d)
      ≤ 4 * (a * a + b * b + c * c + d * d) := by
  have h1 : (a + b + c + d) = (a + b) + (c + d) := Nat.add_assoc (a + b) c d
  rw [h1]
  have h2 := cs_two_le (a + b) (c + d)
  have h3 := cs_two_le a b
  have h4 := cs_two_le c d
  have h5 : 2 * ((a + b) * (a + b) + (c + d) * (c + d))
      ≤ 2 * (2 * (a * a + b * b) + 2 * (c * c + d * d)) :=
    mul_le_mul_left_own 2 _ _ (add_le_add_own _ _ _ _ h3 h4)
  have h6 : 2 * (2 * (a * a + b * b) + 2 * (c * c + d * d))
      = 4 * (a * a + b * b + c * c + d * d) := by
    rw [← Nat.mul_add 2 (a * a + b * b) (c * c + d * d), mul_assoc_own]
    show 4 * ((a * a + b * b) + (c * c + d * d)) = 4 * (((a * a + b * b) + c * c) + d * d)
    rw [Nat.add_assoc (a * a + b * b) (c * c) (d * d)]
  rw [h6] at h5
  exact Nat.le_trans h2 h5

-- Arbitrary-length signed Cauchy-Schwarz over List ZZ

def zzDot : List ZZ -> List ZZ -> ZZ
  | [], _ => ⟨0, 0⟩
  | _, [] => ⟨0, 0⟩
  | w :: ws, x :: xs => zzAdd (zzMul w x) (zzDot ws xs)

theorem cs_step_nat (a b q ew ex : Nat) (hq : q * q ≤ ew * ex) :
    (a * b + q) * (a * b + q) ≤ (a * a + ew) * (b * b + ex) := by
  have hcross_sq :
      (2 * (a * b * q)) * (2 * (a * b * q))
        ≤ (a * a * ex + b * b * ew) * (a * a * ex + b * b * ew) := by
    have h1 : (2 * (a * b * q)) * (2 * (a * b * q))
        = 4 * ((a * a * (b * b)) * (q * q)) := by
      rw [mul24 2 (a * b * q) 2 (a * b * q)]
      show 4 * ((a * b * q) * (a * b * q)) = 4 * ((a * a * (b * b)) * (q * q))
      apply congrArg (fun t => 4 * t)
      rw [mul24 (a * b) q (a * b) q, mul24 a b a b]
    have h2 : 4 * ((a * a * (b * b)) * (q * q))
        ≤ 4 * ((a * a * (b * b)) * (ew * ex)) :=
      mul_le_mul_left_own 4 _ _ (mul_le_mul_left_own (a * a * (b * b)) _ _ hq)
    have h3 : (a * a * (b * b)) * (ew * ex) = (a * a * ex) * (b * b * ew) :=
      calc (a * a * (b * b)) * (ew * ex)
          = (a * a * (b * b)) * (ex * ew) :=
              congrArg (fun t => (a * a * (b * b)) * t) (Nat.mul_comm ew ex)
        _ = (a * a * ex) * (b * b * ew) := mul24 (a * a) (b * b) ex ew
    rw [h3] at h2
    rw [h1]
    exact Nat.le_trans h2 (four_mul_le_add_sq (a * a * ex) (b * b * ew))
  have hcross : 2 * (a * b * q) ≤ a * a * ex + b * b * ew :=
    le_of_sq_le_sq _ _ hcross_sq
  rw [sq_add_expand]
  have hL : (a * b) * (a * b) + q * q + 2 * (a * b * q)
      ≤ a * a * (b * b) + ew * ex + (a * a * ex + b * b * ew) := by
    rw [mul24 a b a b]
    exact add_le_add_own _ _ _ _ (add_le_add_own _ _ _ _ (Nat.le_refl _) hq) hcross
  have hR : a * a * (b * b) + ew * ex + (a * a * ex + b * b * ew)
      = (a * a + ew) * (b * b + ex) := by
    rw [add_mul_distrib, Nat.mul_add, Nat.mul_add, Nat.mul_comm ew (b * b)]
    calc a * a * (b * b) + ew * ex + (a * a * ex + b * b * ew)
        = (a * a * (b * b) + a * a * ex) + (ew * ex + b * b * ew) :=
            add_four_swap (a * a * (b * b)) (ew * ex) (a * a * ex) (b * b * ew)
      _ = (a * a * (b * b) + a * a * ex) + (b * b * ew + ew * ex) :=
            congrArg (fun t => (a * a * (b * b) + a * a * ex) + t) (Nat.add_comm _ _)
  rw [← hR]
  exact hL

theorem cs_list_le : ∀ (ws xs : List ZZ),
    zzSq (zzDot ws xs) ≤ zzEnergy ws * zzEnergy xs := by
  intro ws
  induction ws with
  | nil =>
    intro xs
    show zzSq ⟨0, 0⟩ ≤ 0 * zzEnergy xs
    rw [zzSq_eq_zero_of_eq ⟨0, 0⟩ rfl]
    exact Nat.zero_le _
  | cons w ws ih =>
    intro xs
    cases xs with
    | nil =>
      show zzSq ⟨0, 0⟩ ≤ zzEnergy (w :: ws) * 0
      rw [zzSq_eq_zero_of_eq ⟨0, 0⟩ rfl]
      exact Nat.zero_le _
    | cons x xs =>
      show zzSq (zzAdd (zzMul w x) (zzDot ws xs))
        ≤ (zzSq w + zzEnergy ws) * (zzSq x + zzEnergy xs)
      have htri : zzAbs (zzAdd (zzMul w x) (zzDot ws xs))
          ≤ zzAbs w * zzAbs x + zzAbs (zzDot ws xs) := by
        rw [← zzAbs_mul w x]
        exact zzAbs_add_le (zzMul w x) (zzDot ws xs)
      have hsq : zzSq (zzAdd (zzMul w x) (zzDot ws xs))
          ≤ (zzAbs w * zzAbs x + zzAbs (zzDot ws xs))
            * (zzAbs w * zzAbs x + zzAbs (zzDot ws xs)) := by
        rw [zzSq_eq_zzAbs_sq]
        exact mul_le_mul_own _ _ _ _ htri htri
      have hih : zzAbs (zzDot ws xs) * zzAbs (zzDot ws xs)
          ≤ zzEnergy ws * zzEnergy xs := by
        rw [← zzSq_eq_zzAbs_sq]
        exact ih xs
      have hstep := cs_step_nat (zzAbs w) (zzAbs x) (zzAbs (zzDot ws xs))
        (zzEnergy ws) (zzEnergy xs) hih
      rw [← zzSq_eq_zzAbs_sq w, ← zzSq_eq_zzAbs_sq x] at hstep
      exact Nat.le_trans hsq hstep

-- 2x2 box-filter Nyquist annihilation and exact L2 contraction over ZZ

def box4 (a b c d : ZZ) : ZZ := zzAdd (zzAdd a b) (zzAdd c d)

theorem box_nyquist_row_eqv (a b : ZZ) :
    zzEqv (box4 a (zzNeg a) b (zzNeg b)) ⟨0, 0⟩ := by
  unfold zzEqv box4 zzAdd zzNeg
  rw [Nat.add_zero, Nat.zero_add, Nat.add_comm a.pos a.neg, Nat.add_comm b.pos b.neg]

theorem box_nyquist_row_sq (a b : ZZ) :
    zzSq (box4 a (zzNeg a) b (zzNeg b)) = 0 := by
  rw [zzSq_eqv _ _ (box_nyquist_row_eqv a b)]
  exact zzSq_eq_zero_of_eq ⟨0, 0⟩ rfl

theorem box_nyquist_col_eqv (a b : ZZ) :
    zzEqv (box4 a b (zzNeg a) (zzNeg b)) ⟨0, 0⟩ := by
  unfold zzEqv box4 zzAdd zzNeg
  rw [Nat.add_zero, Nat.zero_add]
  calc (a.pos + b.pos) + (a.neg + b.neg)
      = (a.neg + b.neg) + (a.pos + b.pos) := Nat.add_comm _ _

theorem box_nyquist_col_sq (a b : ZZ) :
    zzSq (box4 a b (zzNeg a) (zzNeg b)) = 0 := by
  rw [zzSq_eqv _ _ (box_nyquist_col_eqv a b)]
  exact zzSq_eq_zero_of_eq ⟨0, 0⟩ rfl

theorem box_nyquist_eqv (a : Nat) :
    zzEqv (box4 (zzOfNat a) (zzOfNeg a) (zzOfNeg a) (zzOfNat a)) ⟨0, 0⟩ :=
  box_nyquist_row_eqv (zzOfNat a) (zzOfNeg a)

theorem box_nyquist_sq (a : Nat) :
    zzSq (box4 (zzOfNat a) (zzOfNeg a) (zzOfNeg a) (zzOfNat a)) = 0 :=
  box_nyquist_row_sq (zzOfNat a) (zzOfNeg a)

theorem box4_l2_contraction (a b c d : ZZ) :
    zzSq (box4 a b c d) ≤ 4 * (zzSq a + zzSq b + zzSq c + zzSq d) := by
  have h1 : zzAbs (box4 a b c d)
      ≤ zzAbs a + zzAbs b + zzAbs c + zzAbs d := by
    unfold box4
    have hab : zzAbs (zzAdd a b) ≤ zzAbs a + zzAbs b := zzAbs_add_le a b
    have hcd : zzAbs (zzAdd c d) ≤ zzAbs c + zzAbs d := zzAbs_add_le c d
    have hall : zzAbs (zzAdd (zzAdd a b) (zzAdd c d))
        ≤ zzAbs (zzAdd a b) + zzAbs (zzAdd c d) := zzAbs_add_le _ _
    have hsum := Nat.le_trans hall (add_le_add_own _ _ _ _ hab hcd)
    rw [← Nat.add_assoc (zzAbs a + zzAbs b) (zzAbs c) (zzAbs d)] at hsum
    exact hsum
  have hsq : zzSq (box4 a b c d)
      ≤ (zzAbs a + zzAbs b + zzAbs c + zzAbs d)
        * (zzAbs a + zzAbs b + zzAbs c + zzAbs d) := by
    rw [zzSq_eq_zzAbs_sq]
    exact mul_le_mul_own _ _ _ _ h1 h1
  have h4 := cs_four_le (zzAbs a) (zzAbs b) (zzAbs c) (zzAbs d)
  rw [← zzSq_eq_zzAbs_sq a, ← zzSq_eq_zzAbs_sq b,
      ← zzSq_eq_zzAbs_sq c, ← zzSq_eq_zzAbs_sq d] at h4
  exact Nat.le_trans hsq h4

theorem box4_block_energy_contraction (a b c d : ZZ) :
    4 * zzSq (box4 a b c d) ≤ 16 * (zzSq a + zzSq b + zzSq c + zzSq d) := by
  have h := mul_le_mul_left_own 4 _ _ (box4_l2_contraction a b c d)
  rw [mul_assoc_own] at h
  exact h

-- Seam attenuation and radial clipping exact contraction bounds

theorem zzSq_scale4 (a : ZZ) :
    zzSq (zzScale 4 a) = 16 * zzSq a :=
  zzSq_scale 4 a

theorem seam_att_contraction (k : Nat) (hk : 1 ≤ k) (a : ZZ) :
    zzSq a ≤ zzSq (zzScale k a) := by
  rw [zzSq_scale]
  have hkk : 1 ≤ k * k := mul_le_mul_own 1 k 1 k hk hk
  have hmul := mul_le_mul_right_own 1 (k * k) (zzSq a) hkk
  rw [Nat.one_mul] at hmul
  exact hmul

theorem contraction_le (a : ZZ) :
    zzSq a ≤ zzSq (zzScale 4 a) :=
  seam_att_contraction 4 (Nat.succ_le_succ (Nat.zero_le 3)) a

theorem radial_clip_energy_bound (r2 e : Nat) (h : r2 ≤ e) :
    (r2 * r2) * e ≤ r2 * (e * e) := by
  have h1 : r2 * r2 ≤ r2 * e := mul_le_mul_left_own r2 r2 e h
  have h2 : (r2 * r2) * e ≤ (r2 * e) * e := mul_le_mul_right_own (r2 * r2) (r2 * e) e h1
  rw [← mul_assoc_own r2 e e] at h2
  exact h2

end VisualTaint
