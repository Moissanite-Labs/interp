-- SPDX-License-Identifier: Apache-2.0
-- Exact Nat algebra helpers, Cauchy-Schwarz identity over Nat,
-- and 2x2 box-filter Nyquist annihilation over ZZ.
-- Helper lemmas that would otherwise pull extra axioms from the
-- core library are proved here from rfl and clean Nat lemmas.
import VisualTaint.ZZ

namespace VisualTaint

theorem add_mul_distrib (a b c : Nat) : (a + b) * c = a * c + b * c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    show (a + b) * c + (a + b) = a * c + a + (b * c + b)
    rw [ih]
    calc (a * c + b * c) + (a + b)
        = a * c + (b * c + (a + b)) := Nat.add_assoc _ _ _
      _ = a * c + (a + (b * c + b)) :=
          congrArg (fun t => a * c + t) (Nat.add_left_comm (b * c) a b)
      _ = (a * c + a) + (b * c + b) :=
          (Nat.add_assoc (a * c) a (b * c + b)).symm

theorem mul_assoc_own (a b c : Nat) : a * (b * c) = (a * b) * c := by
  induction a with
  | zero => rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
  | succ a ih =>
    rw [Nat.succ_mul, ih, Nat.succ_mul a b, add_mul_distrib]

theorem mul24 (a b c d : Nat) : (a * b) * (c * d) = (a * c) * (b * d) :=
  calc (a * b) * (c * d) = a * (b * (c * d)) :=
        (mul_assoc_own a b (c * d)).symm
    _ = a * ((b * c) * d) :=
        congrArg (fun t => a * t) (mul_assoc_own b c d)
    _ = a * ((c * b) * d) :=
        congrArg (fun t => a * t)
          (congrArg (fun t => t * d) (Nat.mul_comm b c))
    _ = a * (c * (b * d)) :=
        congrArg (fun t => a * t) (mul_assoc_own c b d).symm
    _ = (a * c) * (b * d) := mul_assoc_own a c (b * d)

theorem succ_sub_succ_own : ∀ (a b : Nat), (a + 1) - (b + 1) = a - b := by
  intro a b
  induction b with
  | zero => rfl
  | succ b ih =>
    show Nat.pred ((a + 1) - (b + 1)) = Nat.pred (a - b)
    rw [ih]

theorem sub_eq_zero_own : ∀ (b a : Nat), a ≤ b → a - b = 0 := by
  intro b
  induction b with
  | zero =>
    intro a h
    cases a with
    | zero => rfl
    | succ a => cases h
  | succ b ih =>
    intro a h
    cases a with
    | zero => exact Nat.zero_sub _
    | succ a =>
      rw [succ_sub_succ_own]
      exact ih a (Nat.le_of_succ_le_succ h)

theorem sub_add_cancel_own : ∀ (b a : Nat), a ≤ b → (b - a) + a = b := by
  intro b
  induction b with
  | zero =>
    intro a h
    cases a with
    | zero => rfl
    | succ a => cases h
  | succ b ih =>
    intro a h
    cases a with
    | zero => rfl
    | succ a =>
      rw [succ_sub_succ_own, ← Nat.add_assoc, ih a (Nat.le_of_succ_le_succ h)]

theorem two_mul_own (z : Nat) : 2 * z = z + z := by
  rw [Nat.mul_comm 2 z]
  show z * 1 + z = z + z
  have h1 : z * 1 = z := by
    show z * 0 + z = z
    rw [Nat.mul_zero, Nat.zero_add]
  rw [h1]

theorem sum_rearr (X W M : Nat) :
    X + (W + (M + (M + X))) = W + ((M + X) + (M + X)) :=
  calc X + (W + (M + (M + X))) = W + (X + (M + (M + X))) :=
        Nat.add_left_comm X W _
    _ = W + ((X + M) + (M + X)) :=
        congrArg (fun t => W + t) (Nat.add_assoc X M (M + X)).symm
    _ = W + ((M + X) + (M + X)) :=
        congrArg (fun t => W + t)
          (congrArg (fun t => t + (M + X)) (Nat.add_comm X M))

theorem sum_rearr2 (W M Y : Nat) :
    (W + (M + (M + Y))) + Y = W + ((M + Y) + (M + Y)) :=
  calc (W + (M + (M + Y))) + Y = W + ((M + (M + Y)) + Y) :=
        Nat.add_assoc W _ Y
    _ = W + (((M + Y) + M) + Y) :=
        congrArg (fun t => W + t)
          (congrArg (fun t => t + Y) (Nat.add_comm M (M + Y)))
    _ = W + ((M + Y) + (M + Y)) :=
        congrArg (fun t => W + t) (Nat.add_assoc (M + Y) M Y)

theorem sum_rearr3 (P Q M : Nat) :
    (P + M) + (M + Q) = (P + Q) + (M + M) :=
  calc (P + M) + (M + Q) = P + (M + (M + Q)) := Nat.add_assoc P M _
    _ = P + ((M + M) + Q) :=
        congrArg (fun t => P + t) (Nat.add_assoc M M Q).symm
    _ = P + (Q + (M + M)) :=
        congrArg (fun t => P + t) (Nat.add_comm (M + M) Q)
    _ = (P + Q) + (M + M) := (Nat.add_assoc P Q (M + M)).symm

theorem sq_trunc (x y : Nat) :
    x * x + y * y = (x - y) * (x - y) + (y - x) * (y - x) + 2 * (x * y) := by
  cases Nat.le_total x y with
  | inl h =>
    have hx : x - y = 0 := sub_eq_zero_own y x h
    have hy : (y - x) + x = y := sub_add_cancel_own y x h
    have e1 : x * y = x * (y - x) + x * x :=
      Eq.trans (congrArg (fun t => x * t) hy.symm) (Nat.mul_add x (y - x) x)
    have expand : y * y
        = (y - x) * (y - x) + (x * (y - x) + (x * (y - x) + x * x)) := by
      have h2 : y * y = ((y - x) + x) * ((y - x) + x) := by rw [hy]
      rw [h2, add_mul_distrib, Nat.mul_add, Nat.mul_add,
        Nat.mul_comm x (y - x)]
      exact Nat.add_assoc _ _ _
    rw [hx, Nat.mul_zero, Nat.zero_add, expand, e1, two_mul_own,
      Nat.mul_comm x (y - x)]
    exact sum_rearr _ _ _
  | inr h =>
    have hx : y - x = 0 := sub_eq_zero_own x y h
    have hy : (x - y) + y = x := sub_add_cancel_own x y h
    have e1 : y * x = y * (x - y) + y * y :=
      Eq.trans (congrArg (fun t => y * t) hy.symm) (Nat.mul_add y (x - y) y)
    have e2 : x * y = y * (x - y) + y * y :=
      Eq.trans (Nat.mul_comm x y) e1
    have expand : x * x
        = (x - y) * (x - y) + (y * (x - y) + (y * (x - y) + y * y)) := by
      have h2 : x * x = ((x - y) + y) * ((x - y) + y) := by rw [hy]
      rw [h2, add_mul_distrib, Nat.mul_add, Nat.mul_add,
        Nat.mul_comm y (x - y)]
      exact Nat.add_assoc _ _ _
    rw [hx, Nat.mul_zero, Nat.add_zero, expand, e2, two_mul_own]
    exact sum_rearr2 _ _ _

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

theorem cs_instance_global : 416 * 416 ≤ 178 * 1024 := by decide

def box4 (a b c d : ZZ) : ZZ := zzAdd (zzAdd a b) (zzAdd c d)

theorem box_nyquist_eqv (a : Nat) :
    zzEqv (box4 (zzOfNat a) (zzOfNeg a) (zzOfNeg a) (zzOfNat a)) ⟨0, 0⟩ := by
  show ((a + 0) + (0 + a)) + 0 = 0 + ((0 + a) + (a + 0))
  calc ((a + 0) + (0 + a)) + 0 = (a + 0) + (0 + a) := Nat.add_zero _
    _ = a + (0 + a) :=
        congrArg (fun t => t + (0 + a)) (Nat.add_zero a)
    _ = a + a := congrArg (fun t => a + t) (Nat.zero_add a)
    _ = 0 + (a + a) := (Nat.zero_add (a + a)).symm
    _ = 0 + ((0 + a) + (a + 0)) :=
        congrArg (fun t => 0 + t)
          (Eq.trans (congrArg (fun t => a + t) (Nat.add_zero a).symm)
            (congrArg (fun t => t + (a + 0)) (Nat.zero_add a).symm))

theorem box_nyquist_sq (a : Nat) :
    zzSq (box4 (zzOfNat a) (zzOfNeg a) (zzOfNeg a) (zzOfNat a)) = 0 := by
  have hP : ((a + 0) + (0 + a)) = a + a :=
    Eq.trans (congrArg (fun t => t + (0 + a)) (Nat.add_zero a))
      (congrArg (fun t => a + t) (Nat.zero_add a))
  have hQ : ((0 + a) + (a + 0)) = a + a :=
    Eq.trans (congrArg (fun t => t + (a + 0)) (Nat.zero_add a))
      (congrArg (fun t => a + t) (Nat.add_zero a))
  show ((a + 0) + (0 + a) - ((0 + a) + (a + 0)))
      * ((a + 0) + (0 + a) - ((0 + a) + (a + 0)))
    + ((0 + a) + (a + 0) - ((a + 0) + (0 + a)))
      * ((0 + a) + (a + 0) - ((a + 0) + (0 + a))) = 0
  rw [hP, hQ, Nat.sub_self]

theorem zzSq_scale4 (a : Nat) :
    zzSq (zzOfNat (4 * a)) = 16 * (a * a) := by
  rw [zzOfNat_sq]
  show (4 * a) * (4 * a) = 16 * (a * a)
  rw [mul24 4 a 4 a]

theorem contraction_le (a : Nat) :
    zzSq (zzOfNat a) ≤ zzSq (zzOfNat (4 * a)) := by
  rw [zzOfNat_sq, zzSq_scale4]
  have e16 : ∀ z : Nat, 16 * z = z + 15 * z := by
    intro z
    show (15 + 1) * z = z + 15 * z
    rw [add_mul_distrib]
    show 15 * z + 1 * z = z + 15 * z
    have h1 : (1 : Nat) * z = z := by
      show 1 * z = z
      rw [Nat.one_mul]
    rw [h1, Nat.add_comm]
  rw [e16]
  exact Nat.le_add_right _ _

end VisualTaint
