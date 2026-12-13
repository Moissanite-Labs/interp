-- SPDX-License-Identifier: MIT
-- Pure-Init Lean 4.36.0 exact signed-integer (ZInt) algebra, zero-axiom
-- commutative ring reflection engine (ZPoly), and arbitrary-length vector
-- inner product / Cauchy-Schwarz inequalities (0 Mathlib, 0 Classical.choice,
-- 0 propext, 0 Quot.sound, 0 sorry).

namespace SpectralPhaseObstruction

-- ============================================================================
-- Section 1: Pure-Nat Zero-Axiom Arithmetic Helpers
-- ============================================================================

namespace NatAlg

theorem add_mul_own (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add c a b, Nat.mul_comm c a, Nat.mul_comm c b]

theorem mul_assoc_own (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rw [Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, ih, Nat.mul_add]

theorem mul_left_comm_own (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc_own a b c, Nat.mul_comm a b, mul_assoc_own b a c]

theorem succ_inj_own {x y : Nat} (h : Nat.succ x = Nat.succ y) : x = y := by
  injection h

theorem add_right_cancel_own : ∀ {a b c : Nat}, a + c = b + c → a = b
  | _, _, 0, h => by rw [Nat.add_zero, Nat.add_zero] at h; exact h
  | _, _, _ + 1, h => by
      rw [Nat.add_succ, Nat.add_succ] at h
      exact add_right_cancel_own (succ_inj_own h)

theorem add_left_cancel_own {a b c : Nat} (h : a + b = a + c) : b = c := by
  rw [Nat.add_comm a b, Nat.add_comm a c] at h
  exact add_right_cancel_own h

theorem add_eq_zero_own : ∀ {a b : Nat}, a + b = 0 → a = 0 ∧ b = 0
  | 0, _, h => ⟨rfl, Eq.trans (Eq.symm (Nat.zero_add _)) h⟩
  | _ + 1, _, h => by rw [Nat.succ_add] at h; cases h

theorem mul_eq_zero_own : ∀ {a b : Nat}, a * b = 0 → a = 0 ∨ b = 0
  | 0, _, _ => Or.inl rfl
  | _, 0, _ => Or.inr rfl
  | _ + 1, _ + 1, h => by
      rw [Nat.mul_succ, Nat.add_succ] at h
      cases h

theorem mul_self_eq_zero_own {a : Nat} (h : a * a = 0) : a = 0 :=
  match mul_eq_zero_own h with
  | Or.inl hz => hz
  | Or.inr hz => hz

theorem sub_self_own (n : Nat) : n - n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.succ_sub_succ]; exact ih

theorem sub_eq_zero_of_le_own : ∀ {n m : Nat}, n ≤ m → n - m = 0
  | 0, m, _ => Nat.zero_sub m
  | _ + 1, 0, h => nomatch h
  | _ + 1, _ + 1, h => by
      rw [Nat.succ_sub_succ]
      exact sub_eq_zero_of_le_own (Nat.le_of_succ_le_succ h)

theorem add_sub_cancel_own (n m : Nat) : n + m - m = n := by
  induction m with
  | zero => rw [Nat.add_zero, Nat.sub_zero]
  | succ m ih => rw [Nat.add_succ, Nat.succ_sub_succ]; exact ih

theorem sub_add_cancel_own : ∀ {m n : Nat}, m ≤ n → n - m + m = n
  | 0, n, _ => by rw [Nat.sub_zero, Nat.add_zero]
  | _ + 1, 0, h => nomatch h
  | _ + 1, _ + 1, h => by
      rw [Nat.succ_sub_succ, Nat.add_succ]
      exact congrArg Nat.succ (sub_add_cancel_own (Nat.le_of_succ_le_succ h))

theorem le_of_sub_eq_zero_own : ∀ {a b : Nat}, a - b = 0 → a ≤ b
  | 0, b, _ => Nat.zero_le b
  | _ + 1, 0, h => nomatch h
  | _ + 1, _ + 1, h => by
      rw [Nat.succ_sub_succ] at h
      exact Nat.succ_le_succ (le_of_sub_eq_zero_own h)

theorem add_le_add_own {a b c d : Nat} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d :=
  Nat.add_le_add hab hcd

theorem mul_le_mul_own {a b c d : Nat} (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d :=
  Nat.mul_le_mul hab hcd

theorem mul_le_mul_left_own (k : Nat) {a b : Nat} (h : a ≤ b) : k * a ≤ k * b :=
  Nat.mul_le_mul (Nat.le_refl k) h

theorem mul_le_mul_right_own (k : Nat) {a b : Nat} (h : a ≤ b) : a * k ≤ b * k :=
  Nat.mul_le_mul h (Nat.le_refl k)

theorem not_succ_le_self_own : ∀ (n : Nat), n + 1 ≤ n → False
  | 0, h => nomatch h
  | n + 1, h => not_succ_le_self_own n (Nat.le_of_succ_le_succ h)

theorem lt_of_le_of_ne_own : ∀ {a b : Nat}, a ≤ b → a ≠ b → a < b
  | _, _, hab, hne =>
      match Nat.eq_or_lt_of_le hab with
      | Or.inl heq => absurd heq hne
      | Or.inr hlt => hlt

theorem mul_pos_own : ∀ {a b : Nat}, 0 < a → 0 < b → 0 < a * b
  | 0, _, ha, _ => nomatch ha
  | _, 0, _, hb => nomatch hb
  | _ + 1, _ + 1, _, _ => by
      rw [Nat.mul_succ, Nat.add_succ]
      exact Nat.succ_le_succ (Nat.zero_le _)

theorem le_of_sq_le_sq {a b : Nat} (h : a * a ≤ b * b) : a ≤ b := by
  cases Nat.le_total a b with
  | inl hab => exact hab
  | inr hba =>
      cases Nat.eq_or_lt_of_le hba with
      | inl heq => rw [heq]; exact Nat.le_refl a
      | inr hlt =>
          have h1 : b + 1 ≤ a := hlt
          have hsq : (b + 1) * (b + 1) ≤ a * a := Nat.mul_le_mul h1 h1
          have htrans : (b + 1) * (b + 1) ≤ b * b := Nat.le_trans hsq h
          have hexp : (b + 1) * (b + 1) = b * b + (2 * b + 1) := by
            rw [Nat.mul_succ, add_mul_own, Nat.one_mul, Nat.two_mul, Nat.add_assoc, Nat.add_assoc]
          rw [hexp] at htrans
          have hstep : b * b + 1 ≤ b * b :=
            Nat.le_trans (Nat.add_le_add (Nat.le_refl (b * b)) (Nat.succ_le_succ (Nat.zero_le (2 * b)))) htrans
          exact False.elim (not_succ_le_self_own (b * b) hstep)

theorem add5_reorder (P Q R : Nat) : R + ((P + P) + (Q + Q)) = P + ((P + Q) + (Q + R)) := by
  rw [Nat.add_left_comm, Nat.add_comm R (Q + Q), Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]

theorem sub_sq_add_twice {x y : Nat} (h : x ≤ y) : (y - x) * (y - x) + 2 * (x * y) = x * x + y * y := by
  let k := y - x
  have hy : y = x + k := by
    change y = x + (y - x)
    rw [Nat.add_comm]
    exact Eq.symm (sub_add_cancel_own h)
  change k * k + 2 * (x * y) = x * x + y * y
  rw [hy, Nat.mul_add x x k, Nat.mul_add 2 (x * x) (x * k), Nat.mul_add (x + k) x k,
      add_mul_own x k x, add_mul_own x k k, Nat.two_mul (x * x), Nat.two_mul (x * k),
      Nat.mul_comm k x]
  exact add5_reorder (x * x) (x * k) (k * k)

theorem sq_diff_sq_sum (x y : Nat) :
    (x - y) * (x - y) + (y - x) * (y - x) + 2 * (x * y) = x * x + y * y := by
  cases Nat.le_total x y with
  | inl hxy =>
      rw [sub_eq_zero_of_le_own hxy, Nat.zero_mul, Nat.zero_add]
      exact sub_sq_add_twice hxy
  | inr hyx =>
      rw [sub_eq_zero_of_le_own hyx, Nat.zero_mul, Nat.add_zero,
          Nat.mul_comm x y, Nat.add_comm (x * x) (y * y)]
      exact sub_sq_add_twice hyx

theorem pow_nat_mul_sq (a b : Nat) : (a * b) * (a * b) = (a * a) * (b * b) := by
  rw [mul_assoc_own a b (a * b), mul_left_comm_own b a b, ← mul_assoc_own a a (b * b)]

end NatAlg

-- ============================================================================
-- Section 2: Signed Integers ZInt (Sign-Magnitude Pairs over Nat)
-- ============================================================================

structure ZInt where
  pos : Nat
  neg : Nat

def zZero : ZInt := ⟨0, 0⟩
def zOne : ZInt := ⟨1, 0⟩
def zOfNat (n : Nat) : ZInt := ⟨n, 0⟩
def zOfNeg (n : Nat) : ZInt := ⟨0, n⟩
def zNeg (a : ZInt) : ZInt := ⟨a.neg, a.pos⟩
def zAdd (a b : ZInt) : ZInt := ⟨a.pos + b.pos, a.neg + b.neg⟩
def zSub (a b : ZInt) : ZInt := ⟨a.pos + b.neg, a.neg + b.pos⟩
def zMul (a b : ZInt) : ZInt :=
  ⟨a.pos * b.pos + a.neg * b.neg, a.pos * b.neg + a.neg * b.pos⟩
def zScale (k : Nat) (a : ZInt) : ZInt := ⟨k * a.pos, k * a.neg⟩
def zSq (a : ZInt) : Nat :=
  (a.pos - a.neg) * (a.pos - a.neg) + (a.neg - a.pos) * (a.neg - a.pos)
def zEqv (a b : ZInt) : Prop := a.pos + b.neg = b.pos + a.neg

theorem zEqv_refl (a : ZInt) : zEqv a a := rfl

theorem zEqv_symm {a b : ZInt} (h : zEqv a b) : zEqv b a := Eq.symm h

theorem zEqv_trans {a b c : ZInt} (hab : zEqv a b) (hbc : zEqv b c) : zEqv a c := by
  have h1 : (a.pos + b.neg) + (b.pos + c.neg) = (b.pos + a.neg) + (c.pos + b.neg) := by
    rw [hab, hbc]
  have hL : (a.pos + b.neg) + (b.pos + c.neg) = (a.pos + c.neg) + (b.pos + b.neg) := by
    rw [Nat.add_assoc a.pos b.neg (b.pos + c.neg),
        Nat.add_comm b.neg (b.pos + c.neg),
        Nat.add_assoc b.pos c.neg b.neg,
        Nat.add_left_comm b.pos c.neg b.neg,
        ← Nat.add_assoc a.pos c.neg (b.pos + b.neg)]
  have hR : (b.pos + a.neg) + (c.pos + b.neg) = (c.pos + a.neg) + (b.pos + b.neg) := by
    rw [Nat.add_assoc b.pos a.neg (c.pos + b.neg),
        Nat.add_left_comm a.neg c.pos b.neg,
        ← Nat.add_assoc b.pos c.pos (a.neg + b.neg),
        Nat.add_comm b.pos c.pos,
        Nat.add_assoc c.pos b.pos (a.neg + b.neg),
        Nat.add_left_comm b.pos a.neg b.neg,
        ← Nat.add_assoc c.pos a.neg (b.pos + b.neg)]
  rw [hL, hR] at h1
  exact NatAlg.add_right_cancel_own h1

theorem zEqv_zAdd {a a' b b' : ZInt} (ha : zEqv a a') (hb : zEqv b b') :
    zEqv (zAdd a b) (zAdd a' b') := by
  show (a.pos + b.pos) + (a'.neg + b'.neg) = (a'.pos + b'.pos) + (a.neg + b.neg)
  have hL : (a.pos + b.pos) + (a'.neg + b'.neg) = (a.pos + a'.neg) + (b.pos + b'.neg) := by
    rw [Nat.add_assoc, Nat.add_left_comm b.pos a'.neg b'.neg, ← Nat.add_assoc]
  have hR : (a'.pos + b'.pos) + (a.neg + b.neg) = (a'.pos + a.neg) + (b'.pos + b.neg) := by
    rw [Nat.add_assoc, Nat.add_left_comm b'.pos a.neg b.neg, ← Nat.add_assoc]
  rw [hL, hR, ha, hb]

theorem zEqv_zNeg {a b : ZInt} (h : zEqv a b) : zEqv (zNeg a) (zNeg b) := by
  show a.neg + b.pos = b.neg + a.pos
  rw [Nat.add_comm a.neg b.pos, Nat.add_comm b.neg a.pos]
  exact Eq.symm h

theorem zEqv_zSub {a a' b b' : ZInt} (ha : zEqv a a') (hb : zEqv b b') :
    zEqv (zSub a b) (zSub a' b') :=
  zEqv_zAdd ha (zEqv_zNeg hb)

theorem zEqv_zScale {a b : ZInt} (k : Nat) (h : zEqv a b) :
    zEqv (zScale k a) (zScale k b) := by
  show k * a.pos + k * b.neg = k * b.pos + k * a.neg
  rw [← Nat.mul_add, ← Nat.mul_add, h]

theorem zEqv_zMul_left {a a' : ZInt} (b : ZInt) (ha : zEqv a a') :
    zEqv (zMul a b) (zMul a' b) := by
  show (a.pos * b.pos + a.neg * b.neg) + (a'.pos * b.neg + a'.neg * b.pos) =
       (a'.pos * b.pos + a'.neg * b.neg) + (a.pos * b.neg + a.neg * b.pos)
  have hL : (a.pos * b.pos + a.neg * b.neg) + (a'.pos * b.neg + a'.neg * b.pos) =
      (a.pos + a'.neg) * b.pos + (a'.pos + a.neg) * b.neg := by
    rw [NatAlg.add_mul_own, NatAlg.add_mul_own,
        Nat.add_assoc, Nat.add_left_comm (a.neg * b.neg) (a'.pos * b.neg) (a'.neg * b.pos),
        Nat.add_comm (a.neg * b.neg) (a'.neg * b.pos),
        Nat.add_left_comm (a'.pos * b.neg) (a'.neg * b.pos) (a.neg * b.neg),
        ← Nat.add_assoc]
  have hR : (a'.pos * b.pos + a'.neg * b.neg) + (a.pos * b.neg + a.neg * b.pos) =
      (a'.pos + a.neg) * b.pos + (a.pos + a'.neg) * b.neg := by
    rw [NatAlg.add_mul_own, NatAlg.add_mul_own,
        Nat.add_assoc, Nat.add_left_comm (a'.neg * b.neg) (a.pos * b.neg) (a.neg * b.pos),
        Nat.add_comm (a'.neg * b.neg) (a.neg * b.pos),
        Nat.add_left_comm (a.pos * b.neg) (a.neg * b.pos) (a'.neg * b.neg),
        ← Nat.add_assoc]
  rw [hL, hR, ha]

theorem zMul_comm (a b : ZInt) : zEqv (zMul a b) (zMul b a) := by
  show (a.pos * b.pos + a.neg * b.neg) + (b.pos * a.neg + b.neg * a.pos) =
       (b.pos * a.pos + b.neg * a.neg) + (a.pos * b.neg + a.neg * b.pos)
  rw [Nat.mul_comm a.pos b.pos, Nat.mul_comm a.neg b.neg,
      Nat.mul_comm b.pos a.neg, Nat.mul_comm b.neg a.pos,
      Nat.add_comm (a.neg * b.pos) (a.pos * b.neg)]

theorem zEqv_zMul {a a' b b' : ZInt} (ha : zEqv a a') (hb : zEqv b b') :
    zEqv (zMul a b) (zMul a' b') :=
  zEqv_trans (zEqv_zMul_left b ha)
    (zEqv_trans (zMul_comm a' b)
      (zEqv_trans (zEqv_zMul_left a' hb) (zMul_comm b' a')))

theorem zAdd_comm (a b : ZInt) : zEqv (zAdd a b) (zAdd b a) := by
  show (a.pos + b.pos) + (b.neg + a.neg) = (b.pos + a.pos) + (a.neg + b.neg)
  rw [Nat.add_comm a.pos b.pos, Nat.add_comm b.neg a.neg]

theorem zAdd_assoc (a b c : ZInt) : zEqv (zAdd (zAdd a b) c) (zAdd a (zAdd b c)) := by
  show ((a.pos + b.pos) + c.pos) + (a.neg + (b.neg + c.neg)) =
       (a.pos + (b.pos + c.pos)) + ((a.neg + b.neg) + c.neg)
  rw [Nat.add_assoc a.pos b.pos c.pos, Nat.add_assoc a.neg b.neg c.neg]

theorem zAdd_zero (a : ZInt) : zEqv (zAdd a zZero) a := by
  show (a.pos + 0) + a.neg = a.pos + (a.neg + 0)
  rw [Nat.add_zero, Nat.add_zero]

theorem zZero_add (a : ZInt) : zEqv (zAdd zZero a) a :=
  zEqv_trans (zAdd_comm zZero a) (zAdd_zero a)

theorem zAdd_neg_cancel (a : ZInt) : zEqv (zAdd a (zNeg a)) zZero := by
  show (a.pos + a.neg) + 0 = 0 + (a.neg + a.pos)
  rw [Nat.add_zero, Nat.zero_add, Nat.add_comm]

theorem zNeg_zNeg (a : ZInt) : zEqv (zNeg (zNeg a)) a := rfl

theorem zSub_self (a : ZInt) : zEqv (zSub a a) zZero := by
  show (a.pos + a.neg) + 0 = 0 + (a.neg + a.pos)
  rw [Nat.add_zero, Nat.zero_add, Nat.add_comm]

theorem zMul_one (a : ZInt) : zEqv (zMul a zOne) a := by
  show (a.pos * 1 + a.neg * 0) + a.neg = a.pos + (a.pos * 0 + a.neg * 1)
  rw [Nat.mul_one, Nat.mul_zero, Nat.add_zero, Nat.mul_zero, Nat.zero_add, Nat.mul_one]

theorem zOne_mul (a : ZInt) : zEqv (zMul zOne a) a :=
  zEqv_trans (zMul_comm zOne a) (zMul_one a)

theorem zMul_zero (a : ZInt) : zEqv (zMul a zZero) zZero := by
  show (a.pos * 0 + a.neg * 0) + 0 = 0 + (a.pos * 0 + a.neg * 0)
  rw [Nat.mul_zero, Nat.mul_zero]

theorem zZero_mul (a : ZInt) : zEqv (zMul zZero a) zZero :=
  zEqv_trans (zMul_comm zZero a) (zMul_zero a)

theorem zMul_add (a b c : ZInt) : zEqv (zMul a (zAdd b c)) (zAdd (zMul a b) (zMul a c)) := by
  show (a.pos * (b.pos + c.pos) + a.neg * (b.neg + c.neg)) +
         ((a.pos * b.neg + a.neg * b.pos) + (a.pos * c.neg + a.neg * c.pos)) =
       ((a.pos * b.pos + a.neg * b.neg) + (a.pos * c.pos + a.neg * c.neg)) +
         (a.pos * (b.neg + c.neg) + a.neg * (b.pos + c.pos))
  have h1 : a.pos * (b.pos + c.pos) + a.neg * (b.neg + c.neg) =
      (a.pos * b.pos + a.neg * b.neg) + (a.pos * c.pos + a.neg * c.neg) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.add_assoc,
        Nat.add_left_comm (a.pos * c.pos) (a.neg * b.neg) (a.neg * c.neg),
        ← Nat.add_assoc]
  have h2 : a.pos * (b.neg + c.neg) + a.neg * (b.pos + c.pos) =
      (a.pos * b.neg + a.neg * b.pos) + (a.pos * c.neg + a.neg * c.pos) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.add_assoc,
        Nat.add_left_comm (a.pos * c.neg) (a.neg * b.pos) (a.neg * c.pos),
        ← Nat.add_assoc]
  rw [h1, h2]

theorem zAdd_mul (a b c : ZInt) : zEqv (zMul (zAdd a b) c) (zAdd (zMul a c) (zMul b c)) :=
  zEqv_trans (zMul_comm (zAdd a b) c)
    (zEqv_trans (zMul_add c a b) (zEqv_zAdd (zMul_comm c a) (zMul_comm c b)))

theorem zMul_neg_right (a b : ZInt) : zEqv (zMul a (zNeg b)) (zNeg (zMul a b)) := rfl

theorem zMul_neg_left (a b : ZInt) : zEqv (zMul (zNeg a) b) (zNeg (zMul a b)) :=
  zEqv_trans (zMul_comm (zNeg a) b)
    (zEqv_trans (zMul_neg_right b a) (zEqv_zNeg (zMul_comm b a)))

theorem zMul_assoc (a b c : ZInt) : zEqv (zMul (zMul a b) c) (zMul a (zMul b c)) := by
  have hp : (zMul (zMul a b) c).pos = (zMul a (zMul b c)).pos := by
    show (a.pos * b.pos + a.neg * b.neg) * c.pos + (a.pos * b.neg + a.neg * b.pos) * c.neg =
         a.pos * (b.pos * c.pos + b.neg * c.neg) + a.neg * (b.pos * c.neg + b.neg * c.pos)
    rw [NatAlg.add_mul_own, NatAlg.add_mul_own, Nat.mul_add, Nat.mul_add,
        NatAlg.mul_assoc_own, NatAlg.mul_assoc_own, NatAlg.mul_assoc_own, NatAlg.mul_assoc_own,
        Nat.add_assoc,
        Nat.add_left_comm (a.neg * (b.neg * c.pos)) (a.pos * (b.neg * c.neg)) (a.neg * (b.pos * c.neg)),
        Nat.add_comm (a.neg * (b.neg * c.pos)) (a.neg * (b.pos * c.neg)),
        ← Nat.add_assoc]
  have hn : (zMul (zMul a b) c).neg = (zMul a (zMul b c)).neg := by
    show (a.pos * b.pos + a.neg * b.neg) * c.neg + (a.pos * b.neg + a.neg * b.pos) * c.pos =
         a.pos * (b.pos * c.neg + b.neg * c.pos) + a.neg * (b.pos * c.pos + b.neg * c.neg)
    rw [NatAlg.add_mul_own, NatAlg.add_mul_own, Nat.mul_add, Nat.mul_add,
        NatAlg.mul_assoc_own, NatAlg.mul_assoc_own, NatAlg.mul_assoc_own, NatAlg.mul_assoc_own,
        Nat.add_assoc,
        Nat.add_left_comm (a.neg * (b.neg * c.neg)) (a.pos * (b.neg * c.pos)) (a.neg * (b.pos * c.pos)),
        Nat.add_comm (a.neg * (b.neg * c.neg)) (a.neg * (b.pos * c.pos)),
        ← Nat.add_assoc]
  show (zMul (zMul a b) c).pos + (zMul a (zMul b c)).neg =
       (zMul a (zMul b c)).pos + (zMul (zMul a b) c).neg
  rw [hp, hn]

theorem zScale_eq_zMul (k : Nat) (a : ZInt) : zEqv (zScale k a) (zMul (zOfNat k) a) := by
  show k * a.pos + (k * a.neg + 0 * a.pos) = (k * a.pos + 0 * a.neg) + k * a.neg
  rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero]

theorem zOfNat_add (m n : Nat) : zEqv (zOfNat (m + n)) (zAdd (zOfNat m) (zOfNat n)) := rfl

theorem zOfNat_mul (m n : Nat) : zEqv (zOfNat (m * n)) (zMul (zOfNat m) (zOfNat n)) := by
  show m * n + (m * 0 + 0 * n) = (m * n + 0 * 0) + 0
  rw [Nat.mul_zero, Nat.zero_mul, Nat.add_zero]

theorem zOfNat_inj {m n : Nat} (h : zEqv (zOfNat m) (zOfNat n)) : m = n := by
  have h' : m + 0 = n + 0 := h
  rw [Nat.add_zero, Nat.add_zero] at h'
  exact h'

theorem zEqv_ofNat_zSq (a : ZInt) : zEqv (zOfNat (zSq a)) (zMul a a) := by
  show zSq a + (a.pos * a.neg + a.neg * a.pos) = (a.pos * a.pos + a.neg * a.neg) + 0
  rw [Nat.add_zero, Nat.mul_comm a.neg a.pos, ← Nat.two_mul]
  exact NatAlg.sq_diff_sq_sum a.pos a.neg

theorem zEqv_zSq {a b : ZInt} (h : zEqv a b) : zSq a = zSq b :=
  zOfNat_inj (zEqv_trans (zEqv_ofNat_zSq a) (zEqv_trans (zEqv_zMul h h) (zEqv_symm (zEqv_ofNat_zSq b))))

theorem zSq_zero : zSq zZero = 0 := rfl

theorem zSq_one : zSq zOne = 1 := rfl

theorem zSq_ofNat (n : Nat) : zSq (zOfNat n) = n * n :=
  zOfNat_inj (zEqv_trans (zEqv_ofNat_zSq (zOfNat n)) (zEqv_symm (zOfNat_mul n n)))

theorem zSq_neg (a : ZInt) : zSq (zNeg a) = zSq a := by
  show (a.neg - a.pos) * (a.neg - a.pos) + (a.pos - a.neg) * (a.pos - a.neg) =
       (a.pos - a.neg) * (a.pos - a.neg) + (a.neg - a.pos) * (a.neg - a.pos)
  exact Nat.add_comm _ _

theorem zSq_mul (a b : ZInt) : zSq (zMul a b) = zSq a * zSq b := by
  apply zOfNat_inj
  have h1 : zEqv (zOfNat (zSq (zMul a b))) (zMul (zMul a b) (zMul a b)) := zEqv_ofNat_zSq (zMul a b)
  have h2 : zEqv (zMul (zMul a b) (zMul a b)) (zMul (zMul a a) (zMul b b)) :=
    zEqv_trans (zMul_assoc a b (zMul a b))
      (zEqv_trans (zEqv_zMul (zEqv_refl a) (zEqv_trans (zEqv_symm (zMul_assoc b a b))
          (zEqv_trans (zEqv_zMul_left b (zMul_comm b a)) (zMul_assoc a b b))))
        (zEqv_symm (zMul_assoc a a (zMul b b))))
  have h3 : zEqv (zMul (zMul a a) (zMul b b)) (zMul (zOfNat (zSq a)) (zOfNat (zSq b))) :=
    zEqv_zMul (zEqv_symm (zEqv_ofNat_zSq a)) (zEqv_symm (zEqv_ofNat_zSq b))
  have h4 : zEqv (zMul (zOfNat (zSq a)) (zOfNat (zSq b))) (zOfNat (zSq a * zSq b)) :=
    zEqv_symm (zOfNat_mul (zSq a) (zSq b))
  exact zEqv_trans h1 (zEqv_trans h2 (zEqv_trans h3 h4))

theorem zSq_scale (k : Nat) (a : ZInt) : zSq (zScale k a) = k * k * zSq a := by
  rw [zEqv_zSq (zScale_eq_zMul k a), zSq_mul, zSq_ofNat]

theorem zSq_zero_of_eqv {a : ZInt} (h : zEqv a zZero) : zSq a = 0 :=
  zEqv_zSq h

theorem zSq_eq_zero_imp_eqv {a : ZInt} (h : zSq a = 0) : zEqv a zZero := by
  have hpair := NatAlg.add_eq_zero_own h
  have h1 : a.pos ≤ a.neg := NatAlg.le_of_sub_eq_zero_own (NatAlg.mul_self_eq_zero_own hpair.1)
  have h2 : a.neg ≤ a.pos := NatAlg.le_of_sub_eq_zero_own (NatAlg.mul_self_eq_zero_own hpair.2)
  show a.pos + 0 = 0 + a.neg
  rw [Nat.add_zero, Nat.zero_add]
  exact Nat.le_antisymm h1 h2

theorem zSq_pos_of_not_eqv_zero {a : ZInt} (h : ¬ zEqv a zZero) : 0 < zSq a := by
  cases Nat.eq_or_lt_of_le (Nat.zero_le (zSq a)) with
  | inl hz => exact False.elim (h (zSq_eq_zero_imp_eqv (Eq.symm hz)))
  | inr hp => exact hp

theorem zCanon_split (a : ZInt) :
    (∃ k : Nat, zEqv a (zOfNat k)) ∨ (∃ k : Nat, zEqv a (zOfNeg k)) := by
  cases Nat.le_total a.neg a.pos with
  | inl hle =>
      refine Or.inl ⟨a.pos - a.neg, ?_⟩
      show a.pos + 0 = (a.pos - a.neg) + a.neg
      rw [Nat.add_zero]
      exact Eq.symm (NatAlg.sub_add_cancel_own hle)
  | inr hle =>
      refine Or.inr ⟨a.neg - a.pos, ?_⟩
      show a.pos + (a.neg - a.pos) = 0 + a.neg
      rw [Nat.zero_add, Nat.add_comm]
      exact NatAlg.sub_add_cancel_own hle

-- ============================================================================
-- Section 3: Zero-Axiom Commutative Ring Reflection Engine (ZPoly)
-- ============================================================================

namespace ZPoly

def natLeBool : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | m + 1, n + 1 => natLeBool m n

def natEqBool : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | m + 1, n + 1 => natEqBool m n

theorem false_ne_true_prop {P : Prop} (h : false = true) : P :=
  @Eq.rec Bool false (fun b _ => match b with | false => True | true => P) True.intro true h

theorem true_ne_false_prop {P : Prop} (h : true = false) : P :=
  @Eq.rec Bool true (fun b _ => match b with | true => True | false => P) True.intro false h

def zCanon (a : ZInt) : ZInt :=
  match natLeBool a.neg a.pos with
  | true => ⟨a.pos - a.neg, 0⟩
  | false => ⟨0, a.neg - a.pos⟩

theorem natLeBool_true : ∀ {m n : Nat}, natLeBool m n = true → m ≤ n
  | 0, n, _ => Nat.zero_le n
  | _ + 1, 0, h => false_ne_true_prop h
  | _ + 1, _ + 1, h => Nat.succ_le_succ (natLeBool_true h)

theorem natLeBool_false : ∀ {m n : Nat}, natLeBool m n = false → n ≤ m
  | 0, _, h => true_ne_false_prop h
  | _ + 1, 0, _ => Nat.zero_le _
  | _ + 1, _ + 1, h => Nat.succ_le_succ (natLeBool_false h)

theorem zEqv_zCanon (a : ZInt) : zEqv (zCanon a) a := by
  unfold zCanon
  cases h : natLeBool a.neg a.pos with
  | true =>
      show (a.pos - a.neg) + a.neg = a.pos + 0
      rw [Nat.add_zero]
      exact NatAlg.sub_add_cancel_own (natLeBool_true h)
  | false =>
      show 0 + a.neg = a.pos + (a.neg - a.pos)
      rw [Nat.zero_add, Nat.add_comm]
      exact Eq.symm (NatAlg.sub_add_cancel_own (natLeBool_false h))

def zIsZeroCanon (a : ZInt) : Bool :=
  match natEqBool a.pos 0 with
  | true => natEqBool a.neg 0
  | false => false

theorem natEqBool_zero_imp : ∀ {n : Nat}, natEqBool n 0 = true → n = 0
  | 0, _ => rfl
  | _ + 1, h => false_ne_true_prop h

theorem zEqv_zero_of_isZeroCanon {a : ZInt} (h : zIsZeroCanon a = true) : zEqv a zZero := by
  unfold zIsZeroCanon at h
  cases hp : natEqBool a.pos 0 with
  | false => rw [hp] at h; exact false_ne_true_prop h
  | true =>
      rw [hp] at h
      have h1 : a.pos = 0 := natEqBool_zero_imp hp
      have h2 : a.neg = 0 := natEqBool_zero_imp h
      show a.pos + 0 = 0 + a.neg
      rw [h1, h2]

abbrev Monom := List Nat

def monomEqBool : Monom → Monom → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
      match natEqBool x y with
      | true => monomEqBool xs ys
      | false => false

def monomLtBool : Monom → Monom → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
      match natEqBool x y with
      | true => monomLtBool xs ys
      | false => natLeBool x y

def insertMonom (x : Nat) : Monom → Monom
  | [] => [x]
  | y :: ys =>
      match natLeBool x y with
      | true => x :: y :: ys
      | false => y :: insertMonom x ys

def mergeMonom : Monom → Monom → Monom
  | [], ys => ys
  | x :: xs, ys => insertMonom x (mergeMonom xs ys)

def evalMonom (env : Nat → ZInt) : Monom → ZInt
  | [] => zOne
  | x :: xs => zMul (env x) (evalMonom env xs)

theorem natEqBool_true : ∀ {m n : Nat}, natEqBool m n = true → m = n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => false_ne_true_prop h
  | _ + 1, 0, h => false_ne_true_prop h
  | _ + 1, _ + 1, h => congrArg Nat.succ (natEqBool_true h)

theorem monomEqBool_true : ∀ {m1 m2 : Monom}, monomEqBool m1 m2 = true → m1 = m2
  | [], [], _ => rfl
  | [], _ :: _, h => false_ne_true_prop h
  | _ :: _, [], h => false_ne_true_prop h
  | x :: xs, y :: ys, h => by
      unfold monomEqBool at h
      cases hx : natEqBool x y with
      | false => rw [hx] at h; exact false_ne_true_prop h
      | true =>
          rw [hx] at h
          have heqx : x = y := natEqBool_true hx
          have heqxs : xs = ys := monomEqBool_true h
          rw [heqx, heqxs]

theorem evalMonom_insertMonom (env : Nat → ZInt) (x : Nat) :
    ∀ m : Monom, zEqv (evalMonom env (insertMonom x m)) (zMul (env x) (evalMonom env m))
  | [] => zEqv_refl _
  | y :: ys => by
      unfold insertMonom
      cases natLeBool x y with
      | true => exact zEqv_refl _
      | false =>
          show zEqv (zMul (env y) (evalMonom env (insertMonom x ys)))
                    (zMul (env x) (zMul (env y) (evalMonom env ys)))
          have h1 := zEqv_zMul (zEqv_refl (env y)) (evalMonom_insertMonom env x ys)
          have h2 : zEqv (zMul (env y) (zMul (env x) (evalMonom env ys)))
                         (zMul (env x) (zMul (env y) (evalMonom env ys))) :=
            zEqv_trans (zEqv_symm (zMul_assoc (env y) (env x) (evalMonom env ys)))
              (zEqv_trans (zEqv_zMul_left (evalMonom env ys) (zMul_comm (env y) (env x)))
                (zMul_assoc (env x) (env y) (evalMonom env ys)))
          exact zEqv_trans h1 h2

theorem evalMonom_merge (env : Nat → ZInt) :
    ∀ m1 m2 : Monom, zEqv (evalMonom env (mergeMonom m1 m2)) (zMul (evalMonom env m1) (evalMonom env m2))
  | [], ys => zEqv_symm (zOne_mul (evalMonom env ys))
  | x :: xs, ys =>
      zEqv_trans (evalMonom_insertMonom env x (mergeMonom xs ys))
        (zEqv_trans (zEqv_zMul (zEqv_refl (env x)) (evalMonom_merge env xs ys))
          (zEqv_symm (zMul_assoc (env x) (evalMonom env xs) (evalMonom env ys))))

abbrev NormPoly := List (ZInt × Monom)

def evalNorm (env : Nat → ZInt) : NormPoly → ZInt
  | [] => zZero
  | (c, m) :: rest => zAdd (zMul c (evalMonom env m)) (evalNorm env rest)

def insertTerm (c : ZInt) (m : Monom) : NormPoly → NormPoly
  | [] =>
      match zIsZeroCanon (zCanon c) with
      | true => []
      | false => [(zCanon c, m)]
  | (c', m') :: rest =>
      match monomEqBool m m' with
      | true =>
          match zIsZeroCanon (zCanon (zAdd c c')) with
          | true => rest
          | false => (zCanon (zAdd c c'), m') :: rest
      | false =>
          match monomLtBool m m' with
          | true =>
              match zIsZeroCanon (zCanon c) with
              | true => (c', m') :: rest
              | false => (zCanon c, m) :: (c', m') :: rest
          | false => (c', m') :: insertTerm c m rest

theorem evalNorm_insertTerm (env : Nat → ZInt) (c : ZInt) (m : Monom) :
    ∀ p : NormPoly, zEqv (evalNorm env (insertTerm c m p)) (zAdd (zMul c (evalMonom env m)) (evalNorm env p))
  | [] => by
      unfold insertTerm
      cases hz : zIsZeroCanon (zCanon c) with
      | true =>
          have hc0 : zEqv c zZero := zEqv_trans (zEqv_symm (zEqv_zCanon c)) (zEqv_zero_of_isZeroCanon hz)
          have hm0 : zEqv (zMul c (evalMonom env m)) zZero :=
            zEqv_trans (zEqv_zMul_left (evalMonom env m) hc0) (zZero_mul (evalMonom env m))
          exact zEqv_symm (zEqv_trans (zAdd_zero _) hm0)
      | false =>
          show zEqv (zAdd (zMul (zCanon c) (evalMonom env m)) zZero) (zAdd (zMul c (evalMonom env m)) zZero)
          exact zEqv_zAdd (zEqv_zMul_left (evalMonom env m) (zEqv_zCanon c)) (zEqv_refl zZero)
  | (c', m') :: rest => by
      unfold insertTerm
      cases heq : monomEqBool m m' with
      | true =>
          have hm : m = m' := monomEqBool_true heq
          cases hz : zIsZeroCanon (zCanon (zAdd c c')) with
          | true =>
              have hsum0 : zEqv (zAdd c c') zZero :=
                zEqv_trans (zEqv_symm (zEqv_zCanon (zAdd c c'))) (zEqv_zero_of_isZeroCanon hz)
              have hcomb : zEqv (zAdd (zMul c (evalMonom env m)) (zMul c' (evalMonom env m'))) zZero := by
                rw [hm]
                exact zEqv_trans (zEqv_symm (zAdd_mul c c' (evalMonom env m')))
                  (zEqv_trans (zEqv_zMul_left (evalMonom env m') hsum0) (zZero_mul _))
              exact zEqv_symm
                (zEqv_trans (zEqv_symm (zAdd_assoc _ _ _))
                  (zEqv_trans (zEqv_zAdd hcomb (zEqv_refl _)) (zZero_add _)))
          | false =>
              show zEqv (zAdd (zMul (zCanon (zAdd c c')) (evalMonom env m')) (evalNorm env rest))
                        (zAdd (zMul c (evalMonom env m)) (zAdd (zMul c' (evalMonom env m')) (evalNorm env rest)))
              rw [hm]
              exact zEqv_trans
                (zEqv_zAdd (zEqv_trans (zEqv_zMul_left _ (zEqv_zCanon _)) (zAdd_mul c c' _)) (zEqv_refl _))
                (zAdd_assoc _ _ _)
      | false =>
          cases hlt : monomLtBool m m' with
          | true =>
              cases hz : zIsZeroCanon (zCanon c) with
              | true =>
                  have hc0 : zEqv c zZero := zEqv_trans (zEqv_symm (zEqv_zCanon c)) (zEqv_zero_of_isZeroCanon hz)
                  have hm0 : zEqv (zMul c (evalMonom env m)) zZero :=
                    zEqv_trans (zEqv_zMul_left _ hc0) (zZero_mul _)
                  exact zEqv_symm (zEqv_trans (zEqv_zAdd hm0 (zEqv_refl _)) (zZero_add _))
              | false =>
                  exact zEqv_zAdd (zEqv_zMul_left _ (zEqv_zCanon c)) (zEqv_refl _)
          | false =>
              have ih := evalNorm_insertTerm env c m rest
              show zEqv (zAdd (zMul c' (evalMonom env m')) (evalNorm env (insertTerm c m rest)))
                        (zAdd (zMul c (evalMonom env m)) (zAdd (zMul c' (evalMonom env m')) (evalNorm env rest)))
              have hstep1 := zEqv_zAdd (zEqv_refl (zMul c' (evalMonom env m'))) ih
              have hswap : ∀ x y z : ZInt, zEqv (zAdd x (zAdd y z)) (zAdd y (zAdd x z)) := fun x y z =>
                zEqv_trans (zEqv_symm (zAdd_assoc x y z))
                  (zEqv_trans (zEqv_zAdd (zAdd_comm x y) (zEqv_refl z)) (zAdd_assoc y x z))
              exact zEqv_trans hstep1 (hswap _ _ _)

def addNorm : NormPoly → NormPoly → NormPoly
  | [], q => q
  | (c, m) :: rest, q => insertTerm c m (addNorm rest q)

theorem evalNorm_add (env : Nat → ZInt) :
    ∀ p q : NormPoly, zEqv (evalNorm env (addNorm p q)) (zAdd (evalNorm env p) (evalNorm env q))
  | [], q => zEqv_symm (zZero_add (evalNorm env q))
  | (c, m) :: rest, q => by
      unfold addNorm
      exact zEqv_trans (evalNorm_insertTerm env c m (addNorm rest q))
        (zEqv_trans (zEqv_zAdd (zEqv_refl _) (evalNorm_add env rest q))
          (zEqv_symm (zAdd_assoc _ _ _)))

def negNorm : NormPoly → NormPoly
  | [] => []
  | (c, m) :: rest => insertTerm (zNeg c) m (negNorm rest)

theorem evalNorm_neg (env : Nat → ZInt) :
    ∀ p : NormPoly, zEqv (evalNorm env (negNorm p)) (zNeg (evalNorm env p))
  | [] => rfl
  | (c, m) :: rest => by
      unfold negNorm
      exact zEqv_trans (evalNorm_insertTerm env (zNeg c) m (negNorm rest))
        (zEqv_zAdd (zMul_neg_left c (evalMonom env m)) (evalNorm_neg env rest))

def mulTermNorm (c : ZInt) (m : Monom) : NormPoly → NormPoly
  | [] => []
  | (c', m') :: rest => insertTerm (zMul c c') (mergeMonom m m') (mulTermNorm c m rest)

theorem evalNorm_mulTerm (env : Nat → ZInt) (c : ZInt) (m : Monom) :
    ∀ q : NormPoly, zEqv (evalNorm env (mulTermNorm c m q)) (zMul (zMul c (evalMonom env m)) (evalNorm env q))
  | [] => zEqv_symm (zMul_zero _)
  | (c', m') :: rest => by
      unfold mulTermNorm
      have hterm : zEqv (zMul (zMul c c') (evalMonom env (mergeMonom m m')))
                        (zMul (zMul c (evalMonom env m)) (zMul c' (evalMonom env m'))) := by
        have h1 := zEqv_zMul (zEqv_refl (zMul c c')) (evalMonom_merge env m m')
        have h2 : zEqv (zMul (zMul c c') (zMul (evalMonom env m) (evalMonom env m')))
                       (zMul (zMul c (evalMonom env m)) (zMul c' (evalMonom env m'))) :=
          zEqv_trans (zMul_assoc c c' (zMul (evalMonom env m) (evalMonom env m')))
            (zEqv_trans (zEqv_zMul (zEqv_refl c)
                (zEqv_trans (zEqv_symm (zMul_assoc c' (evalMonom env m) (evalMonom env m')))
                  (zEqv_trans (zEqv_zMul_left (evalMonom env m') (zMul_comm c' (evalMonom env m)))
                    (zMul_assoc (evalMonom env m) c' (evalMonom env m')))))
              (zEqv_symm (zMul_assoc c (evalMonom env m) (zMul c' (evalMonom env m')))))
        exact zEqv_trans h1 h2
      exact zEqv_trans (evalNorm_insertTerm env _ _ _)
        (zEqv_trans (zEqv_zAdd hterm (evalNorm_mulTerm env c m rest))
          (zEqv_symm (zMul_add _ _ _)))

def mulNorm : NormPoly → NormPoly → NormPoly
  | [], _ => []
  | (c, m) :: rest, q => addNorm (mulTermNorm c m q) (mulNorm rest q)

theorem evalNorm_mul (env : Nat → ZInt) :
    ∀ p q : NormPoly, zEqv (evalNorm env (mulNorm p q)) (zMul (evalNorm env p) (evalNorm env q))
  | [], q => zEqv_symm (zZero_mul (evalNorm env q))
  | (c, m) :: rest, q => by
      unfold mulNorm
      exact zEqv_trans (evalNorm_add env (mulTermNorm c m q) (mulNorm rest q))
        (zEqv_trans (zEqv_zAdd (evalNorm_mulTerm env c m q) (evalNorm_mul env rest q))
          (zEqv_symm (zAdd_mul _ _ _)))

inductive ZExpr where
  | const : ZInt → ZExpr
  | var : Nat → ZExpr
  | neg : ZExpr → ZExpr
  | add : ZExpr → ZExpr → ZExpr
  | sub : ZExpr → ZExpr → ZExpr
  | mul : ZExpr → ZExpr → ZExpr

def evalExpr (env : Nat → ZInt) : ZExpr → ZInt
  | ZExpr.const c => c
  | ZExpr.var i => env i
  | ZExpr.neg e => zNeg (evalExpr env e)
  | ZExpr.add e1 e2 => zAdd (evalExpr env e1) (evalExpr env e2)
  | ZExpr.sub e1 e2 => zSub (evalExpr env e1) (evalExpr env e2)
  | ZExpr.mul e1 e2 => zMul (evalExpr env e1) (evalExpr env e2)

def normExpr : ZExpr → NormPoly
  | ZExpr.const c => insertTerm c [] []
  | ZExpr.var i => [(zOne, [i])]
  | ZExpr.neg e => negNorm (normExpr e)
  | ZExpr.add e1 e2 => addNorm (normExpr e1) (normExpr e2)
  | ZExpr.sub e1 e2 => addNorm (normExpr e1) (negNorm (normExpr e2))
  | ZExpr.mul e1 e2 => mulNorm (normExpr e1) (normExpr e2)

theorem evalNorm_normExpr (env : Nat → ZInt) :
    ∀ e : ZExpr, zEqv (evalNorm env (normExpr e)) (evalExpr env e)
  | ZExpr.const c =>
      zEqv_trans (evalNorm_insertTerm env c [] [])
        (zEqv_trans (zAdd_zero (zMul c zOne)) (zMul_one c))
  | ZExpr.var i =>
      zEqv_trans (zAdd_zero _)
        (zEqv_trans (zOne_mul _) (zMul_one (env i)))
  | ZExpr.neg e =>
      zEqv_trans (evalNorm_neg env (normExpr e)) (zEqv_zNeg (evalNorm_normExpr env e))
  | ZExpr.add e1 e2 =>
      zEqv_trans (evalNorm_add env (normExpr e1) (normExpr e2))
        (zEqv_zAdd (evalNorm_normExpr env e1) (evalNorm_normExpr env e2))
  | ZExpr.sub e1 e2 =>
      zEqv_trans (evalNorm_add env (normExpr e1) (negNorm (normExpr e2)))
        (zEqv_zAdd (evalNorm_normExpr env e1)
          (zEqv_trans (evalNorm_neg env (normExpr e2)) (zEqv_zNeg (evalNorm_normExpr env e2))))
  | ZExpr.mul e1 e2 =>
      zEqv_trans (evalNorm_mul env (normExpr e1) (normExpr e2))
        (zEqv_zMul (evalNorm_normExpr env e1) (evalNorm_normExpr env e2))

theorem zPoly_eqv (env : Nat → ZInt) (e1 e2 : ZExpr) (h : normExpr e1 = normExpr e2) :
    zEqv (evalExpr env e1) (evalExpr env e2) := by
  have h1 := zEqv_symm (evalNorm_normExpr env e1)
  have h2 := evalNorm_normExpr env e2
  rw [h] at h1
  exact zEqv_trans h1 h2

end ZPoly

-- ============================================================================
-- Section 4: Key Algebraic Identities via Zero-Axiom Reflection
-- ============================================================================

theorem zSq_add_sub_parallelogram (a b : ZInt) :
    zSq (zAdd a b) + zSq (zSub a b) = 2 * (zSq a + zSq b) := by
  apply zOfNat_inj
  have hL : zEqv (zOfNat (zSq (zAdd a b) + zSq (zSub a b)))
                 (zAdd (zMul (zAdd a b) (zAdd a b)) (zMul (zSub a b) (zSub a b))) :=
    zEqv_trans (zOfNat_add _ _) (zEqv_zAdd (zEqv_ofNat_zSq _) (zEqv_ofNat_zSq _))
  have hR : zEqv (zOfNat (2 * (zSq a + zSq b)))
                 (zMul (zOfNat 2) (zAdd (zMul a a) (zMul b b))) :=
    zEqv_trans (zOfNat_mul _ _)
      (zEqv_zMul (zEqv_refl _) (zEqv_trans (zOfNat_add _ _) (zEqv_zAdd (zEqv_ofNat_zSq a) (zEqv_ofNat_zSq b))))
  let env : Nat → ZInt := fun | 0 => a | _ => b
  let eA := ZPoly.ZExpr.var 0
  let eB := ZPoly.ZExpr.var 1
  let eL := ZPoly.ZExpr.add (ZPoly.ZExpr.mul (ZPoly.ZExpr.add eA eB) (ZPoly.ZExpr.add eA eB))
                            (ZPoly.ZExpr.mul (ZPoly.ZExpr.sub eA eB) (ZPoly.ZExpr.sub eA eB))
  let eR := ZPoly.ZExpr.mul (ZPoly.ZExpr.const (zOfNat 2))
                            (ZPoly.ZExpr.add (ZPoly.ZExpr.mul eA eA) (ZPoly.ZExpr.mul eB eB))
  have hPoly : zEqv (ZPoly.evalExpr env eL) (ZPoly.evalExpr env eR) :=
    ZPoly.zPoly_eqv env eL eR rfl
  exact zEqv_trans hL (zEqv_trans hPoly (zEqv_symm hR))

theorem zSq_brahmagupta (x y u v : ZInt) :
    zSq (zSub (zMul x u) (zMul y v)) + zSq (zAdd (zMul y u) (zMul x v)) =
      (zSq x + zSq y) * (zSq u + zSq v) := by
  apply zOfNat_inj
  have hL : zEqv (zOfNat (zSq (zSub (zMul x u) (zMul y v)) + zSq (zAdd (zMul y u) (zMul x v))))
                 (zAdd (zMul (zSub (zMul x u) (zMul y v)) (zSub (zMul x u) (zMul y v)))
                       (zMul (zAdd (zMul y u) (zMul x v)) (zAdd (zMul y u) (zMul x v)))) :=
    zEqv_trans (zOfNat_add _ _) (zEqv_zAdd (zEqv_ofNat_zSq _) (zEqv_ofNat_zSq _))
  have hR : zEqv (zOfNat ((zSq x + zSq y) * (zSq u + zSq v)))
                 (zMul (zAdd (zMul x x) (zMul y y)) (zAdd (zMul u u) (zMul v v))) :=
    zEqv_trans (zOfNat_mul _ _)
      (zEqv_zMul
        (zEqv_trans (zOfNat_add _ _) (zEqv_zAdd (zEqv_ofNat_zSq x) (zEqv_ofNat_zSq y)))
        (zEqv_trans (zOfNat_add _ _) (zEqv_zAdd (zEqv_ofNat_zSq u) (zEqv_ofNat_zSq v))))
  let env : Nat → ZInt := fun | 0 => x | 1 => y | 2 => u | _ => v
  let ex := ZPoly.ZExpr.var 0
  let ey := ZPoly.ZExpr.var 1
  let eu := ZPoly.ZExpr.var 2
  let ev := ZPoly.ZExpr.var 3
  let t1 := ZPoly.ZExpr.sub (ZPoly.ZExpr.mul ex eu) (ZPoly.ZExpr.mul ey ev)
  let t2 := ZPoly.ZExpr.add (ZPoly.ZExpr.mul ey eu) (ZPoly.ZExpr.mul ex ev)
  let eL := ZPoly.ZExpr.add (ZPoly.ZExpr.mul t1 t1) (ZPoly.ZExpr.mul t2 t2)
  let eR := ZPoly.ZExpr.mul (ZPoly.ZExpr.add (ZPoly.ZExpr.mul ex ex) (ZPoly.ZExpr.mul ey ey))
                            (ZPoly.ZExpr.add (ZPoly.ZExpr.mul eu eu) (ZPoly.ZExpr.mul ev ev))
  have hPoly : zEqv (ZPoly.evalExpr env eL) (ZPoly.evalExpr env eR) :=
    ZPoly.zPoly_eqv env eL eR rfl
  exact zEqv_trans hL (zEqv_trans hPoly (zEqv_symm hR))

theorem zSq_lagrange_cs (x y u v : ZInt) :
    zSq (zAdd (zMul x u) (zMul y v)) + zSq (zSub (zMul x v) (zMul y u)) =
      (zSq x + zSq y) * (zSq u + zSq v) := by
  apply zOfNat_inj
  have hL : zEqv (zOfNat (zSq (zAdd (zMul x u) (zMul y v)) + zSq (zSub (zMul x v) (zMul y u))))
                 (zAdd (zMul (zAdd (zMul x u) (zMul y v)) (zAdd (zMul x u) (zMul y v)))
                       (zMul (zSub (zMul x v) (zMul y u)) (zSub (zMul x v) (zMul y u)))) :=
    zEqv_trans (zOfNat_add _ _) (zEqv_zAdd (zEqv_ofNat_zSq _) (zEqv_ofNat_zSq _))
  have hR : zEqv (zOfNat ((zSq x + zSq y) * (zSq u + zSq v)))
                 (zMul (zAdd (zMul x x) (zMul y y)) (zAdd (zMul u u) (zMul v v))) :=
    zEqv_trans (zOfNat_mul _ _)
      (zEqv_zMul
        (zEqv_trans (zOfNat_add _ _) (zEqv_zAdd (zEqv_ofNat_zSq x) (zEqv_ofNat_zSq y)))
        (zEqv_trans (zOfNat_add _ _) (zEqv_zAdd (zEqv_ofNat_zSq u) (zEqv_ofNat_zSq v))))
  let env : Nat → ZInt := fun | 0 => x | 1 => y | 2 => u | _ => v
  let ex := ZPoly.ZExpr.var 0
  let ey := ZPoly.ZExpr.var 1
  let eu := ZPoly.ZExpr.var 2
  let ev := ZPoly.ZExpr.var 3
  let t1 := ZPoly.ZExpr.add (ZPoly.ZExpr.mul ex eu) (ZPoly.ZExpr.mul ey ev)
  let t2 := ZPoly.ZExpr.sub (ZPoly.ZExpr.mul ex ev) (ZPoly.ZExpr.mul ey eu)
  let eL := ZPoly.ZExpr.add (ZPoly.ZExpr.mul t1 t1) (ZPoly.ZExpr.mul t2 t2)
  let eR := ZPoly.ZExpr.mul (ZPoly.ZExpr.add (ZPoly.ZExpr.mul ex ex) (ZPoly.ZExpr.mul ey ey))
                            (ZPoly.ZExpr.add (ZPoly.ZExpr.mul eu eu) (ZPoly.ZExpr.mul ev ev))
  have hPoly : zEqv (ZPoly.evalExpr env eL) (ZPoly.evalExpr env eR) :=
    ZPoly.zPoly_eqv env eL eR rfl
  exact zEqv_trans hL (zEqv_trans hPoly (zEqv_symm hR))

-- ============================================================================
-- Section 5: Arbitrary-Length Vectors, Matrices, and Signed Cauchy-Schwarz
-- ============================================================================

def zDot : List ZInt → List ZInt → ZInt
  | [], _ => zZero
  | _, [] => zZero
  | x :: xs, y :: ys => zAdd (zMul x y) (zDot xs ys)

def zNormSq : List ZInt → Nat
  | [] => 0
  | x :: xs => zSq x + zNormSq xs

def zVecAdd : List ZInt → List ZInt → List ZInt
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => zAdd x y :: zVecAdd xs ys

def zVecSub : List ZInt → List ZInt → List ZInt
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => zSub x y :: zVecSub xs ys

def zVecScale (k : Nat) : List ZInt → List ZInt
  | [] => []
  | x :: xs => zScale k x :: zVecScale k xs

def zMatVec (rows : List (List ZInt)) (h : List ZInt) : List ZInt :=
  rows.map (fun r => zDot r h)

def zMatFrobSq : List (List ZInt) → Nat
  | [] => 0
  | r :: rs => zNormSq r + zMatFrobSq rs

theorem zNormSq_nil : zNormSq [] = 0 := rfl

theorem zNormSq_cons (x : ZInt) (xs : List ZInt) : zNormSq (x :: xs) = zSq x + zNormSq xs := rfl

theorem zNormSq_append : ∀ (u v : List ZInt), zNormSq (u ++ v) = zNormSq u + zNormSq v
  | [], _ => Eq.symm (Nat.zero_add _)
  | x :: xs, v => by
      show zSq x + zNormSq (xs ++ v) = (zSq x + zNormSq xs) + zNormSq v
      rw [zNormSq_append xs v, Nat.add_assoc]

theorem zNormSq_scale (k : Nat) : ∀ (u : List ZInt), zNormSq (zVecScale k u) = k * k * zNormSq u
  | [] => Eq.symm (Nat.mul_zero _)
  | x :: xs => by
      show zSq (zScale k x) + zNormSq (zVecScale k xs) = k * k * (zSq x + zNormSq xs)
      rw [zSq_scale, zNormSq_scale k xs, Nat.mul_add]

theorem zDot_comm : ∀ (u v : List ZInt), zEqv (zDot u v) (zDot v u)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => zEqv_zAdd (zMul_comm x y) (zDot_comm xs ys)

theorem cs_nat_step (a b q eu ev : Nat) (hq : q * q ≤ eu * ev) :
    (a * b + q) * (a * b + q) ≤ (a * a + eu) * (b * b + ev) := by
  have hcross_sq : (2 * (a * b) * q) * (2 * (a * b) * q) ≤
      (a * a * ev + b * b * eu) * (a * a * ev + b * b * eu) := by
    have h1 : (2 * (a * b) * q) * (2 * (a * b) * q) = 4 * ((a * a) * (b * b) * (q * q)) := by
      rw [NatAlg.pow_nat_mul_sq (2 * (a * b)) q, NatAlg.pow_nat_mul_sq 2 (a * b),
          NatAlg.pow_nat_mul_sq a b, NatAlg.mul_assoc_own 4 ((a * a) * (b * b)) (q * q)]
    have h2 : 4 * ((a * a) * (b * b) * (q * q)) ≤ 4 * ((a * a) * (b * b) * (eu * ev)) :=
      NatAlg.mul_le_mul_left_own 4 (NatAlg.mul_le_mul_left_own ((a * a) * (b * b)) hq)
    have h3 : 4 * ((a * a) * (b * b) * (eu * ev)) = 4 * ((a * a * ev) * (b * b * eu)) := by
      apply congrArg (4 * ·)
      rw [NatAlg.mul_assoc_own (a * a) (b * b) (eu * ev),
          Nat.mul_comm eu ev,
          NatAlg.mul_left_comm_own (b * b) ev eu,
          ← NatAlg.mul_assoc_own (a * a) ev (b * b * eu)]
    have h4 : ∀ X Y : Nat, 4 * (X * Y) ≤ (X + Y) * (X + Y) := by
      intro X Y
      have hsq := NatAlg.sq_diff_sq_sum X Y
      have hsum : (X + Y) * (X + Y) = (X * X + Y * Y) + 2 * (X * Y) := by
        rw [Nat.mul_add, NatAlg.add_mul_own, NatAlg.add_mul_own, Nat.mul_comm Y X,
            Nat.add_assoc (X * X), ← Nat.add_assoc (X * Y) (X * Y) (Y * Y),
            Nat.add_comm (X * Y + X * Y) (Y * Y), ← Nat.add_assoc, ← Nat.two_mul]
      have h4eq : 4 * (X * Y) = 2 * (X * Y) + 2 * (X * Y) := by
        rw [← NatAlg.add_mul_own 2 2 (X * Y)]
      rw [hsum, h4eq, ← hsq]
      exact NatAlg.add_le_add_own (Nat.le_add_left _ _) (Nat.le_refl _)
    rw [h1]
    exact Nat.le_trans h2 (by rw [h3]; exact h4 (a * a * ev) (b * b * eu))
  have hcross : 2 * (a * b) * q ≤ a * a * ev + b * b * eu := NatAlg.le_of_sq_le_sq hcross_sq
  have hL : (a * b + q) * (a * b + q) = (a * a) * (b * b) + q * q + 2 * (a * b) * q := by
    rw [Nat.mul_add, NatAlg.add_mul_own, NatAlg.add_mul_own, Nat.mul_comm q (a * b),
        NatAlg.pow_nat_mul_sq a b, Nat.add_assoc (a * a * (b * b)),
        ← Nat.add_assoc (a * b * q) (a * b * q) (q * q),
        Nat.add_comm (a * b * q + a * b * q) (q * q),
        ← Nat.add_assoc, ← Nat.two_mul (a * b * q), ← NatAlg.mul_assoc_own 2 (a * b) q]
  have hR : (a * a + eu) * (b * b + ev) = (a * a) * (b * b) + eu * ev + (a * a * ev + b * b * eu) := by
    rw [Nat.mul_add, NatAlg.add_mul_own, NatAlg.add_mul_own,
        Nat.add_assoc ((a * a) * (b * b)),
        Nat.add_left_comm (eu * (b * b)) ((a * a) * ev) (eu * ev),
        Nat.add_comm (eu * (b * b)) (eu * ev),
        Nat.add_left_comm ((a * a) * ev) (eu * ev) (eu * (b * b)),
        ← Nat.add_assoc ((a * a) * (b * b)) (eu * ev),
        Nat.mul_comm eu (b * b)]
  rw [hL, hR]
  exact NatAlg.add_le_add_own (NatAlg.add_le_add_own (Nat.le_refl _) hq) hcross

theorem zSq_add_le_abs_sum (x y : ZInt) (a b : Nat) (ha : zSq x = a * a) (hb : zSq y = b * b) :
    zSq (zAdd x y) ≤ (a + b) * (a + b) := by
  have hsum_ge : a * a + b * b ≤ (a + b) * (a + b) := by
    rw [Nat.mul_add, NatAlg.add_mul_own, NatAlg.add_mul_own,
        Nat.add_assoc (a * a), Nat.add_comm (a * b) (b * b),
        ← Nat.add_assoc (b * a) (b * b) (a * b),
        Nat.add_comm (b * a) (b * b),
        Nat.add_assoc (b * b), ← Nat.add_assoc (a * a) (b * b)]
    exact Nat.le_add_right _ _
  cases zCanon_split x with
  | inl hx =>
      cases hx with
      | intro kx hkx =>
          have hka : kx = a := by
            have hsq : kx * kx = a * a := by rw [← zSq_ofNat kx, ← zEqv_zSq hkx, ha]
            exact Nat.le_antisymm (NatAlg.le_of_sq_le_sq (by rw [hsq]; exact Nat.le_refl _))
                                  (NatAlg.le_of_sq_le_sq (by rw [hsq]; exact Nat.le_refl _))
          cases zCanon_split y with
          | inl hy =>
              cases hy with
              | intro ky hky =>
                  have hkb : ky = b := by
                    have hsq : ky * ky = b * b := by rw [← zSq_ofNat ky, ← zEqv_zSq hky, hb]
                    exact Nat.le_antisymm (NatAlg.le_of_sq_le_sq (by rw [hsq]; exact Nat.le_refl _))
                                          (NatAlg.le_of_sq_le_sq (by rw [hsq]; exact Nat.le_refl _))
                  rw [zEqv_zSq (zEqv_zAdd hkx hky), hka, hkb, ← zEqv_zSq (zOfNat_add a b), zSq_ofNat]
                  exact Nat.le_refl _
          | inr hy =>
              cases hy with
              | intro ky hky =>
                  have hkb : ky = b := by
                    have hsq : ky * ky = b * b := by
                      have hneg : zSq (zOfNeg ky) = ky * ky := by
                        rw [← zSq_neg (zOfNeg ky)]; exact zSq_ofNat ky
                      rw [← hneg, ← zEqv_zSq hky, hb]
                    exact Nat.le_antisymm (NatAlg.le_of_sq_le_sq (by rw [hsq]; exact Nat.le_refl _))
                                          (NatAlg.le_of_sq_le_sq (by rw [hsq]; exact Nat.le_refl _))
                  rw [zEqv_zSq (zEqv_zAdd hkx hky), hka, hkb]
                  have heqv : zEqv (zAdd (zOfNat a) (zOfNeg b)) ⟨a, b⟩ := by
                    show (a + 0) + b = a + (0 + b)
                    rw [Nat.add_zero, Nat.zero_add]
                  rw [zEqv_zSq heqv]
                  have hsub : zSq ⟨a, b⟩ + 2 * (a * b) = a * a + b * b := NatAlg.sq_diff_sq_sum a b
                  have hle1 : zSq ⟨a, b⟩ ≤ a * a + b * b := by
                    rw [← hsub]; exact Nat.le_add_right _ _
                  exact Nat.le_trans hle1 hsum_ge
  | inr hx =>
      cases hx with
      | intro kx hkx =>
          have hka : kx = a := by
            have hsq : kx * kx = a * a := by
              have hneg : zSq (zOfNeg kx) = kx * kx := by
                rw [← zSq_neg (zOfNeg kx)]; exact zSq_ofNat kx
              rw [← hneg, ← zEqv_zSq hkx, ha]
            exact Nat.le_antisymm (NatAlg.le_of_sq_le_sq (by rw [hsq]; exact Nat.le_refl _))
                                  (NatAlg.le_of_sq_le_sq (by rw [hsq]; exact Nat.le_refl _))
          cases zCanon_split y with
          | inl hy =>
              cases hy with
              | intro ky hky =>
                  have hkb : ky = b := by
                    have hsq : ky * ky = b * b := by rw [← zSq_ofNat ky, ← zEqv_zSq hky, hb]
                    exact Nat.le_antisymm (NatAlg.le_of_sq_le_sq (by rw [hsq]; exact Nat.le_refl _))
                                          (NatAlg.le_of_sq_le_sq (by rw [hsq]; exact Nat.le_refl _))
                  rw [zEqv_zSq (zEqv_zAdd hkx hky), hka, hkb]
                  have heqv : zEqv (zAdd (zOfNeg a) (zOfNat b)) ⟨b, a⟩ := by
                    show (0 + b) + a = b + (a + 0)
                    rw [Nat.zero_add, Nat.add_zero]
                  rw [zEqv_zSq heqv]
                  have hsub : zSq ⟨b, a⟩ + 2 * (b * a) = b * b + a * a := NatAlg.sq_diff_sq_sum b a
                  have hle1 : zSq ⟨b, a⟩ ≤ a * a + b * b := by
                    rw [Nat.add_comm (a * a) (b * b), ← hsub]; exact Nat.le_add_right _ _
                  exact Nat.le_trans hle1 hsum_ge
          | inr hy =>
              cases hy with
              | intro ky hky =>
                  have hkb : ky = b := by
                    have hsq : ky * ky = b * b := by
                      have hneg : zSq (zOfNeg ky) = ky * ky := by
                        rw [← zSq_neg (zOfNeg ky)]; exact zSq_ofNat ky
                      rw [← hneg, ← zEqv_zSq hky, hb]
                    exact Nat.le_antisymm (NatAlg.le_of_sq_le_sq (by rw [hsq]; exact Nat.le_refl _))
                                          (NatAlg.le_of_sq_le_sq (by rw [hsq]; exact Nat.le_refl _))
                  rw [zEqv_zSq (zEqv_zAdd hkx hky), hka, hkb]
                  have heqv : zEqv (zAdd (zOfNeg a) (zOfNeg b)) (zNeg (zOfNat (a + b))) := rfl
                  rw [zEqv_zSq heqv, zSq_neg, zSq_ofNat]
                  exact Nat.le_refl _

def zAbs (a : ZInt) : Nat := (a.pos - a.neg) + (a.neg - a.pos)

theorem zSq_eq_zAbs_sq (a : ZInt) : zSq a = zAbs a * zAbs a := by
  unfold zSq zAbs
  cases Nat.le_total a.pos a.neg with
  | inl hle =>
      rw [NatAlg.sub_eq_zero_of_le_own hle, Nat.zero_mul, Nat.zero_add, Nat.zero_add]
  | inr hle =>
      rw [NatAlg.sub_eq_zero_of_le_own hle, Nat.zero_mul, Nat.add_zero, Nat.add_zero]

theorem zDot_cs_le : ∀ (u v : List ZInt), zSq (zDot u v) ≤ zNormSq u * zNormSq v
  | [], _ => by show 0 ≤ 0 * zNormSq _; rw [Nat.zero_mul]; exact Nat.le_refl 0
  | _ :: _, [] => by show 0 ≤ zNormSq _ * 0; rw [Nat.mul_zero]; exact Nat.le_refl 0
  | x :: xs, y :: ys => by
      have ih := zDot_cs_le xs ys
      let a := zAbs x
      let b := zAbs y
      let q := zAbs (zDot xs ys)
      have ha : zSq x = a * a := zSq_eq_zAbs_sq x
      have hb : zSq y = b * b := zSq_eq_zAbs_sq y
      have hq : zSq (zDot xs ys) = q * q := zSq_eq_zAbs_sq (zDot xs ys)
      have hxy : zSq (zMul x y) = (a * b) * (a * b) := by
        rw [zSq_mul, ha, hb, NatAlg.pow_nat_mul_sq]
      have htri := zSq_add_le_abs_sum (zMul x y) (zDot xs ys) (a * b) q hxy hq
      have hstep := cs_nat_step a b q (zNormSq xs) (zNormSq ys) (by rw [← hq]; exact ih)
      show zSq (zAdd (zMul x y) (zDot xs ys)) ≤ (zSq x + zNormSq xs) * (zSq y + zNormSq ys)
      rw [ha, hb]
      exact Nat.le_trans htri hstep

theorem zNormSq_lincomb_expand (a b : Nat) :
    ∀ (u v : List ZInt), u.length = v.length →
      zEqv (zOfNat (zNormSq (zVecAdd (zVecScale a u) (zVecScale b v))))
           (zAdd (zOfNat (a * a * zNormSq u + b * b * zNormSq v))
                 (zScale (2 * a * b) (zDot u v)))
  | [], [], _ => by
      show 0 + (2 * a * b * 0) = (a * a * 0 + b * b * 0 + 2 * a * b * 0) + 0
      rw [Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
  | _ :: _, [], h => nomatch h
  | [], _ :: _, h => nomatch h
  | x :: xs, y :: ys, h => by
      have hlen : xs.length = ys.length := NatAlg.succ_inj_own h
      have ih := zNormSq_lincomb_expand a b xs ys hlen
      have hhead : zEqv (zOfNat (zSq (zAdd (zScale a x) (zScale b y))))
                        (zAdd (zOfNat (a * a * zSq x + b * b * zSq y))
                              (zScale (2 * a * b) (zMul x y))) := by
        have hL1 := zEqv_ofNat_zSq (zAdd (zScale a x) (zScale b y))
        have hL2 := zEqv_zMul (zEqv_zAdd (zScale_eq_zMul a x) (zScale_eq_zMul b y))
                              (zEqv_zAdd (zScale_eq_zMul a x) (zScale_eq_zMul b y))
        have hR1 : zEqv (zAdd (zOfNat (a * a * zSq x + b * b * zSq y))
                              (zScale (2 * a * b) (zMul x y)))
                        (zAdd (zAdd (zMul (zMul (zOfNat a) (zOfNat a)) (zMul x x))
                                    (zMul (zMul (zOfNat b) (zOfNat b)) (zMul y y)))
                              (zMul (zMul (zOfNat 2) (zMul (zOfNat a) (zOfNat b))) (zMul x y))) := by
          have ha2 : zEqv (zOfNat (a * a * zSq x)) (zMul (zMul (zOfNat a) (zOfNat a)) (zMul x x)) :=
            zEqv_trans (zOfNat_mul (a * a) (zSq x))
              (zEqv_zMul (zOfNat_mul a a) (zEqv_ofNat_zSq x))
          have hb2 : zEqv (zOfNat (b * b * zSq y)) (zMul (zMul (zOfNat b) (zOfNat b)) (zMul y y)) :=
            zEqv_trans (zOfNat_mul (b * b) (zSq y))
              (zEqv_zMul (zOfNat_mul b b) (zEqv_ofNat_zSq y))
          have h2ab : zEqv (zScale (2 * a * b) (zMul x y))
                           (zMul (zMul (zOfNat 2) (zMul (zOfNat a) (zOfNat b))) (zMul x y)) :=
            zEqv_trans (zScale_eq_zMul (2 * a * b) (zMul x y))
              (zEqv_zMul_left (zMul x y)
                (zEqv_trans (zOfNat_mul (2 * a) b)
                  (zEqv_trans (zEqv_zMul_left (zOfNat b) (zOfNat_mul 2 a))
                    (zMul_assoc (zOfNat 2) (zOfNat a) (zOfNat b)))))
          exact zEqv_zAdd (zEqv_trans (zOfNat_add _ _) (zEqv_zAdd ha2 hb2)) h2ab
        let env : Nat → ZInt := fun | 0 => zOfNat a | 1 => zOfNat b | 2 => x | _ => y
        let ea := ZPoly.ZExpr.var 0
        let eb := ZPoly.ZExpr.var 1
        let ex := ZPoly.ZExpr.var 2
        let ey := ZPoly.ZExpr.var 3
        let s := ZPoly.ZExpr.add (ZPoly.ZExpr.mul ea ex) (ZPoly.ZExpr.mul eb ey)
        let eL := ZPoly.ZExpr.mul s s
        let eR := ZPoly.ZExpr.add
          (ZPoly.ZExpr.add (ZPoly.ZExpr.mul (ZPoly.ZExpr.mul ea ea) (ZPoly.ZExpr.mul ex ex))
                           (ZPoly.ZExpr.mul (ZPoly.ZExpr.mul eb eb) (ZPoly.ZExpr.mul ey ey)))
          (ZPoly.ZExpr.mul (ZPoly.ZExpr.mul (ZPoly.ZExpr.const (zOfNat 2)) (ZPoly.ZExpr.mul ea eb))
                           (ZPoly.ZExpr.mul ex ey))
        have hP : zEqv (ZPoly.evalExpr env eL) (ZPoly.evalExpr env eR) :=
          ZPoly.zPoly_eqv env eL eR rfl
        exact zEqv_trans hL1 (zEqv_trans hL2 (zEqv_trans hP (zEqv_symm hR1)))
      have hcomb := zEqv_zAdd hhead ih
      have hLHS : zEqv (zOfNat (zNormSq (zVecAdd (zVecScale a (x :: xs)) (zVecScale b (y :: ys)))))
                       (zAdd (zOfNat (zSq (zAdd (zScale a x) (zScale b y))))
                             (zOfNat (zNormSq (zVecAdd (zVecScale a xs) (zVecScale b ys))))) :=
        zOfNat_add _ _
      have hNatDist :
          (a * a * zSq x + b * b * zSq y) + (a * a * zNormSq xs + b * b * zNormSq ys) =
          a * a * (zSq x + zNormSq xs) + b * b * (zSq y + zNormSq ys) := by
        rw [Nat.mul_add, Nat.mul_add, Nat.add_assoc,
            Nat.add_left_comm (b * b * zSq y) (a * a * zNormSq xs) (b * b * zNormSq ys),
            ← Nat.add_assoc]
      have hScaleAdd : ∀ (k : Nat) (p q : ZInt),
          zEqv (zAdd (zScale k p) (zScale k q)) (zScale k (zAdd p q)) := fun k p q => by
        show (k * p.pos + k * q.pos) + k * (p.neg + q.neg) =
             k * (p.pos + q.pos) + (k * p.neg + k * q.neg)
        rw [Nat.mul_add, Nat.mul_add]
      have h4swap : ∀ p1 p2 q1 q2 : ZInt,
          zEqv (zAdd (zAdd p1 p2) (zAdd q1 q2)) (zAdd (zAdd p1 q1) (zAdd p2 q2)) := fun p1 p2 q1 q2 =>
        zEqv_trans (zAdd_assoc p1 p2 (zAdd q1 q2))
          (zEqv_trans (zEqv_zAdd (zEqv_refl p1)
              (zEqv_trans (zEqv_symm (zAdd_assoc p2 q1 q2))
                (zEqv_trans (zEqv_zAdd (zAdd_comm p2 q1) (zEqv_refl q2))
                  (zAdd_assoc q1 p2 q2))))
            (zEqv_symm (zAdd_assoc p1 q1 (zAdd p2 q2))))
      have hRHS : zEqv (zAdd (zAdd (zOfNat (a * a * zSq x + b * b * zSq y)) (zScale (2 * a * b) (zMul x y)))
                             (zAdd (zOfNat (a * a * zNormSq xs + b * b * zNormSq ys)) (zScale (2 * a * b) (zDot xs ys))))
                       (zAdd (zOfNat (a * a * (zSq x + zNormSq xs) + b * b * (zSq y + zNormSq ys)))
                             (zScale (2 * a * b) (zAdd (zMul x y) (zDot xs ys)))) :=
        zEqv_trans (h4swap _ _ _ _)
          (zEqv_zAdd
            (by rw [← hNatDist]; exact zEqv_symm (zOfNat_add _ _))
            (hScaleAdd (2 * a * b) (zMul x y) (zDot xs ys)))
      exact zEqv_trans hLHS (zEqv_trans hcomb hRHS)

theorem zNormSq_lincomb_le (a b M : Nat) (u v : List ZInt)
    (hlen : u.length = v.length) (hM : zSq (zDot u v) ≤ M * M) :
    zNormSq (zVecAdd (zVecScale a u) (zVecScale b v)) ≤
      a * a * zNormSq u + b * b * zNormSq v + 2 * a * b * M := by
  have hexp := zNormSq_lincomb_expand a b u v hlen
  cases zCanon_split (zDot u v) with
  | inl hpos =>
      cases hpos with
      | intro k hk =>
          have hkM : k ≤ M := by
            have hsq : k * k ≤ M * M := by rw [← zSq_ofNat k, ← zEqv_zSq hk]; exact hM
            exact NatAlg.le_of_sq_le_sq hsq
          have hscale : zEqv (zScale (2 * a * b) (zDot u v)) (zOfNat (2 * a * b * k)) :=
            zEqv_zScale (2 * a * b) hk
          have heq : zNormSq (zVecAdd (zVecScale a u) (zVecScale b v)) =
              a * a * zNormSq u + b * b * zNormSq v + 2 * a * b * k :=
            zOfNat_inj (zEqv_trans hexp
              (zEqv_trans (zEqv_zAdd (zEqv_refl _) hscale) (zEqv_symm (zOfNat_add _ _))))
          rw [heq]
          exact NatAlg.add_le_add_own (Nat.le_refl _) (NatAlg.mul_le_mul_left_own (2 * a * b) hkM)
  | inr hneg =>
      cases hneg with
      | intro k hk =>
          have hscale : zEqv (zScale (2 * a * b) (zDot u v)) (zOfNeg (2 * a * b * k)) :=
            zEqv_zScale (2 * a * b) hk
          have heq1 : zEqv (zOfNat (zNormSq (zVecAdd (zVecScale a u) (zVecScale b v))))
                           (zAdd (zOfNat (a * a * zNormSq u + b * b * zNormSq v))
                                 (zOfNeg (2 * a * b * k))) :=
            zEqv_trans hexp (zEqv_zAdd (zEqv_refl _) hscale)
          have hnat : zNormSq (zVecAdd (zVecScale a u) (zVecScale b v)) + 2 * a * b * k =
              a * a * zNormSq u + b * b * zNormSq v := by
            have h' : zNormSq (zVecAdd (zVecScale a u) (zVecScale b v)) + (0 + 2 * a * b * k) =
                (a * a * zNormSq u + b * b * zNormSq v + 0) + 0 := heq1
            rw [Nat.zero_add, Nat.add_zero] at h'
            exact h'
          have hle1 : zNormSq (zVecAdd (zVecScale a u) (zVecScale b v)) ≤
              a * a * zNormSq u + b * b * zNormSq v := by
            rw [← hnat]; exact Nat.le_add_right _ _
          exact Nat.le_trans hle1 (Nat.le_add_right _ _)

end SpectralPhaseObstruction
