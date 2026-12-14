-- SPDX-License-Identifier: Apache-2.0
-- Signed integers as sign-magnitude component pairs over Nat,
-- plus pure-Nat algebra helpers with empty axiom lists.
-- Value of (pos, neg) is pos - neg; equivalence is cross-addition
-- of components so every proof is constructive over Nat.

namespace VisualTaint

structure ZZ where
  pos : Nat
  neg : Nat

def zzOfNat (n : Nat) : ZZ := ⟨n, 0⟩

def zzOfNeg (n : Nat) : ZZ := ⟨0, n⟩

def zzNeg (a : ZZ) : ZZ := ⟨a.neg, a.pos⟩

def zzAdd (a b : ZZ) : ZZ := ⟨a.pos + b.pos, a.neg + b.neg⟩

def zzSub (a b : ZZ) : ZZ := zzAdd a (zzNeg b)

def zzMul (a b : ZZ) : ZZ :=
  ⟨a.pos * b.pos + a.neg * b.neg, a.pos * b.neg + a.neg * b.pos⟩

def zzScale (k : Nat) (a : ZZ) : ZZ := ⟨k * a.pos, k * a.neg⟩

def zzEqv (a b : ZZ) : Prop := a.pos + b.neg = b.pos + a.neg

def zzAbs (a : ZZ) : Nat := (a.pos - a.neg) + (a.neg - a.pos)

def zzSq (a : ZZ) : Nat :=
  (a.pos - a.neg) * (a.pos - a.neg) + (a.neg - a.pos) * (a.neg - a.pos)

def zzEnergy : List ZZ -> Nat
  | [] => 0
  | a :: xs => zzSq a + zzEnergy xs

-- Pure-Nat constructive helpers (empty axiom lists)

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

theorem add_sub_cancel_own : ∀ (m k : Nat), (k + m) - m = k := by
  intro m
  induction m with
  | zero => intro k; rfl
  | succ m ih =>
    intro k
    show ((k + m) + 1) - (m + 1) = k
    rw [succ_sub_succ_own, ih k]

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

theorem add_left_cancel_own : ∀ (c a b : Nat), c + a = c + b → a = b := by
  intro c
  induction c with
  | zero =>
    intro a b h
    rw [Nat.zero_add, Nat.zero_add] at h
    exact h
  | succ c ih =>
    intro a b h
    rw [Nat.succ_add, Nat.succ_add] at h
    exact ih a b (Nat.succ.inj h)

theorem add_right_cancel_own (a b c : Nat) (h : a + c = b + c) : a = b := by
  rw [Nat.add_comm a c, Nat.add_comm b c] at h
  exact add_left_cancel_own c a b h

theorem eq_zero_of_add_eq_zero (a b : Nat) (h : a + b = 0) : a = 0 ∧ b = 0 := by
  cases a with
  | zero =>
    rw [Nat.zero_add] at h
    exact ⟨rfl, h⟩
  | succ a =>
    rw [Nat.succ_add] at h
    cases h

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

theorem add_four_swap (a b c d : Nat) :
    (a + b) + (c + d) = (a + c) + (b + d) :=
  calc (a + b) + (c + d) = a + (b + (c + d)) := Nat.add_assoc a b (c + d)
    _ = a + (c + (b + d)) := congrArg (fun t => a + t) (Nat.add_left_comm b c d)
    _ = (a + c) + (b + d) := (Nat.add_assoc a c (b + d)).symm

theorem mul_shift_id (d1 d2 m1 m2 : Nat) :
    m1 * m2 + (d1 + m1) * (d2 + m2)
      = d1 * d2 + (m1 * (d2 + m2) + (d1 + m1) * m2) := by
  rw [add_mul_distrib, Nat.mul_add d1 d2 m2, Nat.mul_add m1 d2 m2, add_mul_distrib]
  calc m1 * m2 + ((d1 * d2 + d1 * m2) + (m1 * d2 + m1 * m2))
      = m1 * m2 + (d1 * d2 + (d1 * m2 + (m1 * d2 + m1 * m2))) :=
          congrArg (fun t => m1 * m2 + t) (Nat.add_assoc (d1 * d2) (d1 * m2) (m1 * d2 + m1 * m2))
    _ = d1 * d2 + (m1 * m2 + (d1 * m2 + (m1 * d2 + m1 * m2))) :=
          Nat.add_left_comm (m1 * m2) (d1 * d2) _
    _ = d1 * d2 + ((m1 * d2 + m1 * m2) + (d1 * m2 + m1 * m2)) := by
          apply congrArg (fun t => d1 * d2 + t)
          calc m1 * m2 + (d1 * m2 + (m1 * d2 + m1 * m2))
              = (m1 * m2 + d1 * m2) + (m1 * d2 + m1 * m2) := (Nat.add_assoc _ _ _).symm
            _ = (m1 * d2 + m1 * m2) + (m1 * m2 + d1 * m2) := Nat.add_comm _ _
            _ = (m1 * d2 + m1 * m2) + (d1 * m2 + m1 * m2) :=
                  congrArg (fun t => (m1 * d2 + m1 * m2) + t) (Nat.add_comm _ _)

theorem add_opp_eqv_l (da db ma mb : Nat) :
    zzEqv ⟨ma + (db + mb), (da + ma) + mb⟩ ⟨db, da⟩ := by
  unfold zzEqv
  calc (ma + (db + mb)) + da
      = (ma + db) + (mb + da) := by rw [← Nat.add_assoc, Nat.add_assoc (ma + db)]
    _ = (db + ma) + (da + mb) := by rw [Nat.add_comm ma db, Nat.add_comm mb da]
    _ = db + (ma + (da + mb)) := Nat.add_assoc db ma (da + mb)
    _ = db + (da + (ma + mb)) := congrArg (fun t => db + t) (Nat.add_left_comm ma da mb)
    _ = db + ((da + ma) + mb) := congrArg (fun t => db + t) (Nat.add_assoc da ma mb).symm

theorem add_opp_eqv_r (da db ma mb : Nat) :
    zzEqv ⟨(da + ma) + mb, ma + (db + mb)⟩ ⟨da, db⟩ := by
  unfold zzEqv
  calc ((da + ma) + mb) + db
      = (da + ma) + (mb + db) := Nat.add_assoc (da + ma) mb db
    _ = da + (ma + (mb + db)) := Nat.add_assoc da ma (mb + db)
    _ = da + (ma + (db + mb)) := congrArg (fun t => da + (ma + t)) (Nat.add_comm mb db)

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

theorem sq_add_expand (x y : Nat) :
    (x + y) * (x + y) = x * x + y * y + 2 * (x * y) := by
  rw [add_mul_distrib, Nat.mul_add, Nat.mul_add, Nat.mul_comm y x, two_mul_own]
  exact sum_rearr3 (x * x) (y * y) (x * y)

theorem parallelogram_nat (x y : Nat) :
    (x + y) * (x + y) + ((x - y) * (x - y) + (y - x) * (y - x))
      = 2 * (x * x + y * y) := by
  rw [sq_add_expand x y, two_mul_own (x * x + y * y)]
  calc (x * x + y * y + 2 * (x * y))
        + ((x - y) * (x - y) + (y - x) * (y - x))
      = (x * x + y * y)
        + (2 * (x * y) + ((x - y) * (x - y) + (y - x) * (y - x))) :=
          Nat.add_assoc _ _ _
    _ = (x * x + y * y)
        + (((x - y) * (x - y) + (y - x) * (y - x)) + 2 * (x * y)) :=
          congrArg (fun t => (x * x + y * y) + t) (Nat.add_comm _ _)
    _ = (x * x + y * y) + (x * x + y * y) :=
          congrArg (fun t => (x * x + y * y) + t) (sq_trunc x y).symm

-- Signed-integer ZZ theorems

theorem zzNeg_neg (a : ZZ) : zzNeg (zzNeg a) = a := by
  cases a with
  | mk p n => rfl

theorem zzAbs_neg (a : ZZ) : zzAbs (zzNeg a) = zzAbs a := by
  cases a with
  | mk p n =>
    show (n - p) + (p - n) = (p - n) + (n - p)
    exact Nat.add_comm _ _

theorem zzSq_neg (a : ZZ) : zzSq (zzNeg a) = zzSq a := by
  cases a with
  | mk p n =>
    show (n - p) * (n - p) + (p - n) * (p - n)
      = (p - n) * (p - n) + (n - p) * (n - p)
    exact Nat.add_comm _ _

theorem zzSq_eq_zzAbs_sq (a : ZZ) : zzSq a = zzAbs a * zzAbs a := by
  unfold zzSq zzAbs
  cases Nat.le_total a.pos a.neg with
  | inl h =>
    have hz : a.pos - a.neg = 0 := sub_eq_zero_own a.neg a.pos h
    rw [hz, Nat.mul_zero, Nat.zero_add, Nat.zero_add]
  | inr h =>
    have hz : a.neg - a.pos = 0 := sub_eq_zero_own a.pos a.neg h
    rw [hz, Nat.mul_zero, Nat.add_zero, Nat.add_zero]

theorem zzAbs_of_add_left (k m : Nat) : zzAbs ⟨k + m, m⟩ = k := by
  unfold zzAbs
  have h1 : (k + m) - m = k := add_sub_cancel_own m k
  have h2 : m - (k + m) = 0 := by
    have hle : m ≤ k + m := by
      rw [Nat.add_comm]
      exact Nat.le_add_right m k
    exact sub_eq_zero_own (k + m) m hle
  show ((k + m) - m) + (m - (k + m)) = k
  rw [h1, h2, Nat.add_zero]

theorem zzAbs_of_add_right (k m : Nat) : zzAbs ⟨m, k + m⟩ = k := by
  have h := zzAbs_neg ⟨k + m, m⟩
  exact Eq.trans h (zzAbs_of_add_left k m)

theorem zzAbs_eqv (a b : ZZ) (h : zzEqv a b) : zzAbs a = zzAbs b := by
  unfold zzEqv at h
  unfold zzAbs
  cases Nat.le_total a.pos a.neg with
  | inl ha =>
    have haz : a.pos - a.neg = 0 := sub_eq_zero_own a.neg a.pos ha
    have has : (a.neg - a.pos) + a.pos = a.neg := sub_add_cancel_own a.neg a.pos ha
    cases Nat.le_total b.pos b.neg with
    | inl hb =>
      have hbz : b.pos - b.neg = 0 := sub_eq_zero_own b.neg b.pos hb
      have hbs : (b.neg - b.pos) + b.pos = b.neg := sub_add_cancel_own b.neg b.pos hb
      rw [haz, hbz, Nat.zero_add, Nat.zero_add]
      have eq1 : a.pos + ((b.neg - b.pos) + b.pos) = b.pos + ((a.neg - a.pos) + a.pos) := by
        rw [hbs, has]
        exact h
      have eq2 : (b.neg - b.pos) + (a.pos + b.pos) = (a.neg - a.pos) + (a.pos + b.pos) :=
        calc (b.neg - b.pos) + (a.pos + b.pos)
            = a.pos + ((b.neg - b.pos) + b.pos) :=
                Nat.add_left_comm (b.neg - b.pos) a.pos b.pos
          _ = b.pos + ((a.neg - a.pos) + a.pos) := eq1
          _ = (a.neg - a.pos) + (b.pos + a.pos) :=
                (Nat.add_left_comm (a.neg - a.pos) b.pos a.pos).symm
          _ = (a.neg - a.pos) + (a.pos + b.pos) :=
                congrArg (fun t => (a.neg - a.pos) + t) (Nat.add_comm b.pos a.pos)
      exact (add_right_cancel_own (b.neg - b.pos) (a.neg - a.pos) (a.pos + b.pos) eq2).symm
    | inr hb =>
      have hbz : b.neg - b.pos = 0 := sub_eq_zero_own b.pos b.neg hb
      have hbs : (b.pos - b.neg) + b.neg = b.pos := sub_add_cancel_own b.pos b.neg hb
      rw [haz, hbz, Nat.zero_add, Nat.add_zero]
      have eq1 : 0 + (a.pos + b.neg) = ((b.pos - b.neg) + (a.neg - a.pos)) + (a.pos + b.neg) := by
        rw [Nat.zero_add]
        calc a.pos + b.neg = b.pos + a.neg := h
          _ = ((b.pos - b.neg) + b.neg) + ((a.neg - a.pos) + a.pos) := by rw [hbs, has]
          _ = ((b.pos - b.neg) + (a.neg - a.pos)) + (b.neg + a.pos) :=
                add_four_swap (b.pos - b.neg) b.neg (a.neg - a.pos) a.pos
          _ = ((b.pos - b.neg) + (a.neg - a.pos)) + (a.pos + b.neg) :=
                congrArg (fun t => ((b.pos - b.neg) + (a.neg - a.pos)) + t) (Nat.add_comm b.neg a.pos)
      have hz0 : (b.pos - b.neg) + (a.neg - a.pos) = 0 :=
        (add_right_cancel_own 0 ((b.pos - b.neg) + (a.neg - a.pos)) (a.pos + b.neg) eq1).symm
      have hboth := eq_zero_of_add_eq_zero (b.pos - b.neg) (a.neg - a.pos) hz0
      rw [hboth.1, hboth.2]
  | inr ha =>
    have haz : a.neg - a.pos = 0 := sub_eq_zero_own a.pos a.neg ha
    have has : (a.pos - a.neg) + a.neg = a.pos := sub_add_cancel_own a.pos a.neg ha
    cases Nat.le_total b.pos b.neg with
    | inl hb =>
      have hbz : b.pos - b.neg = 0 := sub_eq_zero_own b.neg b.pos hb
      have hbs : (b.neg - b.pos) + b.pos = b.neg := sub_add_cancel_own b.neg b.pos hb
      rw [haz, hbz, Nat.add_zero, Nat.zero_add]
      have eq1 : ((a.pos - a.neg) + (b.neg - b.pos)) + (a.neg + b.pos) = 0 + (a.neg + b.pos) := by
        rw [Nat.zero_add]
        calc ((a.pos - a.neg) + (b.neg - b.pos)) + (a.neg + b.pos)
            = ((a.pos - a.neg) + a.neg) + ((b.neg - b.pos) + b.pos) :=
                (add_four_swap (a.pos - a.neg) a.neg (b.neg - b.pos) b.pos).symm
          _ = a.pos + b.neg := by rw [has, hbs]
          _ = b.pos + a.neg := h
          _ = a.neg + b.pos := Nat.add_comm b.pos a.neg
      have hz0 : (a.pos - a.neg) + (b.neg - b.pos) = 0 :=
        add_right_cancel_own ((a.pos - a.neg) + (b.neg - b.pos)) 0 (a.neg + b.pos) eq1
      have hboth := eq_zero_of_add_eq_zero (a.pos - a.neg) (b.neg - b.pos) hz0
      rw [hboth.1, hboth.2]
    | inr hb =>
      have hbz : b.neg - b.pos = 0 := sub_eq_zero_own b.pos b.neg hb
      have hbs : (b.pos - b.neg) + b.neg = b.pos := sub_add_cancel_own b.pos b.neg hb
      rw [haz, hbz, Nat.add_zero, Nat.add_zero]
      have eq1 : ((a.pos - a.neg) + a.neg) + b.neg = ((b.pos - b.neg) + b.neg) + a.neg := by
        rw [has, hbs]
        exact h
      have eq2 : (a.pos - a.neg) + (a.neg + b.neg) = (b.pos - b.neg) + (a.neg + b.neg) :=
        calc (a.pos - a.neg) + (a.neg + b.neg)
            = ((a.pos - a.neg) + a.neg) + b.neg := (Nat.add_assoc _ _ _).symm
          _ = ((b.pos - b.neg) + b.neg) + a.neg := eq1
          _ = (b.pos - b.neg) + (b.neg + a.neg) := Nat.add_assoc _ _ _
          _ = (b.pos - b.neg) + (a.neg + b.neg) :=
                congrArg (fun t => (b.pos - b.neg) + t) (Nat.add_comm b.neg a.neg)
      exact add_right_cancel_own (a.pos - a.neg) (b.pos - b.neg) (a.neg + b.neg) eq2

theorem zzSq_eqv (a b : ZZ) (h : zzEqv a b) : zzSq a = zzSq b := by
  rw [zzSq_eq_zzAbs_sq, zzSq_eq_zzAbs_sq, zzAbs_eqv a b h]

theorem zzSq_eq_zero_of_eq (a : ZZ) (h : a.pos = a.neg) : zzSq a = 0 := by
  unfold zzSq
  rw [h, Nat.sub_self]

theorem zzAdd_comm_eqv (a b : ZZ) :
    zzEqv (zzAdd a b) (zzAdd b a) := by
  unfold zzEqv zzAdd
  rw [Nat.add_comm a.pos b.pos, Nat.add_comm a.neg b.neg,
    Nat.add_comm b.neg a.neg, Nat.add_comm b.pos a.pos]

theorem zzAdd_assoc_eqv (a b c : ZZ) :
    zzEqv (zzAdd (zzAdd a b) c) (zzAdd a (zzAdd b c)) := by
  unfold zzEqv zzAdd
  rw [Nat.add_assoc a.pos b.pos c.pos, Nat.add_assoc a.neg b.neg c.neg]

theorem zzOfNat_sq (n : Nat) : zzSq (zzOfNat n) = n * n := by
  unfold zzSq zzOfNat
  rw [Nat.sub_zero, Nat.zero_sub, Nat.mul_zero, Nat.add_zero]

theorem zzOfNeg_sq (n : Nat) : zzSq (zzOfNeg n) = n * n := by
  unfold zzSq zzOfNeg
  rw [Nat.sub_zero, Nat.zero_sub, Nat.mul_zero, Nat.zero_add]

theorem zzOfNat_add_self_eqv (n : Nat) :
    zzEqv (zzAdd (zzOfNat n) (zzOfNeg n)) ⟨0, 0⟩ := by
  unfold zzEqv zzAdd zzOfNat zzOfNeg
  rw [Nat.add_zero, Nat.zero_add, Nat.zero_add, Nat.add_zero]

theorem zzAbs_mul (a b : ZZ) : zzAbs (zzMul a b) = zzAbs a * zzAbs b := by
  unfold zzMul
  cases Nat.le_total a.pos a.neg with
  | inl ha =>
    have haz : a.pos - a.neg = 0 := sub_eq_zero_own a.neg a.pos ha
    have has : (a.neg - a.pos) + a.pos = a.neg := sub_add_cancel_own a.neg a.pos ha
    have hA : zzAbs a = a.neg - a.pos := by unfold zzAbs; rw [haz, Nat.zero_add]
    cases Nat.le_total b.pos b.neg with
    | inl hb =>
      have hbz : b.pos - b.neg = 0 := sub_eq_zero_own b.neg b.pos hb
      have hbs : (b.neg - b.pos) + b.pos = b.neg := sub_add_cancel_own b.neg b.pos hb
      have hB : zzAbs b = b.neg - b.pos := by unfold zzAbs; rw [hbz, Nat.zero_add]
      have hm := mul_shift_id (a.neg - a.pos) (b.neg - b.pos) a.pos b.pos
      rw [has, hbs] at hm
      rw [hA, hB, hm]
      exact zzAbs_of_add_left ((a.neg - a.pos) * (b.neg - b.pos))
        (a.pos * b.neg + a.neg * b.pos)
    | inr hb =>
      have hbz : b.neg - b.pos = 0 := sub_eq_zero_own b.pos b.neg hb
      have hbs : (b.pos - b.neg) + b.neg = b.pos := sub_add_cancel_own b.pos b.neg hb
      have hB : zzAbs b = b.pos - b.neg := by unfold zzAbs; rw [hbz, Nat.add_zero]
      have hm := mul_shift_id (a.neg - a.pos) (b.pos - b.neg) a.pos b.neg
      rw [has, hbs] at hm
      rw [hA, hB, hm]
      exact zzAbs_of_add_right ((a.neg - a.pos) * (b.pos - b.neg))
        (a.pos * b.pos + a.neg * b.neg)
  | inr ha =>
    have haz : a.neg - a.pos = 0 := sub_eq_zero_own a.pos a.neg ha
    have has : (a.pos - a.neg) + a.neg = a.pos := sub_add_cancel_own a.pos a.neg ha
    have hA : zzAbs a = a.pos - a.neg := by unfold zzAbs; rw [haz, Nat.add_zero]
    cases Nat.le_total b.pos b.neg with
    | inl hb =>
      have hbz : b.pos - b.neg = 0 := sub_eq_zero_own b.neg b.pos hb
      have hbs : (b.neg - b.pos) + b.pos = b.neg := sub_add_cancel_own b.neg b.pos hb
      have hB : zzAbs b = b.neg - b.pos := by unfold zzAbs; rw [hbz, Nat.zero_add]
      have hm := mul_shift_id (a.pos - a.neg) (b.neg - b.pos) a.neg b.pos
      rw [has, hbs] at hm
      rw [hA, hB, Nat.add_comm (a.pos * b.pos) (a.neg * b.neg),
          Nat.add_comm (a.pos * b.neg) (a.neg * b.pos), hm,
          Nat.add_comm (a.neg * b.neg) (a.pos * b.pos)]
      exact zzAbs_of_add_right ((a.pos - a.neg) * (b.neg - b.pos))
        (a.pos * b.pos + a.neg * b.neg)
    | inr hb =>
      have hbz : b.neg - b.pos = 0 := sub_eq_zero_own b.pos b.neg hb
      have hbs : (b.pos - b.neg) + b.neg = b.pos := sub_add_cancel_own b.pos b.neg hb
      have hB : zzAbs b = b.pos - b.neg := by unfold zzAbs; rw [hbz, Nat.add_zero]
      have hm := mul_shift_id (a.pos - a.neg) (b.pos - b.neg) a.neg b.neg
      rw [has, hbs] at hm
      rw [hA, hB, Nat.add_comm (a.pos * b.pos) (a.neg * b.neg), hm,
          Nat.add_comm (a.neg * b.pos) (a.pos * b.neg)]
      exact zzAbs_of_add_left ((a.pos - a.neg) * (b.pos - b.neg))
        (a.pos * b.neg + a.neg * b.pos)

theorem zzSq_mul (a b : ZZ) : zzSq (zzMul a b) = zzSq a * zzSq b := by
  rw [zzSq_eq_zzAbs_sq, zzSq_eq_zzAbs_sq, zzSq_eq_zzAbs_sq, zzAbs_mul, mul24]

theorem zzScale_eqv_mul (k : Nat) (a : ZZ) :
    zzEqv (zzScale k a) (zzMul (zzOfNat k) a) := by
  unfold zzEqv zzScale zzMul zzOfNat
  rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero]

theorem zzSq_scale (k : Nat) (a : ZZ) :
    zzSq (zzScale k a) = (k * k) * zzSq a := by
  rw [zzSq_eqv _ _ (zzScale_eqv_mul k a), zzSq_mul, zzOfNat_sq]

theorem zzAbs_add_le (a b : ZZ) :
    zzAbs (zzAdd a b) ≤ zzAbs a + zzAbs b := by
  unfold zzAdd
  cases Nat.le_total a.pos a.neg with
  | inl ha =>
    have haz : a.pos - a.neg = 0 := sub_eq_zero_own a.neg a.pos ha
    have has : (a.neg - a.pos) + a.pos = a.neg := sub_add_cancel_own a.neg a.pos ha
    have hA : zzAbs a = a.neg - a.pos := by unfold zzAbs; rw [haz, Nat.zero_add]
    cases Nat.le_total b.pos b.neg with
    | inl hb =>
      have hbz : b.pos - b.neg = 0 := sub_eq_zero_own b.neg b.pos hb
      have hbs : (b.neg - b.pos) + b.pos = b.neg := sub_add_cancel_own b.neg b.pos hb
      have hB : zzAbs b = b.neg - b.pos := by unfold zzAbs; rw [hbz, Nat.zero_add]
      have heq : zzEqv ⟨a.pos + b.pos, a.neg + b.neg⟩
          (zzOfNeg ((a.neg - a.pos) + (b.neg - b.pos))) := by
        unfold zzEqv zzOfNeg
        rw [Nat.zero_add]
        calc a.pos + b.pos + ((a.neg - a.pos) + (b.neg - b.pos))
            = ((a.neg - a.pos) + a.pos) + ((b.neg - b.pos) + b.pos) := by
                rw [Nat.add_comm (a.pos + b.pos)]
                exact add_four_swap (a.neg - a.pos) (b.neg - b.pos) a.pos b.pos
          _ = a.neg + b.neg := by rw [has, hbs]
      rw [hA, hB, zzAbs_eqv _ _ heq]
      unfold zzAbs zzOfNeg
      rw [Nat.zero_sub, Nat.sub_zero, Nat.zero_add]
      exact Nat.le_refl _
    | inr hb =>
      have hbz : b.neg - b.pos = 0 := sub_eq_zero_own b.pos b.neg hb
      have hbs : (b.pos - b.neg) + b.neg = b.pos := sub_add_cancel_own b.pos b.neg hb
      have hB : zzAbs b = b.pos - b.neg := by unfold zzAbs; rw [hbz, Nat.add_zero]
      have heq := add_opp_eqv_l (a.neg - a.pos) (b.pos - b.neg) a.pos b.neg
      rw [has, hbs] at heq
      rw [hA, hB, zzAbs_eqv _ _ heq]
      unfold zzAbs
      cases Nat.le_total (b.pos - b.neg) (a.neg - a.pos) with
      | inl hle =>
        rw [sub_eq_zero_own _ _ hle, Nat.zero_add]
        exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _)
      | inr hle =>
        rw [sub_eq_zero_own _ _ hle, Nat.add_zero]
        exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_add_left _ _)
  | inr ha =>
    have haz : a.neg - a.pos = 0 := sub_eq_zero_own a.pos a.neg ha
    have has : (a.pos - a.neg) + a.neg = a.pos := sub_add_cancel_own a.pos a.neg ha
    have hA : zzAbs a = a.pos - a.neg := by unfold zzAbs; rw [haz, Nat.add_zero]
    cases Nat.le_total b.pos b.neg with
    | inl hb =>
      have hbz : b.pos - b.neg = 0 := sub_eq_zero_own b.neg b.pos hb
      have hbs : (b.neg - b.pos) + b.pos = b.neg := sub_add_cancel_own b.neg b.pos hb
      have hB : zzAbs b = b.neg - b.pos := by unfold zzAbs; rw [hbz, Nat.zero_add]
      have heq := add_opp_eqv_r (a.pos - a.neg) (b.neg - b.pos) a.neg b.pos
      rw [has, hbs] at heq
      rw [hA, hB, zzAbs_eqv _ _ heq]
      unfold zzAbs
      cases Nat.le_total (a.pos - a.neg) (b.neg - b.pos) with
      | inl hle =>
        rw [sub_eq_zero_own _ _ hle, Nat.zero_add]
        exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_add_left _ _)
      | inr hle =>
        rw [sub_eq_zero_own _ _ hle, Nat.add_zero]
        exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _)
    | inr hb =>
      have hbz : b.neg - b.pos = 0 := sub_eq_zero_own b.pos b.neg hb
      have hbs : (b.pos - b.neg) + b.neg = b.pos := sub_add_cancel_own b.pos b.neg hb
      have hB : zzAbs b = b.pos - b.neg := by unfold zzAbs; rw [hbz, Nat.add_zero]
      have heq : zzEqv ⟨a.pos + b.pos, a.neg + b.neg⟩
          (zzOfNat ((a.pos - a.neg) + (b.pos - b.neg))) := by
        unfold zzEqv zzOfNat
        rw [Nat.add_zero]
        calc a.pos + b.pos
            = ((a.pos - a.neg) + a.neg) + ((b.pos - b.neg) + b.neg) := by rw [has, hbs]
          _ = ((a.pos - a.neg) + (b.pos - b.neg)) + (a.neg + b.neg) :=
                add_four_swap (a.pos - a.neg) a.neg (b.pos - b.neg) b.neg
      rw [hA, hB, zzAbs_eqv _ _ heq]
      unfold zzAbs zzOfNat
      rw [Nat.sub_zero, Nat.zero_sub, Nat.add_zero]
      exact Nat.le_refl _

theorem zzSq_add_sub_parallelogram (a b : ZZ) :
    zzSq (zzAdd a b) + zzSq (zzSub a b) = 2 * (zzSq a + zzSq b) := by
  unfold zzSub zzAdd zzNeg
  cases Nat.le_total a.pos a.neg with
  | inl ha =>
    have haz : a.pos - a.neg = 0 := sub_eq_zero_own a.neg a.pos ha
    have has : (a.neg - a.pos) + a.pos = a.neg := sub_add_cancel_own a.neg a.pos ha
    have hA : zzSq a = (a.neg - a.pos) * (a.neg - a.pos) := by
      unfold zzSq; rw [haz, Nat.mul_zero, Nat.zero_add]
    cases Nat.le_total b.pos b.neg with
    | inl hb =>
      have hbz : b.pos - b.neg = 0 := sub_eq_zero_own b.neg b.pos hb
      have hbs : (b.neg - b.pos) + b.pos = b.neg := sub_add_cancel_own b.neg b.pos hb
      have hB : zzSq b = (b.neg - b.pos) * (b.neg - b.pos) := by
        unfold zzSq; rw [hbz, Nat.mul_zero, Nat.zero_add]
      have e1 : zzEqv ⟨a.pos + b.pos, a.neg + b.neg⟩
          (zzOfNeg ((a.neg - a.pos) + (b.neg - b.pos))) := by
        unfold zzEqv zzOfNeg; rw [Nat.zero_add]
        calc a.pos + b.pos + ((a.neg - a.pos) + (b.neg - b.pos))
            = ((a.neg - a.pos) + a.pos) + ((b.neg - b.pos) + b.pos) := by
                rw [Nat.add_comm (a.pos + b.pos)]
                exact add_four_swap (a.neg - a.pos) (b.neg - b.pos) a.pos b.pos
          _ = a.neg + b.neg := by rw [has, hbs]
      have e2 := add_opp_eqv_l (a.neg - a.pos) (b.neg - b.pos) a.pos b.pos
      rw [has, hbs] at e2
      rw [zzSq_eqv _ _ e1, zzSq_eqv _ _ e2, zzOfNeg_sq, hA, hB]
      unfold zzSq
      rw [Nat.add_comm (((b.neg - b.pos) - (a.neg - a.pos)) * ((b.neg - b.pos) - (a.neg - a.pos)))]
      exact parallelogram_nat (a.neg - a.pos) (b.neg - b.pos)
    | inr hb =>
      have hbz : b.neg - b.pos = 0 := sub_eq_zero_own b.pos b.neg hb
      have hbs : (b.pos - b.neg) + b.neg = b.pos := sub_add_cancel_own b.pos b.neg hb
      have hB : zzSq b = (b.pos - b.neg) * (b.pos - b.neg) := by
        unfold zzSq; rw [hbz, Nat.mul_zero, Nat.add_zero]
      have e1 := add_opp_eqv_l (a.neg - a.pos) (b.pos - b.neg) a.pos b.neg
      rw [has, hbs] at e1
      have e2 : zzEqv ⟨a.pos + b.neg, a.neg + b.pos⟩
          (zzOfNeg ((a.neg - a.pos) + (b.pos - b.neg))) := by
        unfold zzEqv zzOfNeg; rw [Nat.zero_add]
        calc a.pos + b.neg + ((a.neg - a.pos) + (b.pos - b.neg))
            = ((a.neg - a.pos) + a.pos) + ((b.pos - b.neg) + b.neg) := by
                rw [Nat.add_comm (a.pos + b.neg)]
                exact add_four_swap (a.neg - a.pos) (b.pos - b.neg) a.pos b.neg
          _ = a.neg + b.pos := by rw [has, hbs]
      rw [zzSq_eqv _ _ e1, zzSq_eqv _ _ e2, zzOfNeg_sq, hA, hB, Nat.add_comm]
      unfold zzSq
      rw [Nat.add_comm (((b.pos - b.neg) - (a.neg - a.pos)) * ((b.pos - b.neg) - (a.neg - a.pos)))]
      exact parallelogram_nat (a.neg - a.pos) (b.pos - b.neg)
  | inr ha =>
    have haz : a.neg - a.pos = 0 := sub_eq_zero_own a.pos a.neg ha
    have has : (a.pos - a.neg) + a.neg = a.pos := sub_add_cancel_own a.pos a.neg ha
    have hA : zzSq a = (a.pos - a.neg) * (a.pos - a.neg) := by
      unfold zzSq; rw [haz, Nat.mul_zero, Nat.add_zero]
    cases Nat.le_total b.pos b.neg with
    | inl hb =>
      have hbz : b.pos - b.neg = 0 := sub_eq_zero_own b.neg b.pos hb
      have hbs : (b.neg - b.pos) + b.pos = b.neg := sub_add_cancel_own b.neg b.pos hb
      have hB : zzSq b = (b.neg - b.pos) * (b.neg - b.pos) := by
        unfold zzSq; rw [hbz, Nat.mul_zero, Nat.zero_add]
      have e1 := add_opp_eqv_r (a.pos - a.neg) (b.neg - b.pos) a.neg b.pos
      rw [has, hbs] at e1
      have e2 : zzEqv ⟨a.pos + b.neg, a.neg + b.pos⟩
          (zzOfNat ((a.pos - a.neg) + (b.neg - b.pos))) := by
        unfold zzEqv zzOfNat; rw [Nat.add_zero]
        calc a.pos + b.neg
            = ((a.pos - a.neg) + a.neg) + ((b.neg - b.pos) + b.pos) := by rw [has, hbs]
          _ = ((a.pos - a.neg) + (b.neg - b.pos)) + (a.neg + b.pos) :=
                add_four_swap (a.pos - a.neg) a.neg (b.neg - b.pos) b.pos
      rw [zzSq_eqv _ _ e1, zzSq_eqv _ _ e2, zzOfNat_sq, hA, hB, Nat.add_comm]
      unfold zzSq
      exact parallelogram_nat (a.pos - a.neg) (b.neg - b.pos)
    | inr hb =>
      have hbz : b.neg - b.pos = 0 := sub_eq_zero_own b.pos b.neg hb
      have hbs : (b.pos - b.neg) + b.neg = b.pos := sub_add_cancel_own b.pos b.neg hb
      have hB : zzSq b = (b.pos - b.neg) * (b.pos - b.neg) := by
        unfold zzSq; rw [hbz, Nat.mul_zero, Nat.add_zero]
      have e1 : zzEqv ⟨a.pos + b.pos, a.neg + b.neg⟩
          (zzOfNat ((a.pos - a.neg) + (b.pos - b.neg))) := by
        unfold zzEqv zzOfNat; rw [Nat.add_zero]
        calc a.pos + b.pos
            = ((a.pos - a.neg) + a.neg) + ((b.pos - b.neg) + b.neg) := by rw [has, hbs]
          _ = ((a.pos - a.neg) + (b.pos - b.neg)) + (a.neg + b.neg) :=
                add_four_swap (a.pos - a.neg) a.neg (b.pos - b.neg) b.neg
      have e2 := add_opp_eqv_r (a.pos - a.neg) (b.pos - b.neg) a.neg b.neg
      rw [has, hbs] at e2
      rw [zzSq_eqv _ _ e1, zzSq_eqv _ _ e2, zzOfNat_sq, hA, hB]
      unfold zzSq
      exact parallelogram_nat (a.pos - a.neg) (b.pos - b.neg)

theorem energy_cons (a : ZZ) (xs : List ZZ) :
    zzEnergy (a :: xs) = zzSq a + zzEnergy xs := rfl

theorem energy_singleton_neg (a : ZZ) :
    zzEnergy [zzNeg a] = zzEnergy [a] := by
  show zzSq (zzNeg a) + 0 = zzSq a + 0
  rw [zzSq_neg]

end VisualTaint
