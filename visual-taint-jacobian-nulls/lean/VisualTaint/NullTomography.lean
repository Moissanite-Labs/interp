-- SPDX-License-Identifier: Apache-2.0
-- Energy conservation for quotient-safe nulls:
-- selective frequency sign-mask flips, Walsh-Hadamard butterfly and
-- 4/8-point Parseval energy scaling, arbitrary-size 4-patch block
-- shuffles, list reversal, and constant flat-gray energy.
import VisualTaint.ZZ

namespace VisualTaint

def applySignMask : List Bool -> List ZZ -> List ZZ
  | [], xs => xs
  | _, [] => []
  | true :: ms, x :: xs => zzNeg x :: applySignMask ms xs
  | false :: ms, x :: xs => x :: applySignMask ms xs

def zzPairEnergy : List (ZZ × ZZ) -> Nat
  | [] => 0
  | (a, b) :: ps => (zzSq a + zzSq b) + zzPairEnergy ps

def whtPairList : List (ZZ × ZZ) -> List (ZZ × ZZ)
  | [] => []
  | (a, b) :: ps => (zzAdd a b, zzSub a b) :: whtPairList ps

def wht2 (a b : ZZ) : List ZZ := [zzAdd a b, zzSub a b]

def wht4 (a b c d : ZZ) : List ZZ :=
  wht2 (zzAdd a b) (zzAdd c d) ++ wht2 (zzSub a b) (zzSub c d)

def wht8 (a b c d e f g h : ZZ) : List ZZ :=
  wht4 (zzAdd a b) (zzAdd c d) (zzAdd e f) (zzAdd g h)
    ++ wht4 (zzSub a b) (zzSub c d) (zzSub e f) (zzSub g h)

theorem energy_append : ∀ (xs ys : List ZZ),
    zzEnergy (xs ++ ys) = zzEnergy xs + zzEnergy ys := by
  intro xs
  induction xs with
  | nil => intro ys; exact (Nat.zero_add (zzEnergy ys)).symm
  | cons x xs ih =>
    intro ys
    show zzSq x + zzEnergy (xs ++ ys) = (zzSq x + zzEnergy xs) + zzEnergy ys
    rw [ih ys, Nat.add_assoc]

theorem energy_append_comm (xs ys : List ZZ) :
    zzEnergy (xs ++ ys) = zzEnergy (ys ++ xs) := by
  rw [energy_append, energy_append, Nat.add_comm]

theorem energy_reverseAux : ∀ (xs acc : List ZZ),
    zzEnergy (List.reverseAux xs acc) = zzEnergy xs + zzEnergy acc := by
  intro xs
  induction xs with
  | nil => intro acc; exact (Nat.zero_add (zzEnergy acc)).symm
  | cons x xs ih =>
    intro acc
    show zzEnergy (List.reverseAux xs (x :: acc)) = (zzSq x + zzEnergy xs) + zzEnergy acc
    rw [ih (x :: acc)]
    show zzEnergy xs + (zzSq x + zzEnergy acc) = (zzSq x + zzEnergy xs) + zzEnergy acc
    rw [← Nat.add_assoc (zzEnergy xs) (zzSq x) (zzEnergy acc),
        Nat.add_comm (zzEnergy xs) (zzSq x)]

theorem energy_reverse (xs : List ZZ) :
    zzEnergy xs.reverse = zzEnergy xs := by
  show zzEnergy (List.reverseAux xs []) = zzEnergy xs
  rw [energy_reverseAux]
  exact Nat.add_zero (zzEnergy xs)

theorem energy_applySignMask : ∀ (mask : List Bool) (xs : List ZZ),
    zzEnergy (applySignMask mask xs) = zzEnergy xs := by
  intro mask
  induction mask with
  | nil => intro xs; rfl
  | cons m ms ih =>
    intro xs
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases m with
      | false =>
        show zzSq x + zzEnergy (applySignMask ms xs) = zzSq x + zzEnergy xs
        rw [ih xs]
      | true =>
        show zzSq (zzNeg x) + zzEnergy (applySignMask ms xs) = zzSq x + zzEnergy xs
        rw [zzSq_neg, ih xs]

theorem energy_map_neg : ∀ (xs : List ZZ),
    zzEnergy (xs.map zzNeg) = zzEnergy xs := by
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    show zzSq (zzNeg x) + zzEnergy (xs.map zzNeg) = zzSq x + zzEnergy xs
    rw [zzSq_neg, ih]

theorem energy_double_flip (xs : List ZZ) :
    zzEnergy ((xs.map zzNeg).map zzNeg) = zzEnergy xs := by
  rw [energy_map_neg, energy_map_neg]

theorem energy_patch_shuffle_blocks (p0 p1 p2 p3 : List ZZ) :
    zzEnergy (p0 ++ p1 ++ p2 ++ p3) = zzEnergy (p2 ++ p3 ++ p0 ++ p1) := by
  rw [energy_append, energy_append, energy_append,
      energy_append, energy_append, energy_append]
  rw [Nat.add_assoc (zzEnergy p0 + zzEnergy p1) (zzEnergy p2) (zzEnergy p3),
      Nat.add_assoc (zzEnergy p2 + zzEnergy p3) (zzEnergy p0) (zzEnergy p1)]
  exact Nat.add_comm (zzEnergy p0 + zzEnergy p1) (zzEnergy p2 + zzEnergy p3)

theorem energy_perm4_blocks (p0 p1 p2 p3 : List ZZ) :
    zzEnergy (p0 ++ p1 ++ p2 ++ p3) = zzEnergy (p1 ++ p0 ++ p3 ++ p2) := by
  rw [energy_append, energy_append, energy_append,
      energy_append, energy_append, energy_append]
  rw [Nat.add_assoc (zzEnergy p0 + zzEnergy p1) (zzEnergy p2) (zzEnergy p3),
      Nat.add_assoc (zzEnergy p1 + zzEnergy p0) (zzEnergy p3) (zzEnergy p2),
      Nat.add_comm (zzEnergy p0) (zzEnergy p1),
      Nat.add_comm (zzEnergy p2) (zzEnergy p3)]

theorem energy_perm4 (a b c d : ZZ) :
    zzEnergy [a, b, c, d] = zzEnergy [b, a, d, c] :=
  energy_perm4_blocks [a] [b] [c] [d]

theorem energy_patch_shuffle (a b c d : ZZ) :
    zzEnergy [a, b, c, d] = zzEnergy [c, d, a, b] :=
  energy_patch_shuffle_blocks [a] [b] [c] [d]

theorem energy_swap_pair (a b : ZZ) :
    zzEnergy [a, b] = zzEnergy [b, a] := by
  show zzSq a + (zzSq b + 0) = zzSq b + (zzSq a + 0)
  rw [Nat.add_zero, Nat.add_zero, Nat.add_comm]

theorem perFreq_pair_flip (a b : ZZ) :
    zzSq (zzNeg a) + zzSq (zzNeg b) = zzSq a + zzSq b := by
  rw [zzSq_neg, zzSq_neg]

-- Walsh-Hadamard Parseval energy scaling over ZZ

theorem wht_butterfly_energy (a b : ZZ) :
    zzSq (zzAdd a b) + zzSq (zzSub a b) = 2 * (zzSq a + zzSq b) :=
  zzSq_add_sub_parallelogram a b

theorem energy_whtPairList : ∀ (ps : List (ZZ × ZZ)),
    zzPairEnergy (whtPairList ps) = 2 * zzPairEnergy ps := by
  intro ps
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | mk a b =>
      show (zzSq (zzAdd a b) + zzSq (zzSub a b)) + zzPairEnergy (whtPairList ps)
        = 2 * ((zzSq a + zzSq b) + zzPairEnergy ps)
      rw [wht_butterfly_energy, ih, ← Nat.mul_add]

theorem energy_wht2 (a b : ZZ) :
    zzEnergy (wht2 a b) = 2 * (zzSq a + zzSq b) := by
  unfold wht2
  show zzSq (zzAdd a b) + (zzSq (zzSub a b) + 0) = 2 * (zzSq a + zzSq b)
  rw [Nat.add_zero]
  exact wht_butterfly_energy a b

theorem energy_wht4 (a b c d : ZZ) :
    zzEnergy (wht4 a b c d) = 4 * zzEnergy [a, b, c, d] := by
  unfold wht4
  rw [energy_append, energy_wht2, energy_wht2, ← Nat.mul_add]
  have hr : (zzSq (zzAdd a b) + zzSq (zzAdd c d))
      + (zzSq (zzSub a b) + zzSq (zzSub c d))
      = (zzSq (zzAdd a b) + zzSq (zzSub a b))
        + (zzSq (zzAdd c d) + zzSq (zzSub c d)) :=
    add_four_swap _ _ _ _
  rw [hr, wht_butterfly_energy a b, wht_butterfly_energy c d,
      ← Nat.mul_add 2, mul_assoc_own]
  show 4 * ((zzSq a + zzSq b) + (zzSq c + zzSq d))
    = 4 * (zzSq a + (zzSq b + (zzSq c + (zzSq d + 0))))
  rw [Nat.add_zero, Nat.add_assoc (zzSq a) (zzSq b) (zzSq c + zzSq d)]

theorem energy_wht8 (a b c d e f g h : ZZ) :
    zzEnergy (wht8 a b c d e f g h) = 8 * zzEnergy [a, b, c, d, e, f, g, h] := by
  unfold wht8
  rw [energy_append, energy_wht4, energy_wht4, ← Nat.mul_add]
  show 4 * ((zzSq (zzAdd a b) + (zzSq (zzAdd c d) + (zzSq (zzAdd e f) + (zzSq (zzAdd g h) + 0))))
      + (zzSq (zzSub a b) + (zzSq (zzSub c d) + (zzSq (zzSub e f) + (zzSq (zzSub g h) + 0)))))
    = 8 * (zzSq a + (zzSq b + (zzSq c + (zzSq d + (zzSq e + (zzSq f + (zzSq g + (zzSq h + 0))))))))
  rw [Nat.add_zero, Nat.add_zero, Nat.add_zero]
  have hstep :
      (zzSq (zzAdd a b) + (zzSq (zzAdd c d) + (zzSq (zzAdd e f) + zzSq (zzAdd g h))))
        + (zzSq (zzSub a b) + (zzSq (zzSub c d) + (zzSq (zzSub e f) + zzSq (zzSub g h))))
      = 2 * (zzSq a + (zzSq b + (zzSq c + (zzSq d + (zzSq e + (zzSq f + (zzSq g + zzSq h))))))) := by
    calc (zzSq (zzAdd a b) + (zzSq (zzAdd c d) + (zzSq (zzAdd e f) + zzSq (zzAdd g h))))
          + (zzSq (zzSub a b) + (zzSq (zzSub c d) + (zzSq (zzSub e f) + zzSq (zzSub g h))))
        = (zzSq (zzAdd a b) + zzSq (zzSub a b))
          + ((zzSq (zzAdd c d) + (zzSq (zzAdd e f) + zzSq (zzAdd g h)))
            + (zzSq (zzSub c d) + (zzSq (zzSub e f) + zzSq (zzSub g h)))) :=
            add_four_swap _ _ _ _
      _ = (zzSq (zzAdd a b) + zzSq (zzSub a b))
          + ((zzSq (zzAdd c d) + zzSq (zzSub c d))
            + ((zzSq (zzAdd e f) + zzSq (zzAdd g h))
              + (zzSq (zzSub e f) + zzSq (zzSub g h)))) :=
            congrArg (fun t => (zzSq (zzAdd a b) + zzSq (zzSub a b)) + t)
              (add_four_swap _ _ _ _)
      _ = (zzSq (zzAdd a b) + zzSq (zzSub a b))
          + ((zzSq (zzAdd c d) + zzSq (zzSub c d))
            + ((zzSq (zzAdd e f) + zzSq (zzSub e f))
              + (zzSq (zzAdd g h) + zzSq (zzSub g h)))) :=
            congrArg (fun t => (zzSq (zzAdd a b) + zzSq (zzSub a b))
              + ((zzSq (zzAdd c d) + zzSq (zzSub c d)) + t))
              (add_four_swap _ _ _ _)
      _ = 2 * (zzSq a + zzSq b)
          + (2 * (zzSq c + zzSq d)
            + (2 * (zzSq e + zzSq f) + 2 * (zzSq g + zzSq h))) := by
            rw [wht_butterfly_energy a b, wht_butterfly_energy c d,
                wht_butterfly_energy e f, wht_butterfly_energy g h]
      _ = 2 * ((zzSq a + zzSq b)
          + ((zzSq c + zzSq d) + ((zzSq e + zzSq f) + (zzSq g + zzSq h)))) := by
            rw [← Nat.mul_add 2, ← Nat.mul_add 2, ← Nat.mul_add 2]
      _ = 2 * (zzSq a + (zzSq b + (zzSq c + (zzSq d + (zzSq e + (zzSq f + (zzSq g + zzSq h))))))) := by
            apply congrArg (fun t => 2 * t)
            rw [Nat.add_assoc (zzSq a) (zzSq b),
                Nat.add_assoc (zzSq c) (zzSq d),
                Nat.add_assoc (zzSq e) (zzSq f)]
  rw [hstep, mul_assoc_own]

def wht8Rows : List (ZZ × ZZ × ZZ × ZZ × ZZ × ZZ × ZZ × ZZ) -> List ZZ
  | [] => []
  | (a, b, c, d, e, f, g, h) :: rs => wht8 a b c d e f g h ++ wht8Rows rs

def flatRows8 : List (ZZ × ZZ × ZZ × ZZ × ZZ × ZZ × ZZ × ZZ) -> List ZZ
  | [] => []
  | (a, b, c, d, e, f, g, h) :: rs => [a, b, c, d, e, f, g, h] ++ flatRows8 rs

theorem energy_wht8Rows :
    ∀ (rs : List (ZZ × ZZ × ZZ × ZZ × ZZ × ZZ × ZZ × ZZ)),
      zzEnergy (wht8Rows rs) = 8 * zzEnergy (flatRows8 rs) := by
  intro rs
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases r with
    | mk a r1 =>
      cases r1 with
      | mk b r2 =>
        cases r2 with
        | mk c r3 =>
          cases r3 with
          | mk d r4 =>
            cases r4 with
            | mk e r5 =>
              cases r5 with
              | mk f r6 =>
                cases r6 with
                | mk g h =>
                  show zzEnergy (wht8 a b c d e f g h ++ wht8Rows rs)
                    = 8 * zzEnergy ([a, b, c, d, e, f, g, h] ++ flatRows8 rs)
                  rw [energy_append, energy_append, energy_wht8, ih, Nat.mul_add]

theorem energy_wht8_two_stage
    (rs cs : List (ZZ × ZZ × ZZ × ZZ × ZZ × ZZ × ZZ × ZZ))
    (h_trans : zzEnergy (flatRows8 cs) = zzEnergy (wht8Rows rs)) :
    zzEnergy (wht8Rows cs) = 64 * zzEnergy (flatRows8 rs) := by
  rw [energy_wht8Rows, h_trans, energy_wht8Rows, mul_assoc_own]

def natEnergy : List Nat -> Nat
  | [] => 0
  | x :: xs => x * x + natEnergy xs

theorem natEnergy_perm4 (a b c d : Nat) :
    natEnergy [a, b, c, d] = natEnergy [b, a, d, c] := by
  show a * a + (b * b + (c * c + d * d)) = b * b + (a * a + (d * d + c * c))
  rw [Nat.add_comm (c * c) (d * d),
    ← Nat.add_assoc (a * a) (b * b) (d * d + c * c),
    ← Nat.add_assoc (b * b) (a * a) (d * d + c * c),
    Nat.add_comm (a * a) (b * b)]

theorem natEnergy_replicate : ∀ (n g : Nat),
    natEnergy (List.replicate n g) = n * (g * g) := by
  intro n
  induction n with
  | zero =>
    intro g
    exact Eq.trans (Eq.refl _) (Nat.zero_mul (g * g)).symm
  | succ n ih =>
    intro g
    show g * g + natEnergy (List.replicate n g) = (n + 1) * (g * g)
    rw [ih, Nat.succ_mul, Nat.add_comm (g * g) (n * (g * g))]

end VisualTaint
