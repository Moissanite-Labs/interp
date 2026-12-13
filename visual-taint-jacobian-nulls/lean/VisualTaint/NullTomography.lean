-- SPDX-License-Identifier: Apache-2.0
-- Energy invariance under sign flips (spectrum-matched nulls)
-- and permutations (patch-shuffled nulls), plus flat null energy.
import VisualTaint.ZZ

namespace VisualTaint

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

theorem energy_perm4 (a b c d : ZZ) :
    zzEnergy [a, b, c, d] = zzEnergy [b, a, d, c] := by
  show zzSq a + (zzSq b + (zzSq c + zzSq d))
    = zzSq b + (zzSq a + (zzSq d + zzSq c))
  rw [Nat.add_comm (zzSq c) (zzSq d),
    ← Nat.add_assoc (zzSq a) (zzSq b) (zzSq d + zzSq c),
    ← Nat.add_assoc (zzSq b) (zzSq a) (zzSq d + zzSq c),
    Nat.add_comm (zzSq a) (zzSq b)]

theorem energy_patch_shuffle (a b c d : ZZ) :
    zzEnergy [a, b, c, d] = zzEnergy [c, d, a, b] := by
  show zzSq a + (zzSq b + (zzSq c + zzSq d))
    = zzSq c + (zzSq d + (zzSq a + zzSq b))
  rw [← Nat.add_assoc (zzSq a) (zzSq b) (zzSq c + zzSq d),
    ← Nat.add_assoc (zzSq c) (zzSq d) (zzSq a + zzSq b),
    Nat.add_comm (zzSq a + zzSq b) (zzSq c + zzSq d)]

theorem energy_swap_pair (a b : ZZ) :
    zzEnergy [a, b] = zzEnergy [b, a] := by
  show zzSq a + (zzSq b + 0) = zzSq b + (zzSq a + 0)
  rw [Nat.add_zero, Nat.add_zero, Nat.add_comm]

theorem perFreq_pair_flip (a b : ZZ) :
    zzSq (zzNeg a) + zzSq (zzNeg b) = zzSq a + zzSq b := by
  rw [zzSq_neg, zzSq_neg]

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

theorem gray64_energy (g : Nat) :
    natEnergy (List.replicate 64 g) = 64 * (g * g) :=
  natEnergy_replicate 64 g

end VisualTaint
