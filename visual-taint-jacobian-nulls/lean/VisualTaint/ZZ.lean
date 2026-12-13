-- SPDX-License-Identifier: Apache-2.0
-- Signed integers as sign-magnitude component pairs over Nat.
-- Value of (pos, neg) is pos - neg; equality is cross-multiplication
-- of components, so every proof below is a Nat equality proof.

namespace VisualTaint

structure ZZ where
  pos : Nat
  neg : Nat

def zzOfNat (n : Nat) : ZZ := ⟨n, 0⟩

def zzOfNeg (n : Nat) : ZZ := ⟨0, n⟩

def zzNeg (a : ZZ) : ZZ := ⟨a.neg, a.pos⟩

def zzAdd (a b : ZZ) : ZZ := ⟨a.pos + b.pos, a.neg + b.neg⟩

def zzEqv (a b : ZZ) : Prop := a.pos + b.neg = b.pos + a.neg

def zzSq (a : ZZ) : Nat :=
  (a.pos - a.neg) * (a.pos - a.neg) + (a.neg - a.pos) * (a.neg - a.pos)

def zzEnergy : List ZZ -> Nat
  | [] => 0
  | a :: xs => zzSq a + zzEnergy xs

theorem zzNeg_neg (a : ZZ) : zzNeg (zzNeg a) = a := by
  cases a with
  | mk p n => rfl

theorem zzSq_neg (a : ZZ) : zzSq (zzNeg a) = zzSq a := by
  cases a with
  | mk p n =>
    show (n - p) * (n - p) + (p - n) * (p - n)
      = (p - n) * (p - n) + (n - p) * (n - p)
    exact Nat.add_comm _ _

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

theorem energy_nil : zzEnergy [] = 0 := rfl

theorem energy_cons (a : ZZ) (xs : List ZZ) :
    zzEnergy (a :: xs) = zzSq a + zzEnergy xs := rfl

theorem energy_singleton_neg (a : ZZ) :
    zzEnergy [zzNeg a] = zzEnergy [a] := by
  show zzSq (zzNeg a) + 0 = zzSq a + 0
  rw [zzSq_neg]

theorem zzSq_zero : zzSq ⟨0, 0⟩ = 0 := rfl

end VisualTaint
