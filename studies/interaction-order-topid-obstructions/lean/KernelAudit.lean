import Lean
import TopIdObstructions
import Check
/-
Kernel environment audit. This file is a metaprogram that imports `Lean`. It is not part of the proof
library, which imports only `Init` and uses no choice axiom.

It checks, in order:
1. the exact list of library modules, their imports, and the number of constants in each;
2. every library constant: no axiom, no opaque, no unsafe or partial user code, axioms within
   propext and Quot.sound;
3. the exact list of authored theorems, and that every other constant is generated from an authored name;
4. every definition, structure and inductive type against an independent copy written out below, term by
   term, with binder infos, universe parameters, hints, constructor names, constructor types, field counts,
   projections and recursors, following all package-owned dependencies whatever their namespace;
5. the statement and the exact axiom set of each headline theorem;
6. every instance the library registers, with its priority and argument order, both in the module data and
   in the state after import;
7. the `#print axioms` lines of Check.lean, name by name and in order.
-/

/-! ## Expected copies -/
-- hypothesis names are kept for reading, so the unused-name linter is off for the copies
set_option linter.unusedVariables false

-- expected copy: module Cube
namespace I2Expected
@[reducible] def Cube : Nat → Type
  | 0 => Unit
  | n+1 => Bool × Cube n
def Low : (m r : Nat) → (Cube m → Int) → Prop
  | _, 0, f => ∀ x, f x = 0
  | 0, _+1, _ => True
  | m+1, r+1, f => Low m (r+1) (fun x => f (false, x)) ∧
                   Low m r (fun x => f (true, x) - f (false, x))
def V : (m : Nat) → (Cube m → Int) → Nat
  | 0, f => if 0 < f () then 1 else 0
  | m+1, f => V m (fun x => f (false, x)) + V m (fun x => - f (true, x))
def alt : (m : Nat) → (Cube m → Int) → Int
  | 0, f => f ()
  | m+1, f => alt m (fun x => f (false, x)) - alt m (fun x => f (true, x))
def cz : (m : Nat) → Cube m
  | 0 => ()
  | m+1 => (false, cz m)
def co : (n : Nat) → Nat → Cube n → Bool
  | 0, _, _ => false
  | _+1, 0, u => u.1
  | n+1, t+1, u => co n t u.2
end I2Expected

-- expected copy: module Arrays
namespace I2Expected
section Arrays
variable {ι : Type}
abbrev Arr (ι : Type) := List (Int × (ι → Bool))
def sm (L : Arr ι) : Int := (L.map (fun a => a.1)).sum
def side (i : ι) (b : Bool) (L : Arr ι) : Arr ι := L.filter (fun a => a.2 i == b)
def pos (L : Arr ι) : Nat := (L.filter (fun a => decide (0 < a.1))).length
def Ann : Nat → Arr ι → Prop
  | 0, L => sm L = 0
  | k+1, L => sm L = 0 ∧ ∀ i b, Ann k (side i b L)
def Good (L : Arr ι) : Prop :=
  (∀ a ∈ L, a.1 ≠ 0) ∧ L.Pairwise (fun a b => ∃ i, a.2 i ≠ b.2 i)
theorem Sig_one_sided :
    ( ∀ k (L : Arr ι), Good L → L ≠ [] → Ann k L → 2^k ≤ pos L) → True := fun _ => trivial
def nx (q : Nat → ι) : Nat → ι := fun t => q (t+1)
def fib : (n : Nat) → (Nat → ι) → Cube n → Arr ι → Arr ι
  | 0, _, _, L => L
  | n+1, q, u, L => fib n (nx q) u.2 (side (q 0) u.1 L)
def chi : (n : Nat) → Cube n → Int
  | 0, _ => 1
  | n+1, u => if u.1 then - chi n u.2 else chi n u.2
def tw (n : Nat) (q : Nat → ι) (L : Arr ι) (u : Cube n) : Int := chi n u * sm (fib n q u L)
theorem Sig_pivots :
    ( ∀ j (L : Arr ι), Good L → L ≠ [] → Ann j L →
    2^(j+1) ≤ pos L ∨ ∃ q : Nat → ι, ∃ u, tw (j+1) q L u ≠ 0) → True := fun _ => trivial
def ind (x : Int) : Nat := if 0 < x then 1 else 0
end Arrays
section Fidelity
variable {ι : Type}
def ones : List ι → Arr ι → Arr ι
  | [], L => L
  | i :: S, L => ones S (side i true L)
theorem Sig_ann_iff_monomials :
    ( ∀ k (L : Arr ι),
    Ann k L ↔ ∀ S : List ι, S.length ≤ k → sm (ones S L) = 0) → True := fun _ => trivial
end Fidelity
end I2Expected

-- expected copy: module FirstGap
namespace I2Expected
section Gap
variable {ι : Type}
theorem Sig_gap :
    (∀ (j : Nat) (L : Arr ι) (G : Good L) (ne : L ≠ []) (A : Ann (j+2) L)
    (small : pos L < 5 * 2^j),
    ∃ q : Nat → ι, ∃ c : Int, c ≠ 0 ∧
      (∀ u : Cube (j+3), ∃ x, fib (j+3) q u L = [(chi (j+3) u * c, x)]) ∧
      (∀ y, (∃ s, ∀ a ∈ L, a.2 y = s) ∨
        ∃ t, t < j+3 ∧ ∃ s : Bool, ∀ a ∈ L, (a.2 y = true ↔ a.2 (q t) = s))) → True := fun _ => trivial
end Gap
section Consequences
variable {ι : Type}
theorem Sig_gap_shape :
    (∀ (j : Nat) (L : Arr ι) (G : Good L) (ne : L ≠ []) (A : Ann (j+2) L)
    (small : pos L < 5 * 2^j),
    L.length = 2^(j+3) ∧ ∃ c : Int, c ≠ 0 ∧ ∀ a ∈ L, a.1 = c ∨ a.1 = -c) → True := fun _ => trivial
end Consequences
def set1 (i : Nat) (b : Bool) (x : Nat → Bool) : Nat → Bool := fun t => if t = i then b else x t
def lft (i : Nat) (b : Bool) (e : Int) (L : Arr Nat) : Arr Nat :=
  L.map (fun a => (e * a.1, set1 i b a.2))
def dbl (i : Nat) (L : Arr Nat) : Arr Nat := lft i true 1 L ++ lft i false (-1) L
def neg (L : Arr Nat) : Nat := (L.filter (fun a => decide (a.1 < 0))).length
def bits (n : Nat) : Nat → Bool := fun i => n.testBit i
def base : Arr Nat :=
  [(1, bits 1), (1, bits 2), (1, bits 4), (1, bits 8), (2, bits 15),
   (-2, bits 0), (-1, bits 7), (-1, bits 11), (-1, bits 13), (-1, bits 14)]
def wit : Nat → Arr Nat
  | 0 => base
  | j+1 => dbl (j+4) (wit j)
def Apart (n : Nat) (L : Arr Nat) : Prop :=
  (∀ a ∈ L, a.1 ≠ 0) ∧ L.Pairwise (fun a b => ∃ i, i < n ∧ a.2 i ≠ b.2 i)
theorem Sig_sharp :
    ( ∀ j, Apart (j+4) (wit j) ∧ Ann (j+2) (wit j) ∧
    pos (wit j) = 5 * 2^j ∧ neg (wit j) = 5 * 2^j) → True := fun _ => trivial
theorem Sig_sharp_good :
    (∀ (j), Good (wit j)) → True := fun _ => trivial
end I2Expected

-- expected copy: module Affine
namespace I2Expected
def af : (n : Nat) → List Int → Int → Cube n → Int
  | 0, _, a0, _ => a0
  | n+1, as, a0, u => af n as.tail (a0 + if u.1 then as.headD 0 else 0) u.2
def VL : Bool → Int → List Int → Nat
  | s, a0, [] => ind (if s then -a0 else a0)
  | s, a0, a :: as => VL s a0 as + VL (!s) (a0 + a) as
def NZ : Int → List Int → Nat
  | a0, [] => if a0 = 0 then 0 else 1
  | a0, a :: as => NZ a0 as + NZ (a0 + a) as
def act (as : List Int) : List Int := as.filter (fun a => decide (a ≠ 0))
theorem Sig_NZ_active :
    ( ∀ j a0 (as : List Int), (∀ a ∈ as, a ≠ 0) → as.length = j + 5 →
    22 * 2^j ≤ NZ a0 as) → True := fun _ => trivial
def lit (n t : Nat) (s : Bool) (u : Cube n) : Int := if co n t u = s then 1 else 0
def evs (n : Nat) : List (Nat × Int) → Cube n → Int
  | [], _ => 0
  | p :: ts, u => p.2 * lit n p.1 true u + evs n ts u
def Flat (n : Nat) (c : Int) (A : Cube n → Int) : Prop := ∀ u, A u = 0 ∨ A u = c
def Exc2 (n : Nat) (c : Int) (A : Cube n → Int) : Prop :=
  ∃ t1 t2 s1 s2, t1 < n ∧ t2 < n ∧ t1 ≠ t2 ∧ ∀ u, A u = c * (lit n t1 s1 u + lit n t2 s2 u)
def Exc3 (n : Nat) (c : Int) (A : Cube n → Int) : Prop :=
  ∃ t1 t2 t3 s1 s2 s3, t1 < n ∧ t2 < n ∧ t3 < n ∧ t1 ≠ t2 ∧ t1 ≠ t3 ∧ t2 ≠ t3 ∧
    ∀ u, A u = c * (lit n t1 s1 u + lit n t2 s2 u + lit n t3 s3 u - 1)
theorem Sig_shape :
    (∀ (j : Nat) (c : Int) (hc : c ≠ 0) (A : Cube (j+5) → Int) (H : Low (j+5) 2 A)
    (small : V (j+5) A + V (j+5) (fun u => c - A u) < 22 * 2^j),
    Flat (j+5) c A ∨ ((Exc2 (j+5) c A ∨ Exc2 (j+5) c (fun u => c - A u) ∨ Exc3 (j+5) c A) ∧
      V (j+5) A + V (j+5) (fun u => c - A u) = 20 * 2^j ∧
      V (j+5) (fun u => - A u) + V (j+5) (fun u => - (c - A u))
        = V (j+5) A + V (j+5) (fun u => c - A u))) → True := fun _ => trivial
end I2Expected

-- expected copy: module Events
namespace I2Expected
def upd : (n t : Nat) → Bool → Cube n → Cube n
  | 0, _, _, u => u
  | _+1, 0, b, u => (b, u.2)
  | n+1, t+1, b, u => (u.1, upd n t b u.2)
def cp : (n : Nat) → Cube n → Cube n
  | 0, u => u
  | n+1, u => (!u.1, cp n u.2)
def tot : (n : Nat) → (Cube n → Nat) → Nat
  | 0, F => F ()
  | n+1, F => tot n (fun u => F (false, u)) + tot n (fun u => F (true, u))
def Exc (n : Nat) (c : Int) (A : Cube n → Int) : Prop :=
  Exc2 n c A ∨ Exc2 n c (fun u => c - A u) ∨ Exc3 n c A
def cost (c a : Int) : Int := c * (a * (c - a))
def Cost (n : Nat) (c : Int) (P : Cube n → Nat) (A : Cube n → Int) : Prop :=
  ∀ u, ind (chi n u * c) + ind (chi n u * cost c (A u)) ≤ P u
end I2Expected

-- expected copy: module SecondGap
namespace I2Expected
section Second
variable {ι : Type}
def Coords (n : Nat) (q : Nat → ι) (L : Arr ι) : Prop :=
  ∀ y, (∃ s, ∀ a ∈ L, a.2 y = s) ∨ ∃ t, t < n ∧ ∃ s : Bool, ∀ a ∈ L, (a.2 y = true ↔ a.2 (q t) = s)
def Form (n : Nat) (q : Nat → ι) (L : Arr ι) (g : Cube n → Int) : Prop :=
  (∀ u, (g u = 0 ∧ fib n q u L = []) ∨ (g u ≠ 0 ∧ ∃ x, fib n q u L = [(chi n u * g u, x)])) ∧ Coords n q L
structure Small (j : Nat) (q : Nat → ι) (c : Int) (L : Arr ι) : Prop where
  good : Good L
  ann : Ann (j+4) L
  small : pos L < 22 * 2^j
  ne : c ≠ 0
  mar : ∀ u, tw (j+5) q L u = c
namespace Small
variable {j : Nat} {q : Nat → ι} {c : Int} {L : Arr ι}
end Small
def Row1 (k : Nat) (L : Arr ι) : Prop := ∃ q c, c ≠ 0 ∧ Form (k+1) q L (fun _ => c)
def Row2 (k : Nat) (L : Arr ι) : Prop := ∃ q c, c ≠ 0 ∧ ∃ t1 t2 t3 s1 s2 s3,
  t1 < k+2 ∧ t2 < k+2 ∧ t3 < k+2 ∧ t1 ≠ t2 ∧ t1 ≠ t3 ∧ t2 ≠ t3 ∧
  Form (k+2) q L (fun u => c * (lit (k+2) t1 s1 u + lit (k+2) t2 s2 u + lit (k+2) t3 s3 u - 1))
def Row3 (k : Nat) (L : Arr ι) : Prop := ∃ q c, c ≠ 0 ∧ ∃ t1 t2 t3 t4 s1 s2 s3 s4,
  t1 < k+2 ∧ t2 < k+2 ∧ t3 < k+2 ∧ t4 < k+2 ∧ t1 ≠ t2 ∧ t1 ≠ t3 ∧ t1 ≠ t4 ∧ t2 ≠ t3 ∧ t2 ≠ t4 ∧ t3 ≠ t4 ∧
  Form (k+2) q L (fun u => c * (lit (k+2) t1 s1 u + lit (k+2) t2 s2 u + lit (k+2) t3 s3 u + lit (k+2) t4 s4 u - 2))
def ext (y : ι) (q : Nat → ι) : Nat → ι
  | 0 => y
  | t+1 => q t
def negs (L : Arr ι) : Nat := (L.filter (fun a => decide (a.1 < 0))).length
theorem Sig_second_gap :
    (∀ (j : Nat) (L : Arr ι) (G : Good L) (ne : L ≠ []) (A : Ann (j+4) L)
    (small : pos L < 11 * 2^(j+1)),
    (Row1 (j+4) L ∧ pos L = 2^(j+4) ∧ negs L = 2^(j+4)) ∨
    ((Row2 (j+4) L ∨ Row3 (j+4) L) ∧ pos L = 5 * 2^(j+2) ∧ negs L = 5 * 2^(j+2))) → True := fun _ => trivial
end Second
end I2Expected

-- expected copy: module Circuits
namespace I2Expected
section Pairing
variable {ι : Type}
def dot (L : Arr ι) (f : (ι → Bool) → Int) : Int := (L.map (fun a => a.1 * f a.2)).sum
def mon : List ι → (ι → Bool) → Int
  | [], _ => 1
  | i :: S, x => (if x i then 1 else 0) * mon S x
end Pairing
section Converse
variable {ι : Type}
theorem Sig_row1_ann :
    (∀ {k} {L : Arr ι} (R : Row1 k L), Ann k L) → True := fun _ => trivial
theorem Sig_row2_ann :
    (∀ {k} {L : Arr ι} (R : Row2 k L), Ann k L) → True := fun _ => trivial
theorem Sig_row3_ann :
    (∀ {k} {L : Arr ι} (R : Row3 k L), Ann k L) → True := fun _ => trivial
end Converse
def sl (n : Nat) (f : Cube n → Int) (p : Nat × Bool) : Int :=
  f (upd n p.1 p.2 (cz n)) - f (upd n p.1 (!p.2) (cz n))
def setT (n : Nat) : List (Nat × Bool) → List Bool → Cube n → Cube n
  | p :: T, x :: xs, v => upd n p.1 (if x then p.2 else !p.2) (setT n T xs v)
  | _, _, v => v
def sumlit (n : Nat) : List (Nat × Bool) → Cube n → Int
  | [], _ => 0
  | p :: T, u => lit n p.1 p.2 u + sumlit n T u
def dev (n : Nat) (f : Cube n → Int) : List (Nat × Bool) → List Bool → Cube n → Int
  | p :: T, x :: xs, v => ((if x then 1 else 0) - lit n p.1 p.2 v) * sl n f p + dev n f T xs v
  | _, _, _ => 0
def cnt1 : List Bool → Int
  | [] => 0
  | x :: xs => (if x then 1 else 0) + cnt1 xs
def Rigid (n r : Nat) (g : Cube n → Int) : Prop :=
  ∀ f, Low n r f → (∀ u, g u = 0 → f u = 0) → ∃ c β : Int, c ≠ 0 ∧ ∀ u, c * f u = β * g u
theorem Sig_rigid_const :
    (∀ (n) (c : Int) (hc : c ≠ 0), Rigid n 1 (fun _ => c)) → True := fun _ => trivial
theorem Sig_rigid3 :
    (∀ (n) (c : Int) (hc : c ≠ 0) (p1 p2 p3 : Nat × Bool) (pw : [p1, p2, p3].Pairwise (fun p r => p.1 ≠ r.1))
    (lt : ∀ p ∈ [p1, p2, p3], p.1 < n), Rigid n 2 (fun u => c * (sumlit n [p1, p2, p3] u - 1))) → True := fun _ => trivial
theorem Sig_rigid4 :
    (∀ (n) (c : Int) (hc : c ≠ 0) (p1 p2 p3 p4 : Nat × Bool)
    (pw : [p1, p2, p3, p4].Pairwise (fun p r => p.1 ≠ r.1)) (lt : ∀ p ∈ [p1, p2, p3, p4], p.1 < n),
    Rigid n 2 (fun u => c * (sumlit n [p1, p2, p3, p4] u - 2))) → True := fun _ => trivial
theorem Sig_rigid5 :
    (∀ (n) (c : Int) (hc : c ≠ 0) (p1 p2 p3 p4 p5 : Nat × Bool)
    (pw : [p1, p2, p3, p4, p5].Pairwise (fun p r => p.1 ≠ r.1)) (lt : ∀ p ∈ [p1, p2, p3, p4, p5], p.1 < n),
    Rigid n 2 (fun u => c * (sumlit n [p1, p2, p3, p4, p5] u - 2))) → True := fun _ => trivial
end I2Expected

-- expected copy: module Explicit
namespace I2Expected
def pt (n : Nat) (u : Cube n) : Nat → Bool := fun t => co n t u
def allc : (n : Nat) → List (Cube n)
  | 0 => [()]
  | n+1 => (allc n).map (fun u => (false, u)) ++ (allc n).map (fun u => (true, u))
def supp {ι : Type} (L : Arr ι) : Arr ι := L.filter (fun a => decide (a.1 ≠ 0))
def cubeArr (n : Nat) (g : Cube n → Int) : Arr Nat :=
  supp ((allc n).map (fun u => (chi n u * g u, pt n u)))
def layer (a z : Nat) (t : Int) : Cube (a+z) → Int := af (a+z) (List.replicate a 1 ++ List.replicate z 0) (-t)
theorem Sig_endpoint :
    (∀ (j : Nat),
    Good (cubeArr (5+(j+1)) (layer 5 (j+1) 2)) ∧ Ann (j+4) (cubeArr (5+(j+1)) (layer 5 (j+1) 2)) ∧
    pos (cubeArr (5+(j+1)) (layer 5 (j+1) 2)) = 11 * 2^(j+1) ∧
    negs (cubeArr (5+(j+1)) (layer 5 (j+1) 2)) = 11 * 2^(j+1)) → True := fun _ => trivial
theorem Sig_circuits_exist :
    (∀ (j : Nat),
    (Ann (j+4) (cubeArr (j+5) (fun _ => 1)) ∧ pos (cubeArr (j+5) (fun _ => 1)) = 2^(j+4)) ∧
    (Ann (j+4) (cubeArr (3+(j+2+1)) (layer 3 (j+2+1) 1)) ∧ pos (cubeArr (3+(j+2+1)) (layer 3 (j+2+1) 1)) = 5 * 2^(j+2)) ∧
    (Ann (j+4) (cubeArr (4+(j+1+1)) (layer 4 (j+1+1) 2)) ∧ pos (cubeArr (4+(j+1+1)) (layer 4 (j+1+1) 2)) = 5 * 2^(j+2))) → True := fun _ => trivial
def full (n : Nat) (t : Int) : Cube n → Int := layer n 0 t
theorem Sig_shared_positive :
    (∀ (n) (u : Cube n),
    0 < chi n u * full n 2 u ↔ 0 < chi n u * full n 3 u) → True := fun _ => trivial
theorem Sig_shared_rays :
    (∀ (k : Nat),
    Ann k (cubeArr (k+2) (full (k+2) 2)) ∧ Ann k (cubeArr (k+2) (full (k+2) 3)) ∧
    (∃ u, full (k+2) 2 u = 0 ∧ full (k+2) 3 u ≠ 0)) → True := fun _ => trivial
theorem Sig_shared_sizes :
    (
    (pos (cubeArr 4 (full 4 2)) = 5 ∧ pos (cubeArr 4 (full 4 3)) = 5) ∧
    (pos (cubeArr 5 (full 5 2)) = 10 ∧ pos (cubeArr 5 (full 5 3)) = 10) ∧
    (pos (cubeArr 6 (full 6 2)) = 22 ∧ pos (cubeArr 6 (full 6 3)) = 22)) → True := fun _ => trivial
def one_a : Arr Nat := [(2, bits 0), (1, bits 7), (-1, bits 1), (-1, bits 2), (-1, bits 4)]
def one_b : Arr Nat := [(1, bits 0), (1, bits 7), (-1, bits 1), (-1, bits 6)]
theorem Sig_order_one_break :
    (
    Ann 1 one_a ∧ Ann 1 one_b ∧ pos one_a = 2 ∧ pos one_b = 2 ∧
    (∀ x, (∃ w, 0 < w ∧ (w, x) ∈ one_a) ↔ (∃ w, 0 < w ∧ (w, x) ∈ one_b)) ∧
    (∃ a ∈ one_a, a.1 ≠ 0 ∧ ∀ b ∈ one_b, ∃ i, a.2 i ≠ b.2 i)) → True := fun _ => trivial
end I2Expected

-- expected copy: module Rays
namespace I2Expected
section Rays
variable {ι : Type}
def cap (k : Nat) : Nat := if k < 4 then 5 * 2^(k-2) else 11 * 2^(k-3)
def Listed (k : Nat) (L : Arr ι) : Prop := Row1 k L ∨ (4 ≤ k ∧ (Row2 k L ∨ Row3 k L))
theorem Sig_classify :
    (∀ (k : Nat) (hk : 2 ≤ k) (L : Arr ι) (G : Good L) (ne : L ≠ []) (A : Ann k L)
    (small : pos L < cap k), Listed k L) → True := fun _ => trivial
def Apt (P : List (ι → Bool)) : Prop := P.Pairwise (fun x y => ∃ i, x i ≠ y i)
def arrOn (P : List (ι → Bool)) (μ : (ι → Bool) → Int) : Arr ι := supp (P.map (fun x => (μ x, x)))
theorem Sig_support_circuit :
    (∀ (k : Nat) (hk : 2 ≤ k) (P : List (ι → Bool)) (H : Apt P) (M ν : (ι → Bool) → Int)
    (AM : Ann k (arrOn P M)) (ne : arrOn P M ≠ []) (small : pos (arrOn P M) < cap k)
    (Aν : Ann k (arrOn P ν)) (sub : ∀ x ∈ P, ν x ≠ 0 → M x ≠ 0),
    ∃ c β : Int, c ≠ 0 ∧ ∀ x ∈ P, c * ν x = β * M x) → True := fun _ => trivial
def Compat (P : List (ι → Bool)) (w : (ι → Bool) → Bool) (μ : (ι → Bool) → Int) : Prop :=
  ∀ x ∈ P, (w x = true → 0 ≤ μ x) ∧ (w x = false → μ x ≤ 0)
theorem Sig_single_ray :
    (∀ (k : Nat) (hk : 2 ≤ k) (P : List (ι → Bool)) (H : Apt P) (w : (ι → Bool) → Bool)
    (small : (P.filter w).length < cap k) (μ ν : (ι → Bool) → Int) (Cμ : Compat P w μ) (Cν : Compat P w ν)
    (Aμ : Ann k (arrOn P μ)) (Aν : Ann k (arrOn P ν)) (nμ : ∃ x ∈ P, μ x ≠ 0) (nν : ∃ x ∈ P, ν x ≠ 0),
    ∃ a b : Int, 0 < a ∧ 0 < b ∧ ∀ x ∈ P, a * μ x = b * ν x) → True := fun _ => trivial
def PosIn (Y : List (ι → Bool)) (L : Arr ι) : Prop := ∀ a ∈ L, 0 < a.1 → a.2 ∈ Y
theorem Sig_small_nonface :
    (∀ (k : Nat) (hk : 2 ≤ k) (Y : List (ι → Bool)) (small : Y.length < cap k),
    ((∃ L : Arr ι, Good L ∧ L ≠ [] ∧ Ann k L ∧ PosIn Y L) ↔
      ∃ L : Arr ι, Good L ∧ L ≠ [] ∧ Listed k L ∧ PosIn Y L) ∧
    ∀ L : Arr ι, Good L → L ≠ [] → Ann k L → PosIn Y L → ¬ ∀ a ∈ L, a.2 ∈ Y) → True := fun _ => trivial
abbrev Poly (ι : Type) := List (Int × List ι)
def ev (p : Poly ι) (x : ι → Bool) : Int := (p.map (fun m => m.1 * mon m.2 x)).sum
def Order (k : Nat) (p : Poly ι) : Prop := ∀ m ∈ p, m.2.length ≤ k
theorem Sig_dot_poly :
    (∀ {k} {L : Arr ι} (A : Ann k L), ∀ p : Poly ι, Order k p → dot L (ev p) = 0) → True := fun _ => trivial
theorem Sig_face_no_array :
    (∀ {k} {Y : List (ι → Bool)} {L : Arr ι} (p : Poly ι) (hp : Order k p)
    (on : ∀ x ∈ Y, ev p x = 0) (off : ∀ x, x ∉ Y → 0 < ev p x) (G : Good L) (A : Ann k L) (h : PosIn Y L),
    ∀ a ∈ L, ¬ a.2 ∉ Y) → True := fun _ => trivial
end Rays
section Categorical
variable {F A : Type} [DecidableEq A]
def enc (x : F → A) : F × A → Bool := fun c => decide (x c.1 = c.2)
abbrev CArr (F A : Type) := List (Int × (F → A))
def CAnn (k : Nat) (L : CArr F A) : Prop :=
  ∀ S : List (F × A), S.length ≤ k → ((L.filter (fun a => S.all (fun c => decide (a.2 c.1 = c.2)))).map Prod.fst).sum = 0
def encArr (L : CArr F A) : Arr (F × A) := L.map (fun a => (a.1, enc a.2))
theorem Sig_cann_iff :
    (∀ (k) (L : CArr F A), CAnn k L ↔ Ann k (encArr L)) → True := fun _ => trivial
def CGood (L : CArr F A) : Prop := (∀ a ∈ L, a.1 ≠ 0) ∧ L.Pairwise (fun a b => ∃ i, a.2 i ≠ b.2 i)
def cpos (L : CArr F A) : Nat := (L.filter (fun a => decide (0 < a.1))).length
theorem Sig_categorical :
    (∀ (k : Nat) (hk : 2 ≤ k) (L : CArr F A) (G : CGood L) (ne : L ≠ []) (O : CAnn k L)
    (small : cpos L < cap k), Listed k (encArr L)) → True := fun _ => trivial
theorem Sig_two_levels :
    (∀ (k : Nat) (hk : 2 ≤ k) (L : CArr F A) (G : CGood L) (O : CAnn k L) (small : cpos L < cap k)
    (i : F) {a b c} (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L),
    a.2 i = b.2 i ∨ a.2 i = c.2 i ∨ b.2 i = c.2 i) → True := fun _ => trivial
end Categorical
end I2Expected

-- expected copy: module Conservation
namespace I2Expected
def sumN : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => sumN n f + f n
section Cone
variable {X : Type}
structure RaySys (N : Nat) (P : List X) (w : Nat → X → Bool) (v : Nat → X → Int) : Prop where
  disj : ∀ x ∈ P, ∀ i j, i < N → j < N → w i x = true → w j x = true → i = j
  inside : ∀ x ∈ P, ∀ i, i < N → w i x = true → 0 ≤ v i x
  outside : ∀ x ∈ P, ∀ i, i < N → w i x = false → v i x ≤ 0
  mass : ∀ i, i < N → (P.map (v i)).sum = 0
structure Sol (N : Nat) (P : List X) (v : Nat → X → Int) (l : Nat → Int) : Prop where
  nn : ∀ i, i < N → 0 ≤ l i
  ray : ∀ i, i < N → 0 < l i → ∃ x ∈ P, v i x ≠ 0
  zero : ∀ x ∈ P, sumN N (fun i => l i * v i x) = 0
def Edge (P : List X) (v : Nat → X → Int) (i j : Nat) : Prop := ∃ x ∈ P, v i x < 0 ∧ 0 < v j x
def edgeB (P : List X) (v : Nat → X → Int) (i j : Nat) : Bool :=
  P.any (fun x => decide (v i x < 0) && decide (0 < v j x))
variable {N : Nat} {P : List X} {w : Nat → X → Bool} {v : Nat → X → Int}
namespace RaySys
end RaySys
namespace Sol
theorem Sig_no_leak :
    (∀ {l} (S : Sol N P v l) {i} (hi : i < N) (li : 0 < l i) {x} (hx : x ∈ P) (h : v i x < 0),
    ∃ j, j < N ∧ 0 < l j ∧ 0 < v j x) → True := fun _ => trivial
theorem Sig_closed :
    (∀ {l} (R : RaySys N P w v) (S : Sol N P v l) {i j} (hi : i < N) (hj : j < N) (li : 0 < l i)
    (e : Edge P v i j), 0 < l j) → True := fun _ => trivial
theorem Sig_restrict :
    (∀ {l} (R : RaySys N P w v) (S : Sol N P v l) (Q : Nat → Bool)
    (cl : ∀ i j, i < N → j < N → Q i = true → 0 < l i → Edge P v i j → Q j = true),
    Sol N P v (fun i => if Q i then l i else 0)) → True := fun _ => trivial
theorem Sig_no_inflow :
    (∀ {l} (R : RaySys N P w v) (S : Sol N P v l) (Q : Nat → Bool)
    (cl : ∀ i j, i < N → j < N → Q i = true → 0 < l i → Edge P v i j → Q j = true)
    {i j} (hi : i < N) (hj : j < N) (li : 0 < l i) (e : Edge P v i j) (qj : Q j = true), Q i = true) → True := fun _ => trivial
end Sol
inductive Reach (N : Nat) (E : Nat → Nat → Prop) (i : Nat) : Nat → Prop
  | refl : Reach N E i i
  | step {j m} : Reach N E i j → j < N → m < N → E j m → Reach N E i m
def unmarked (Q : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => unmarked Q n + if Q n then 0 else 1
def Closed (N : Nat) (P : List X) (v : Nat → X → Int) (Q : Nat → Bool) : Prop :=
  ∀ i j, i < N → j < N → Q i = true → Edge P v i j → Q j = true
structure Comp (N : Nat) (P : List X) (v : Nat → X → Int) (Q : Nat → Bool) : Prop where
  closed : Closed N P v Q
  strong : ∀ i j, i < N → j < N → Q i = true → Q j = true → Reach N (Edge P v) i j
  some : ∃ i, i < N ∧ Q i = true
  sol : ∃ l, Sol N P v l ∧ ∀ i, i < N → (0 < l i ↔ Q i = true)
theorem Sig_component :
    (∀ {l} (R : RaySys N P w v) (S : Sol N P v l) {i} (hi : i < N) (li : 0 < l i),
    ∃ Q, Comp N P v Q ∧ Q i = true ∧ ∀ m, m < N → Q m = true → 0 < l m) → True := fun _ => trivial
theorem Sig_complement :
    (∀ {l} (R : RaySys N P w v) (S : Sol N P v l) {Q} (C : Comp N P v Q),
    Sol N P v (fun i => if Q i then 0 else l i)) → True := fun _ => trivial
theorem Sig_comp_eq :
    (∀ {Q Q'} (C : Comp N P v Q) (C' : Comp N P v Q') {i} (hi : i < N) (q : Q i = true) (q' : Q' i = true),
    ∀ m, m < N → Q m = Q' m) → True := fun _ => trivial
theorem Sig_comp_unique :
    (∀ (R : RaySys N P w v) {Q} (C : Comp N P v Q) {l l'} (S : Sol N P v l) (S' : Sol N P v l')
    (h : ∀ i, i < N → (0 < l i ↔ Q i = true)) (h' : ∀ i, i < N → (0 < l' i ↔ Q i = true)),
    ∃ a b : Int, 0 < a ∧ 0 < b ∧ ∀ i, i < N → a * l i = b * l' i) → True := fun _ => trivial
theorem Sig_comp_unit :
    (∀ (R : RaySys N P w v) (unit : ∀ i, i < N → ∀ x ∈ P, v i x = -1 ∨ v i x = 0 ∨ v i x = 1)
    {Q} (C : Comp N P v Q), Sol N P v (fun i => if Q i then 1 else 0)) → True := fun _ => trivial
def core (N : Nat) (v : Nat → X → Int) (Q : Nat → Bool) (x : X) : Prop := ∃ i, i < N ∧ Q i = true ∧ 0 < v i x
def coreB (N : Nat) (v : Nat → X → Int) (Q : Nat → Bool) (x : X) : Bool :=
  (List.range N).any (fun i => Q i && decide (0 < v i x))
theorem Sig_cores_disjoint :
    (∀ (R : RaySys N P w v) {Q Q'} (C : Comp N P v Q) (C' : Comp N P v Q') {x} (hx : x ∈ P)
    (a : core N v Q x) (b : core N v Q' x), ∀ m, m < N → Q m = Q' m) → True := fun _ => trivial
theorem Sig_core_some :
    (∀ {Q} (C : Comp N P v Q), ∃ x ∈ P, core N v Q x) → True := fun _ => trivial
end Cone
end I2Expected

-- expected copy: module Repair
namespace I2Expected
section Repair
variable {ι : Type}
def wins (lab : (ι → Bool) → Nat) (i : Nat) (x : ι → Bool) : Bool := decide (lab x = i)
structure Cert (k N : Nat) (P : List (ι → Bool)) (lab : (ι → Bool) → Nat) (μ : Nat → (ι → Bool) → Int) : Prop where
  ann : ∀ i, i < N → Ann k (arrOn P (μ i))
  sign : ∀ i, i < N → Compat P (wins lab i) (μ i)
  zero : ∀ x ∈ P, sumN N (fun i => μ i x) = 0
  some : ∃ i, i < N ∧ ∃ x ∈ P, μ i x ≠ 0
def Right (N : Nat) (lab : (ι → Bool) → Nat) (s : Nat → Poly ι) (x : ι → Bool) : Prop :=
  ∀ j, j < N → j ≠ lab x → ev (s j) x < ev (s (lab x)) x
theorem Sig_cert_blocks :
    (∀ {k N P} {lab : (ι → Bool) → Nat} {μ} (C : Cert k N P lab μ) (inN : ∀ x ∈ P, lab x < N)
    (s : Nat → Poly ι) (ord : ∀ i, i < N → Order k (s i))
    (ok : ∀ x ∈ P, 0 < μ (lab x) x → Right N lab s x), False) → True := fun _ => trivial
structure Rays (k N : Nat) (P : List (ι → Bool)) (lab : (ι → Bool) → Nat) (v : Nat → (ι → Bool) → Int) : Prop where
  ann : ∀ i, i < N → Ann k (arrOn P (v i))
  sign : ∀ i, i < N → Compat P (wins lab i) (v i)
  full : ∀ i, i < N → ∀ μ, Ann k (arrOn P μ) → Compat P (wins lab i) μ → (∃ x ∈ P, μ x ≠ 0) → ∃ x ∈ P, v i x ≠ 0
theorem Sig_cert_sol :
    (∀ {k N P} (hk : 2 ≤ k) (H : Apt P) {lab : (ι → Bool) → Nat} {v μ} (V : Rays k N P lab v)
    (small : ∀ i, i < N → (P.filter (wins lab i)).length < cap k) (C : Cert k N P lab μ),
    ∃ (A : Int) (l : Nat → Int), 0 < A ∧ Sol N P v l ∧ (∀ i, i < N → ∀ x ∈ P, A * μ i x = l i * v i x) ∧
      ∃ i, i < N ∧ 0 < l i) → True := fun _ => trivial
theorem Sig_comp_cert :
    (∀ {k N P} {lab : (ι → Bool) → Nat} {v} (V : Rays k N P lab v) {Q} (C : Comp N P v Q),
    ∃ μ, Cert k N P lab μ ∧ (∀ x ∈ P, ∀ i, i < N → μ i x ≠ 0 → core N v Q x)) → True := fun _ => trivial
theorem Sig_recognition :
    (∀ {k N P} (hk : 2 ≤ k) (H : Apt P) {lab : (ι → Bool) → Nat} {v} (V : Rays k N P lab v)
    (small : ∀ i, i < N → (P.filter (wins lab i)).length < cap k),
    (∃ μ, Cert k N P lab μ) ↔ ∃ Q, Comp N P v Q) → True := fun _ => trivial
theorem Sig_core_obstructs :
    (∀ {k N P} {lab : (ι → Bool) → Nat} {v} (V : Rays k N P lab v) (inN : ∀ x ∈ P, lab x < N)
    {Q} (K : Comp N P v Q) (s : Nat → Poly ι) (ord : ∀ i, i < N → Order k (s i)),
    ¬ ∀ x ∈ P, core N v Q x → Right N lab s x) → True := fun _ => trivial
def Differ (N : Nat) (Q Q' : Nat → Bool) : Prop := ∃ m, m < N ∧ Q m ≠ Q' m
theorem Sig_errors_hit :
    (∀ {k N P} {lab : (ι → Bool) → Nat} {v} (V : Rays k N P lab v) (inN : ∀ x ∈ P, lab x < N)
    (s : Nat → Poly ι) (ord : ∀ i, i < N → Order k (s i)) (D : List (ι → Bool))
    (out : ∀ x ∈ P, x ∈ D ∨ Right N lab s x) {Q} (K : Comp N P v Q), ∃ x ∈ D, x ∈ P ∧ core N v Q x) → True := fun _ => trivial
theorem Sig_repair_lower :
    (∀ {k N P} {lab : (ι → Bool) → Nat} {v} (V : Rays k N P lab v) (inN : ∀ x ∈ P, lab x < N)
    (s : Nat → Poly ι) (ord : ∀ i, i < N → Order k (s i)) (D : List (ι → Bool)) (sub : ∀ x ∈ D, x ∈ P)
    (out : ∀ x ∈ P, x ∈ D ∨ Right N lab s x)
    (Qs : List (Nat → Bool)) (comps : ∀ Q ∈ Qs, Comp N P v Q) (dif : Qs.Pairwise (Differ N))
    (cost : (ι → Bool) → Nat) (cheap : (Nat → Bool) → Nat) (lo : ∀ Q ∈ Qs, ∀ x ∈ P, core N v Q x → cheap Q ≤ cost x),
    (Qs.map cheap).sum ≤ (D.map cost).sum) → True := fun _ => trivial
theorem Sig_repair_count :
    (∀ {k N P} {lab : (ι → Bool) → Nat} {v} (V : Rays k N P lab v) (inN : ∀ x ∈ P, lab x < N)
    (s : Nat → Poly ι) (ord : ∀ i, i < N → Order k (s i)) (D : List (ι → Bool)) (sub : ∀ x ∈ D, x ∈ P)
    (out : ∀ x ∈ P, x ∈ D ∨ Right N lab s x)
    (Qs : List (Nat → Bool)) (comps : ∀ Q ∈ Qs, Comp N P v Q) (dif : Qs.Pairwise (Differ N)),
    Qs.length ≤ D.length) → True := fun _ => trivial
theorem Sig_relabel_count :
    (∀ {k N P} {lab lab' : (ι → Bool) → Nat} {v} (V : Rays k N P lab v) (inN : ∀ x ∈ P, lab x < N)
    (s : Nat → Poly ι) (ord : ∀ i, i < N → Order k (s i)) (fits : ∀ x ∈ P, Right N lab' s x)
    (Qs : List (Nat → Bool)) (comps : ∀ Q ∈ Qs, Comp N P v Q) (dif : Qs.Pairwise (Differ N)),
    Qs.length ≤ (P.filter (fun x => decide (lab' x ≠ lab x))).length) → True := fun _ => trivial
theorem Sig_deletion :
    (∀ {k N P} (hk : 2 ≤ k) (H : Apt P) {lab : (ι → Bool) → Nat} {v} (V : Rays k N P lab v)
    (small : ∀ i, i < N → (P.filter (wins lab i)).length < cap k) (d : (ι → Bool) → Bool),
    (¬ ∃ μ, Cert k N (P.filter (fun x => !d x)) lab μ) ↔ ∀ Q, Comp N P v Q → ∃ x ∈ P, d x = true ∧ core N v Q x) → True := fun _ => trivial
def sgn (m : Int) : Int := if 0 < m then 1 else if m < 0 then -1 else 0
theorem Sig_unit_ray :
    (∀ (j : Nat) {P : List (ι → Bool)} (H : Apt P) {μ : (ι → Bool) → Int} (A : Ann (j+2) (arrOn P μ))
    (nz : ∃ x ∈ P, μ x ≠ 0) (small : pos (arrOn P μ) < 5 * 2^j),
    ∃ (c : Int) (u : (ι → Bool) → Int), 0 < c ∧ (∀ x ∈ P, μ x = c * u x) ∧ (∀ x, u x = -1 ∨ u x = 0 ∨ u x = 1)) → True := fun _ => trivial
theorem Sig_partition_iff :
    (∀ {k N P} (hk : 2 ≤ k) (H : Apt P) {lab : (ι → Bool) → Nat} {v} (V : Rays k N P lab v)
    (small : ∀ i, i < N → (P.filter (wins lab i)).length < cap k)
    (unit : ∀ i, i < N → ∀ x ∈ P, v i x = -1 ∨ v i x = 0 ∨ v i x = 1),
    (∃ μ, Cert k N P lab μ) ↔ ∃ Q : Nat → Bool, (∃ i, i < N ∧ Q i = true) ∧
      Sol N P v (fun i => if Q i then 1 else 0)) → True := fun _ => trivial
theorem Sig_partition_tiles :
    (∀ {N} {X : Type} {P : List X} {w v} (R : RaySys N P w v)
    (unit : ∀ i, i < N → ∀ x ∈ P, v i x = -1 ∨ v i x = 0 ∨ v i x = 1) {Q : Nat → Bool}
    (S : Sol N P v (fun i => if Q i then 1 else 0)) {x} (hx : x ∈ P) {i} (hi : i < N) (qi : Q i = true) (ni : v i x < 0),
    (∃ j, j < N ∧ Q j = true ∧ 0 < v j x) ∧ ∀ i', i' < N → Q i' = true → v i' x < 0 → i = i') → True := fun _ => trivial
end Repair
end I2Expected

-- expected copy: module TwoLabel
namespace I2Expected
instance memDec (p : Nat) : ∀ l : List Nat, Decidable (p ∈ l)
  | [] => .isFalse List.not_mem_nil
  | q :: l => match Nat.decEq p q, memDec p l with
    | .isTrue h, _ => .isTrue (by rw [h]; exact .head _)
    | _, .isTrue h => .isTrue (.tail _ h)
    | .isFalse h, .isFalse h' => .isFalse (fun m => (List.mem_cons.1 m).elim h h')
section Poly
variable {ι : Type}
def pmul : Poly ι → Poly ι → Poly ι
  | [], _ => []
  | m :: p, q => q.map (fun a => (m.1 * a.1, m.2 ++ a.2)) ++ pmul p q
end Poly
def S8 : List Nat := [0, 8, 13, 14, 1, 4, 10, 12]
def sg (p : Nat) : Int := if p = 0 ∨ p = 8 ∨ p = 13 ∨ p = 14 then 1 else -1
def stp (i : Nat) (b : Bool) (L : Arr Nat) : Arr Nat := L.map (fun a => (a.1, set1 i b a.2))
def pnt : (n : Nat) → Nat → Cube n → Nat → Bool
  | 0, p, _ => bits p
  | n+1, p, u => set1 (4+n) u.1 (pnt n p u.2)
def arrF : (n : Nat) → (Nat → Cube n → Int) → Arr Nat
  | 0, μ => S8.map (fun p => (μ p (), bits p))
  | n+1, μ => stp (4+n) true (arrF n (fun p u => μ p (true, u))) ++ stp (4+n) false (arrF n (fun p u => μ p (false, u)))
def table (n : Nat) : Arr Nat := arrF n (fun p u => sg p * chi n u)
theorem Sig_rank_full :
    ( ∀ n (μ : Nat → Cube n → Int), Ann (n+2) (arrF n μ) → ∀ p ∈ S8, ∀ u, μ p u = 0) → True := fun _ => trivial
structure Base (m : Nat → Int) : Prop where
  all : m 0 + m 8 + m 13 + m 14 + m 1 + m 4 + m 10 + m 12 = 0
  b0 : m 13 + m 1 = 0
  b1 : m 14 + m 10 = 0
  b2 : m 13 + m 14 + m 4 + m 12 = 0
  b3 : m 8 + m 13 + m 14 + m 10 + m 12 = 0
theorem Sig_complete :
    ( ∀ n (μ : Nat → Cube n → Int), Ann (n+1) (arrF n μ) →
    ∃ m : Nat → Int, Base m ∧ ∀ p ∈ S8, ∀ u, μ p u = chi n u * m p) → True := fun _ => trivial
structure Obst (n : Nat) (μ : Nat → Cube n → Int) : Prop where
  ann : Ann (n+1) (arrF n μ)
  sign : ∀ p ∈ S8, ∀ u, 0 ≤ (sg p * chi n u) * μ p u
  some : ∃ p ∈ S8, ∃ u, μ p u ≠ 0
theorem Sig_packing_one :
    (∀ (n) {μ ν : Nat → Cube n → Int} (O : Obst n μ) (O' : Obst n ν),
    ∃ p ∈ S8, ∃ u, μ p u ≠ 0 ∧ ν p u ≠ 0) → True := fun _ => trivial
def sq : Nat → List Nat
  | 0 => [0, 13, 1, 12]
  | 1 => [8, 14, 10, 12]
  | _ => [0, 14, 4, 10]
def sqW (s : Nat) (n : Nat) (p : Nat) (u : Cube n) : Int := if p ∈ sq s then sg p * chi n u else 0
theorem Sig_sq_obst :
    (∀ (s n : Nat) (hs : s < 3), Obst n (sqW s n)) → True := fun _ => trivial
theorem Sig_sq_meet :
    ( (12 ∈ sq 0 ∧ 12 ∈ sq 1) ∧ (0 ∈ sq 0 ∧ 0 ∈ sq 2) ∧ (10 ∈ sq 1 ∧ 10 ∈ sq 2) ∧
    ∀ p ∈ S8, ¬ (p ∈ sq 0 ∧ p ∈ sq 1 ∧ p ∈ sq 2)) → True := fun _ => trivial
def errs (n : Nat) (g : Poly Nat) : Arr Nat := (table n).filter (fun a => decide (a.1 * ev g a.2 ≤ 0))
theorem Sig_two_needed :
    (∀ (n) (g : Poly Nat) (hg : Order (n+1) g), 2 ≤ (errs n g).length) → True := fun _ => trivial
def chiP : Nat → Poly Nat
  | 0 => [(1, [])]
  | n+1 => pmul [(1, []), (-2, [4+n])] (chiP n)
def diffP : Nat → Poly Nat
  | 0 => []
  | n+1 => pmul [(2, []), (-2, [4+n])] (diffP n) ++ pmul [(-1, [])] (chiP n)
def linP : Poly Nat := [(-3, []), (2, [0]), (2, [1]), (2, [2])]
def quaP : Poly Nat := [(4, []), (-4, [0]), (-4, [1]), (-4, [2]), (4, [0, 2]), (4, [1, 2])]
def best (n : Nat) : Poly Nat := pmul (chiP n) linP ++ pmul quaP (diffP n)
def zc : (n : Nat) → Cube n → Bool
  | 0, _ => true
  | n+1, u => !u.1 && zc n u.2
theorem Sig_best_order :
    (∀ (n), Order (n+1) (best n)) → True := fun _ => trivial
def cnt : (n : Nat) → (Nat → Cube n → Bool) → Nat
  | 0, r => (S8.filter (fun p => r p ())).length
  | n+1, r => cnt n (fun p u => r p (true, u)) + cnt n (fun p u => r p (false, u))
theorem Sig_two_enough :
    (∀ (n), (errs n (best n)).length = 2) → True := fun _ => trivial
theorem Sig_two_label :
    (∀ (n),
    (∀ s0 s1 : Poly Nat, Order (n+1) s0 → Order (n+1) s1 →
      2 ≤ ((table n).filter (fun a => decide (a.1 * (ev s1 a.2 - ev s0 a.2) ≤ 0))).length) ∧
    (∃ s0 s1 : Poly Nat, Order (n+1) s0 ∧ Order (n+1) s1 ∧
      ((table n).filter (fun a => decide (a.1 * (ev s1 a.2 - ev s0 a.2) ≤ 0))).length = 2) ∧
    (∀ μ ν, Obst n μ → Obst n ν → ∃ p ∈ S8, ∃ u, μ p u ≠ 0 ∧ ν p u ≠ 0)) → True := fun _ => trivial
theorem Sig_table_size :
    (∀ (n), (table n).length = 2^(n+3)) → True := fun _ => trivial
end I2Expected

-- expected copy: module GrayCycle
namespace I2Expected
section Token
variable {ι : Type}
theorem Sig_token_law :
    (∀ {k m N} (hk : k ≤ m) {P : List (ι → Bool)} (H : Apt P) (size : P.length ≤ 2^m)
    {lab : (ι → Bool) → Nat} {μ} (C : Cert k N P lab μ) (act : ∀ i, i < N → ∃ x ∈ P, μ i x ≠ 0), N ≤ 2^(m-k)) → True := fun _ => trivial
theorem Sig_cube_size :
    (∀ {m} {P : List (Nat → Bool)} (H : Apt P) (inC : ∀ x ∈ P, ∃ u : Cube m, x = pt m u), P.length ≤ 2^m) → True := fun _ => trivial
end Token
def gray : (r : Nat) → Nat → Cube r
  | 0, _ => ()
  | r+1, i => if i < 2^r then (false, gray r i) else (true, gray r (2^(r+1) - 1 - i))
def idx : (r : Nat) → Cube r → Nat
  | 0, _ => 0
  | r+1, g => if g.1 then 2^(r+1) - 1 - idx r g.2 else idx r g.2
theorem Sig_gray_idx :
    ( ∀ r (g : Cube r), gray r (idx r g) = g) → True := fun _ => trivial
theorem Sig_idx_gray :
    ( ∀ r i, i < 2^r → idx r (gray r i) = i) → True := fun _ => trivial
def Flip (r t : Nat) (g g' : Cube r) : Prop :=
  t < r ∧ co r t g ≠ co r t g' ∧ ∀ t', t' ≠ t → co r t' g = co r t' g'
def nxt (r i : Nat) : Nat := if i + 1 < 2^r then i + 1 else 0
def prv (r i : Nat) : Nat := if i = 0 then 2^r - 1 else i - 1
theorem Sig_gray_cycle :
    (∀ (r i) (hr : 1 ≤ r) (h : i < 2^r), ∃ t, Flip r t (gray r i) (gray r (nxt r i))) → True := fun _ => trivial
def join (k : Nat) : (r : Nat) → Cube r → Cube k → Cube (k+r)
  | 0, _, w => w
  | r+1, g, w => (g.1, join k r g.2 w)
def gp (k : Nat) : (r : Nat) → Cube (k+r) → Cube r
  | 0, _ => ()
  | r+1, x => (x.1, gp k r x.2)
def wp (k : Nat) : (r : Nat) → Cube (k+r) → Cube k
  | 0, x => x
  | r+1, x => wp k r x.2
theorem Sig_face :
    (∀ (k), ∀ r (f : Cube (k+r) → Int), Low (k+r) (k+1) f → ∀ t g g', Flip r t g g' →
    alt k (fun w => f (join k r g w)) = alt k (fun w => f (join k r g' w))) → True := fun _ => trivial
def win (r k i : Nat) (w : Cube k) : Nat := if chi k w = 1 then i else prv r i
theorem Sig_win_start :
    (∀ (r k i : Nat), win r k i (cz k) = i) → True := fun _ => trivial
def Fits (r k : Nat) (s : Nat → Poly Nat) (i : Nat) (w : Cube k) : Prop :=
  ∀ j, j < 2^r → j ≠ win r k i w →
    ev (s j) (pt (k+r) (join k r (gray r i) w)) < ev (s (win r k i w)) (pt (k+r) (join k r (gray r i) w))
theorem Sig_gray_blocks :
    (∀ (r k : Nat) (hr : 1 ≤ r) (s : Nat → Poly Nat) (ord : ∀ j, j < 2^r → Order k (s j)),
    ¬ ∀ i, i < 2^r → ∀ w, Fits r k s i w) → True := fun _ => trivial
def shiftP (p : Poly Nat) : Poly Nat := p.map (fun m => (m.1, m.2.map (· + 1)))
def far : (r : Nat) → Nat → Cube r → Cube r → Int
  | 0, _, _, _ => 0
  | r+1, 0, g, x => dist r g.2 x.2
  | r+1, t+1, g, x => (if x.1 = !g.1 then 1 else 0) + far r t g.2 x.2
where
  dist : (r : Nat) → Cube r → Cube r → Int
  | 0, _, _ => 0
  | r+1, g, x => (if x.1 = !g.1 then 1 else 0) + dist r g.2 x.2
def spike : (k : Nat) → Cube k → Cube k → Int
  | 0, _, _ => 1
  | k+1, v, w => if w.1 = v.1 then spike k v.2 w.2 else 0
def tsum (k : Nat) (h : Cube k → Int) : Int := alt k (fun w => chi k w * h w)
section Restore
variable (r k d : Nat) (v : Cube k)
def marg (i : Nat) (w : Cube k) : Int := 1 + (if i = d then - 2^(k+r) else 0) * spike k v w
def carry (i : Nat) : Int := sumN i (fun j => tsum k (marg r k d v j))
def startV (i : Nat) (w : Cube k) : Int := chi k w * (marg r k d v i w + carry r k d v i * spike k (cz k) w)
def endV (i : Nat) (w : Cube k) : Int := chi k w * (carry r k d v (i+1) * spike k (cz k) w)
theorem Sig_gray_restore :
    (∀ (hr : 1 ≤ r) (hk : 1 ≤ k) (hd : d < 2^r),
    ∃ s : Nat → Poly Nat, (∀ j, Order k (s j)) ∧
      ∀ i, i < 2^r → ∀ w, ¬ (i = d ∧ w = v) → Fits r k s i w) → True := fun _ => trivial
end Restore
end I2Expected

set_option linter.unusedVariables true

/-! ## The audit -/
open Lean Meta Elab Command

namespace I2Audit

def allowed : Array Name := #[``propext, ``Quot.sound]

/-- Constants per library module, on the pinned toolchain. -/
def moduleCounts : Array (Name × Nat) := #[
  (`TopIdObstructions.Cube, 113),
  (`TopIdObstructions.Arrays, 158),
  (`TopIdObstructions.FirstGap, 126),
  (`TopIdObstructions.Affine, 331),
  (`TopIdObstructions.Events, 178),
  (`TopIdObstructions.SecondGap, 176),
  (`TopIdObstructions.Circuits, 115),
  (`TopIdObstructions.Explicit, 89),
  (`TopIdObstructions.Rays, 127),
  (`TopIdObstructions.Conservation, 184),
  (`TopIdObstructions.Repair, 99),
  (`TopIdObstructions.TwoLabel, 265),
  (`TopIdObstructions.GrayCycle, 279),
  (`TopIdObstructions, 0)]

/-- Every authored theorem, in the order in which Check.lean prints them. -/
def authored : Array Name := #[
  `I2.low_zero, `I2.low_congr, `I2.low_lin, `I2.low_mono, `I2.low_true, `I2.low_neg, `I2.alt_congr, `I2.alt_sub,
  `I2.alt_neg, `I2.alt_low, `I2.v_zero, `I2.v_congr, `I2.violators, `I2.low_const, `I2.low_one_mul,
  `I2.low_two_mul, `I2.literal, `I2.sm_cons, `I2.side_cons, `I2.pos_cons, `I2.mem_side, `I2.sm_split,
  `I2.pos_split, `I2.good_side, `I2.side_comm, `I2.ann_sum, `I2.ann_pred, `I2.two_sides, `I2.pos_of_zero,
  `I2.one_sided, `I2.fib_side, `I2.good_fib, `I2.mem_fib, `I2.tw_split, `I2.tw_low, `I2.pivots, `I2.count_two,
  `I2.count_part, `I2.chi_sq, `I2.ind_sm, `I2.fibre_signs, `I2.v_pow, `I2.nil_or, `I2.nil_of, `I2.ones_side,
  `I2.ann_iff_monomials, `I2.gap, `I2.fib_count, `I2.mem_own_fib, `I2.gap_shape, `I2.sm_append, `I2.side_append,
  `I2.pos_append, `I2.sm_lft, `I2.side_lft_same, `I2.side_lft_opp, `I2.side_lft_ne, `I2.ann_nil, `I2.ann_lft,
  `I2.ann_dbl, `I2.pos_lft_one, `I2.neg_cons, `I2.pos_lft_neg, `I2.neg_lft_one, `I2.neg_lft_neg, `I2.sep_lft,
  `I2.sep_dbl, `I2.sep_base, `I2.base_high, `I2.side_all, `I2.ann_low, `I2.base_ann, `I2.sharp, `I2.sharp_good,
  `I2.v_af, `I2.low_af, `I2.VL_perm, `I2.NZ_perm, `I2.VL_both, `I2.VL_zero, `I2.NZ_zeros, `I2.act_cons, `I2.act_ne,
  `I2.act_perm, `I2.flip_pos, `I2.pair_ind, `I2.six_false, `I2.six_true, `I2.VL_six, `I2.VL_active, `I2.NZ_unequal,
  `I2.NZ_equal, `I2.NZ_const5, `I2.NZ_const4, `I2.NZ_const3, `I2.lt_of_mul_lt, `I2.NZ_five, `I2.NZ_active,
  `I2.lit_01, `I2.lit_not, `I2.evs_shift, `I2.af_evs, `I2.lit_coef, `I2.NZ_norm, `I2.af_shift, `I2.shape,
  `I2.low_fun_const, `I2.low_up, `I2.low_aff_mul, `I2.low_lit, `I2.low_sub, `I2.low_one_sub, `I2.co_upd_same,
  `I2.co_upd_ne, `I2.cube_ext, `I2.co_cp, `I2.lit_cp, `I2.lit_upd_same, `I2.lit_upd_not, `I2.lit_upd_ne, `I2.para,
  `I2.tot_le, `I2.tot_add, `I2.v_tot, `I2.pos_tot, `I2.v_units, `I2.cost_comp, `I2.cost_zero, `I2.low_cost,
  `I2.ind_zero, `I2.outside, `I2.chi_mul_pos, `I2.pos_of_mul, `I2.mul_self_pos, `I2.ind_scale, `I2.inside_two,
  `I2.lit_prod_nonneg, `I2.cost_three, `I2.cost_three_cp, `I2.inside_pair, `I2.exc_low, `I2.exc3_point,
  `I2.exc2_point, `I2.cost_two, `I2.lit_one, `I2.same_two, `I2.pick3, `I2.same_three, `I2.agree, `I2.ann_side_sub,
  `I2.side_empty, `I2.pos_side_le, `I2.sm_side_le, `I2.chi_tw, `I2.Small.good, `I2.Small.ann, `I2.Small.small,
  `I2.Small.ne, `I2.Small.mar, `I2.Small.split, `I2.Small.low, `I2.Small.vc, `I2.Small.tots, `I2.Small.two,
  `I2.Small.cost, `I2.Small.sub_units, `I2.Small.hidden_const, `I2.Small.flat_coord, `I2.exc_base, `I2.duplicate,
  `I2.Small.twins, `I2.cube_search, `I2.form_of_coords, `I2.tw_ext, `I2.negs_cons, `I2.negs_split, `I2.negs_tot,
  `I2.Form.counts, `I2.V_both_le, `I2.second_gap, `I2.dot_cons, `I2.dot_append, `I2.dot_congr, `I2.dot_split,
  `I2.dot_side, `I2.sm_ones, `I2.ann_iff_dot, `I2.dot_alt, `I2.form_mon, `I2.form_ann, `I2.row1_ann, `I2.low_scale,
  `I2.low_plus, `I2.low_minus, `I2.row2_ann, `I2.row3_ann, `I2.slope, `I2.upd_self, `I2.step_one, `I2.lit_setT,
  `I2.f_setT, `I2.sum_upd, `I2.sum_setT, `I2.rigid_const, `I2.layer_eqs, `I2.rigid3, `I2.rigid4, `I2.rigid5,
  `I2.mem_allc, `I2.allc_length, `I2.allc_apart, `I2.supp_cons, `I2.mem_supp, `I2.dot_supp, `I2.pos_supp,
  `I2.ann_supp, `I2.cube_dot, `I2.cube_mon, `I2.cubeArr_ann, `I2.cubeArr_good, `I2.mem_cubeArr, `I2.count_map,
  `I2.cubeArr_counts, `I2.layer_low, `I2.layer_counts, `I2.endpoint, `I2.circuits_exist, `I2.af_ones_mod,
  `I2.full_eq, `I2.shared_positive, `I2.shared_rays, `I2.shared_sizes, `I2.order_one_break, `I2.classify,
  `I2.listed_ann, `I2.listed_rigid, `I2.mem_arrOn, `I2.arrOn_good, `I2.dot_arrOn, `I2.sum_lin, `I2.arrOn_lin,
  `I2.support_circuit, `I2.pos_le_wins, `I2.single_ray, `I2.sub_length, `I2.points_apart, `I2.pos_le_of_in,
  `I2.cap_ge, `I2.neg_arr, `I2.pos_negs_length, `I2.small_nonface, `I2.dot_add, `I2.dot_scale, `I2.dot_poly,
  `I2.face_no_array, `I2.mon_enc, `I2.dot_enc, `I2.cann_iff, `I2.enc_good, `I2.enc_pos, `I2.categorical,
  `I2.two_levels, `I2.sumN_congr, `I2.sumN_lin, `I2.sumN_neg, `I2.list_neg, `I2.sum_swap, `I2.search,
  `I2.RaySys.disj, `I2.RaySys.inside, `I2.RaySys.outside, `I2.RaySys.mass, `I2.Sol.nn, `I2.Sol.ray, `I2.Sol.zero,
  `I2.edgeB_iff, `I2.RaySys.win, `I2.RaySys.others, `I2.pos_factor, `I2.Sol.no_leak, `I2.Sol.closed,
  `I2.Sol.restrict, `I2.Sol.no_inflow, `I2.unmarked_set, `I2.closure, `I2.Comp.closed, `I2.Comp.strong,
  `I2.Comp.some, `I2.Comp.sol, `I2.reach_mono, `I2.reach_trans, `I2.reach_in, `I2.component, `I2.complement,
  `I2.comp_eq, `I2.le_of_mul_le, `I2.comp_unique, `I2.comp_unit, `I2.coreB_iff, `I2.cores_disjoint, `I2.core_some,
  `I2.hit_cost, `I2.Cert.ann, `I2.Cert.sign, `I2.Cert.zero, `I2.Cert.some, `I2.cert_blocks, `I2.Rays.ann,
  `I2.Rays.sign, `I2.Rays.full, `I2.Rays.sys, `I2.zero_or, `I2.cert_sol, `I2.ann_scale, `I2.comp_cert,
  `I2.recognition, `I2.core_obstructs, `I2.errors_hit, `I2.repair_lower, `I2.sum_ones, `I2.repair_count,
  `I2.relabel_count, `I2.sum_filter, `I2.ann_filter, `I2.deletion, `I2.sgn_cases, `I2.unit_ray, `I2.sumN_le,
  `I2.sumN_delta, `I2.partition_iff, `I2.partition_tiles, `I2.mon_append, `I2.ev_cons, `I2.ev_append, `I2.ev_pmul,
  `I2.mem_pmul, `I2.mon_agree, `I2.stp_eq, `I2.mem_arrF, `I2.pnt_low, `I2.pnt_high, `I2.dot_stp, `I2.dot_null,
  `I2.dotF_lin, `I2.mon_set1, `I2.mon_off, `I2.ann_down, `I2.rank_full, `I2.Base.all, `I2.Base.b0, `I2.Base.b1,
  `I2.Base.b2, `I2.Base.b3, `I2.complete, `I2.Obst.ann, `I2.Obst.sign, `I2.Obst.some, `I2.chi_cz, `I2.packing_one,
  `I2.arrF_neg, `I2.sq_ann, `I2.sq_obst, `I2.sq_meet, `I2.sum_nonpos, `I2.sq_error, `I2.bits_inj, `I2.two_needed,
  `I2.ev_pnt_skip, `I2.vars_pmul, `I2.vars_two, `I2.vars_chiP, `I2.vars_diffP, `I2.ev_two, `I2.ev_chiP,
  `I2.ev_diffP, `I2.len_chiP, `I2.len_diffP, `I2.best_order, `I2.cnt_eq, `I2.cnt_congr, `I2.cnt_corner,
  `I2.chi_corner, `I2.two_enough, `I2.two_label, `I2.table_size, `I2.wins_total, `I2.token_law, `I2.cube_size,
  `I2.gray_lo, `I2.gray_hi, `I2.idx_lt, `I2.gray_idx, `I2.idx_gray, `I2.Flip.symm, `I2.flip_head, `I2.flip_tail,
  `I2.gray_step, `I2.nxt_lt, `I2.prv_lt, `I2.prv_nxt, `I2.nxt_prv, `I2.prv_ne, `I2.gray_cycle, `I2.gp_join,
  `I2.wp_join, `I2.join_eta, `I2.low_fix, `I2.face, `I2.low_poly_sum, `I2.alt_pos, `I2.win_start, `I2.gray_blocks,
  `I2.mon_shift, `I2.ev_shift, `I2.low_poly, `I2.low_top, `I2.low_of_alt, `I2.low_free, `I2.low_free.low_up_zero,
  `I2.low_free', `I2.co_gp, `I2.dist_low, `I2.far_low, `I2.dist_spec, `I2.far_spec, `I2.tsum_succ, `I2.tsum_lin,
  `I2.tsum_zero, `I2.tsum_one, `I2.tsum_spike, `I2.spike_val, `I2.cube_bound, `I2.nat_bound, `I2.carry_total,
  `I2.edge_level, `I2.gray_restore]

/-- Headline theorems with their exact axiom sets. -/
def headlines : Array (Name × Array Name) := #[
  (`I2.one_sided, #[``propext, ``Quot.sound]),
  (`I2.pivots, #[``propext, ``Quot.sound]),
  (`I2.gap, #[``propext, ``Quot.sound]),
  (`I2.gap_shape, #[``propext, ``Quot.sound]),
  (`I2.sharp, #[``propext, ``Quot.sound]),
  (`I2.sharp_good, #[``propext, ``Quot.sound]),
  (`I2.ann_iff_monomials, #[``propext, ``Quot.sound]),
  (`I2.NZ_active, #[``propext, ``Quot.sound]),
  (`I2.shape, #[``propext, ``Quot.sound]),
  (`I2.second_gap, #[``propext, ``Quot.sound]),
  (`I2.row1_ann, #[``propext, ``Quot.sound]),
  (`I2.row2_ann, #[``propext, ``Quot.sound]),
  (`I2.row3_ann, #[``propext, ``Quot.sound]),
  (`I2.rigid_const, #[``propext, ``Quot.sound]),
  (`I2.rigid3, #[``propext, ``Quot.sound]),
  (`I2.rigid4, #[``propext, ``Quot.sound]),
  (`I2.rigid5, #[``propext, ``Quot.sound]),
  (`I2.endpoint, #[``propext, ``Quot.sound]),
  (`I2.circuits_exist, #[``propext, ``Quot.sound]),
  (`I2.shared_positive, #[``propext, ``Quot.sound]),
  (`I2.shared_rays, #[``propext, ``Quot.sound]),
  (`I2.shared_sizes, #[``propext, ``Quot.sound]),
  (`I2.order_one_break, #[``propext, ``Quot.sound]),
  (`I2.classify, #[``propext, ``Quot.sound]),
  (`I2.support_circuit, #[``propext, ``Quot.sound]),
  (`I2.single_ray, #[``propext, ``Quot.sound]),
  (`I2.small_nonface, #[``propext, ``Quot.sound]),
  (`I2.dot_poly, #[``propext, ``Quot.sound]),
  (`I2.face_no_array, #[``propext, ``Quot.sound]),
  (`I2.cann_iff, #[``propext, ``Quot.sound]),
  (`I2.categorical, #[``propext, ``Quot.sound]),
  (`I2.two_levels, #[``propext, ``Quot.sound]),
  (`I2.Sol.no_leak, #[``propext, ``Quot.sound]),
  (`I2.Sol.closed, #[``propext, ``Quot.sound]),
  (`I2.Sol.restrict, #[``propext, ``Quot.sound]),
  (`I2.Sol.no_inflow, #[``propext, ``Quot.sound]),
  (`I2.component, #[``propext, ``Quot.sound]),
  (`I2.complement, #[``propext, ``Quot.sound]),
  (`I2.comp_eq, #[]),
  (`I2.comp_unique, #[``propext, ``Quot.sound]),
  (`I2.comp_unit, #[``propext, ``Quot.sound]),
  (`I2.cores_disjoint, #[``propext, ``Quot.sound]),
  (`I2.core_some, #[``propext, ``Quot.sound]),
  (`I2.cert_blocks, #[``propext, ``Quot.sound]),
  (`I2.cert_sol, #[``propext, ``Quot.sound]),
  (`I2.comp_cert, #[``propext, ``Quot.sound]),
  (`I2.recognition, #[``propext, ``Quot.sound]),
  (`I2.core_obstructs, #[``propext, ``Quot.sound]),
  (`I2.errors_hit, #[``propext, ``Quot.sound]),
  (`I2.repair_lower, #[``propext, ``Quot.sound]),
  (`I2.repair_count, #[``propext, ``Quot.sound]),
  (`I2.relabel_count, #[``propext, ``Quot.sound]),
  (`I2.deletion, #[``propext, ``Quot.sound]),
  (`I2.unit_ray, #[``propext, ``Quot.sound]),
  (`I2.partition_iff, #[``propext, ``Quot.sound]),
  (`I2.partition_tiles, #[``propext, ``Quot.sound]),
  (`I2.rank_full, #[``propext, ``Quot.sound]),
  (`I2.complete, #[``propext, ``Quot.sound]),
  (`I2.packing_one, #[``propext, ``Quot.sound]),
  (`I2.sq_obst, #[``propext, ``Quot.sound]),
  (`I2.sq_meet, #[``propext]),
  (`I2.two_needed, #[``propext, ``Quot.sound]),
  (`I2.best_order, #[``propext, ``Quot.sound]),
  (`I2.two_enough, #[``propext, ``Quot.sound]),
  (`I2.two_label, #[``propext, ``Quot.sound]),
  (`I2.table_size, #[``propext, ``Quot.sound]),
  (`I2.token_law, #[``propext, ``Quot.sound]),
  (`I2.cube_size, #[``propext, ``Quot.sound]),
  (`I2.gray_idx, #[``propext, ``Quot.sound]),
  (`I2.idx_gray, #[``propext, ``Quot.sound]),
  (`I2.gray_cycle, #[``propext, ``Quot.sound]),
  (`I2.face, #[``propext, ``Quot.sound]),
  (`I2.gray_blocks, #[``propext, ``Quot.sound]),
  (`I2.gray_restore, #[``propext, ``Quot.sound]),
  (`I2.win_start, #[])]

def fail {α : Type} (msg : String) : MetaM α := throwError "I2_KERNEL_AUDIT_FAIL {msg}"

/-- The name an expected copy must carry. -/
def expName (n : Name) : Name := n.replacePrefix `I2 `I2Expected

/-- Pairs still to be compared, and pairs already queued. -/
structure Queue where
  todo : Array (Name × Name) := #[]
  seen : Std.HashSet (Name × Name) := {}
  locked : Std.HashSet Name := {}

abbrev AuditM := StateRefT Queue MetaM

def push (a b : Name) : AuditM Unit := do
  unless (← get).seen.contains (a, b) do
    modify fun s => { s with todo := s.todo.push (a, b), seen := s.seen.insert (a, b) }

/-- Compare two constants met at the same position. `owned` says the constant lives in a library module.
Authored names must correspond exactly. Generated helpers may be shared differently between files, so they
are compared by content instead. -/
def eqConst (owned : Name → Bool) (a b : Name) : AuditM Bool := do
  if owned a then
    if b == expName a then push a b; return true
    if (`I2Expected).isPrefixOf b && a.isInternalDetail && b.isInternalDetail then push a b; return true
    return false
  return a == b

/-- Strict term equality: same shape, binder infos and universe levels. Only binder names are ignored. -/
partial def eqExprStrict (owned : Name → Bool) : Expr → Expr → AuditM Bool
  | .bvar i, .bvar j => return i == j
  | .sort u, .sort v => return u == v
  | .lit a, .lit b => return a == b
  | .const a us, .const b vs => do if us == vs then eqConst owned a b else return false
  | .app f x, .app g y => do if ← eqExprStrict owned f g then eqExprStrict owned x y else return false
  | .lam _ t b i, .lam _ t' b' i' => do
      if i == i' then if ← eqExprStrict owned t t' then eqExprStrict owned b b' else return false else return false
  | .forallE _ t b i, .forallE _ t' b' i' => do
      if i == i' then if ← eqExprStrict owned t t' then eqExprStrict owned b b' else return false else return false
  | .letE _ t v b d, .letE _ t' v' b' d' => do
      if d == d' then
        if ← eqExprStrict owned t t' then if ← eqExprStrict owned v v' then return ← eqExprStrict owned b b'
      return false
  | .proj s i x, .proj s' i' y => do
      if i == i' then if ← eqConst owned s s' then return ← eqExprStrict owned x y
      return false
  | .mdata _ x, .mdata _ y => eqExprStrict owned x y
  | _, _ => return false

def need (c : Bool) (msg : String) : AuditM Unit := do unless c do fail msg

def hintsEq : ReducibilityHints → ReducibilityHints → Bool
  | .opaque, .opaque => true
  | .abbrev, .abbrev => true
  | .regular a, .regular b => a == b
  | _, _ => false

/-- Compare one library constant with its expected copy. -/
def lockOne (owned : Name → Bool) (a b : Name) : AuditM Unit := do
  let env ← getEnv
  let some x := env.find? a | fail s!"missing {a}"
  let some y := env.find? b | fail s!"no expected copy for {a}"
  need (x.levelParams == y.levelParams) s!"universe parameters of {a}"
  need (← eqExprStrict owned x.type y.type) s!"type of {a}"
  match x, y with
  | .defnInfo d, .defnInfo e =>
    need (hintsEq d.hints e.hints) s!"hints of {a}"
    need (d.safety == e.safety) s!"safety of {a}"
    need (← eqExprStrict owned d.value e.value) s!"value of {a}"
    need ((← getReducibilityStatus a) == (← getReducibilityStatus b)) s!"reducibility of {a}"
  | .thmInfo _, .thmInfo _ => pure ()
  | .inductInfo d, .inductInfo e =>
    need (d.numParams == e.numParams && d.numIndices == e.numIndices && d.isRec == e.isRec
      && d.isReflexive == e.isReflexive && d.numNested == e.numNested && d.isUnsafe == e.isUnsafe) s!"shape of {a}"
    need (d.all.map expName == e.all) s!"mutual block of {a}"
    need (d.ctors.map expName == e.ctors) s!"constructor names of {a}"
    for p in d.ctors.zip e.ctors do push p.1 p.2
    push (mkRecName a) (mkRecName b)
    need (isStructure env a == isStructure env b) s!"structure flag of {a}"
    if isStructure env a then
      need (getStructureFields env a == getStructureFields env b) s!"field names of {a}"
      for f in getStructureFields env a do
        let some p := getProjFnForField? env a f | fail s!"projection {f} of {a}"
        let some q := getProjFnForField? env b f | fail s!"expected projection {f} of {a}"
        need (q == expName p) s!"projection name {f} of {a}"
        push p q
  | .ctorInfo d, .ctorInfo e =>
    need (expName d.induct == e.induct && d.cidx == e.cidx && d.numParams == e.numParams && d.numFields == e.numFields)
      s!"constructor data of {a}"
    push d.induct e.induct
  | .recInfo d, .recInfo e =>
    need (d.numParams == e.numParams && d.numIndices == e.numIndices && d.numMotives == e.numMotives
      && d.numMinors == e.numMinors && d.k == e.k && d.rules.length == e.rules.length) s!"recursor data of {a}"
    for (r, s) in d.rules.zip e.rules do
      need (expName r.ctor == s.ctor && r.nfields == s.nfields) s!"recursor rule of {a}"
      need (← eqExprStrict owned r.rhs s.rhs) s!"recursor rule body of {a}"
  | _, _ => fail s!"kind of {a}"
  modify fun s => { s with locked := s.locked.insert a }

partial def drain (owned : Name → Bool) : AuditM Unit := do
  let s ← get
  if h : s.todo.size = 0 then return ()
  else
    let p := s.todo.back (by omega)
    set { s with todo := s.todo.pop }
    lockOne owned p.1 p.2
    drain owned

/-- An expected statement S is stored as the theorem S → True. Recover S below any section variables. -/
partial def statementOf : Expr → Option Expr
  | .forallE _ s (.const ``True _) _ => some s
  | .forallE n t b i => (statementOf b).map (.forallE n t · i)
  | _ => none

def sigName : Name → Name
  | .str p s => expName (.str p ("Sig_" ++ s))
  | n => n

/-- The longest prefix that an author wrote. -/
partial def rootOf (known : Std.HashSet Name) (n : Name) : Option Name :=
  if known.contains n then some n else match n with
    | .str p _ => rootOf known p
    | .num p _ => rootOf known p
    | .anonymous => none

/-- Every instance the library registers: name, priority, and order in which arguments are synthesized. -/
def registered : Array (Name × Nat × Array Nat) := #[(`I2.memDec, 1000, #[])]

/-- Instance registrations live in environment metadata, so comparing constants does not cover them. Check the
entries stored by each module, then the state that instance search sees. -/
def auditInstances (modules : Array Name) (owned : Name → Bool) : MetaM Unit := do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut stored : Array (Name × Nat × Array Nat) := #[]
  for i in [0:mods.size] do
    let m := mods[i]!
    if modules.contains m then
      for entry in instanceExtension.ext.getModuleEntries env i do
        match entry with
        | .scoped ns _ => fail s!"scoped instance for {ns} in {m}"
        | .global e =>
          let some n := e.globalName? | fail s!"unnamed instance in {m}"
          unless e.attrKind == .global do fail s!"instance {n} is not global"
          stored := stored.push (n, e.priority, e.synthOrder)
      for e in defaultInstanceExtension.getModuleEntries env i do
        fail s!"default instance {e.instanceName} in {m}"
  unless stored == registered do fail s!"stored instances {stored}, expected {registered}"
  let state := instanceExtension.getState env
  let mut active := 0
  for (n, e) in state.instanceNames.toList do
    if owned n then
      active := active + 1
      unless registered.contains (n, e.priority, e.synthOrder) do
        fail s!"instance {n} has priority {e.priority} and argument order {e.synthOrder}"
      let some x := state.instanceNames.find? (expName n) | fail s!"no expected copy of instance {n}"
      unless e.priority == x.priority && e.synthOrder == x.synthOrder && e.keys == x.keys do
        fail s!"registration of instance {n} differs from its expected copy"
  unless active == registered.size do fail s!"{active} active instances, expected {registered.size}"

/-- Strip Lean line (`--`) and nested block (`/- ... -/`) comments. -/
def stripLeanComments (s : String) : MetaM String := do
  let cs := s.toList.toArray
  let mut out : Array Char := #[]
  let mut i : Nat := 0
  let mut depth : Nat := 0
  while i < cs.size do
    let c := cs[i]!
    let next? := if i + 1 < cs.size then some cs[i + 1]! else none
    if c == '/' && next? == some '-' then
      depth := depth + 1
      i := i + 2
    else if depth > 0 && c == '-' && next? == some '/' then
      depth := depth - 1
      i := i + 2
    else if depth > 0 then
      i := i + 1
    else if c == '-' && next? == some '-' then
      while i < cs.size && cs[i]! != '\n' do
        i := i + 1
    else
      out := out.push c
      i := i + 1
  if depth != 0 then fail "unterminated block comment in Check.lean"
  return String.ofList out.toList

/-- Verify that Check.lean prints axioms for exactly the authored theorems, in the authored order. -/
def auditCheckLean : MetaM Unit := do
  let raw ← IO.FS.readFile "Check.lean"
  let stripped ← stripLeanComments raw
  let lines := (stripped.splitOn "\n").map (·.trimAscii.toString) |>.filter (· != "")
  match lines with
  | [] => fail "Check.lean is empty"
  | first :: rest =>
    unless first == "import TopIdObstructions" do
      fail s!"Check.lean first line must be 'import TopIdObstructions', got {first}"
    let pref := "#print axioms "
    let mut seen : Std.HashSet Name := {}
    let mut printed : Array Name := #[]
    for ln in rest do
      unless ln.startsWith pref do
        fail s!"unexpected line in Check.lean: {ln}"
      let body := (ln.drop pref.length).trimAscii.toString
      if body.isEmpty then fail "empty #print axioms target in Check.lean"
      let parts := body.splitOn "."
      let nm := parts.foldl (fun acc p => Name.str acc p) Name.anonymous
      if seen.contains nm then fail s!"duplicate #print axioms target in Check.lean: {nm}"
      seen := seen.insert nm
      printed := printed.push nm
    unless printed.size == authored.size do
      fail s!"Check.lean has {printed.size} targets, expected {authored.size}"
    for (got, want) in printed.zip authored do
      unless got == want do fail s!"Check.lean prints {got} where {want} is expected"

def audit : MetaM Unit := do
  let env ← getEnv
  let mods := env.header.moduleNames
  -- 1. modules
  let library := moduleCounts.map (·.1)
  let mut ownedSet : Std.HashSet Name := {}
  let mut seen := 0
  for i in [0:mods.size] do
    let m := mods[i]!
    let data := env.header.moduleData[i]!
    if library.contains m then
      seen := seen + 1
      for im in data.imports do
        unless im.module == `Init || library.contains im.module do fail s!"import {im.module} in {m}"
      let some (_, c) := moduleCounts.find? (·.1 == m) | fail s!"module {m}"
      unless data.constNames.size == c do fail s!"module {m} has {data.constNames.size} constants, expected {c}"
      for n in data.constNames do ownedSet := ownedSet.insert n
    else if m == `Check then
      unless data.constNames.size == 0 do fail "Check declares constants"
    else unless [`Init, `Std, `Lean].contains m.getRoot do fail s!"unexpected module {m}"
  unless seen == library.size do fail "missing library module"
  -- 2. every library constant
  for n in ownedSet do
    let some ci := env.find? n | fail s!"missing {n}"
    match ci with
    | .axiomInfo _ => fail s!"declared axiom {n}"
    | .opaqueInfo _ => fail s!"opaque constant {n}"
    | .quotInfo _ => fail s!"quotient constant {n}"
    | _ => pure ()
    let generated := match n with
      | .str _ "_unsafe_rec" => true
      | _ => false
    if (ci.isUnsafe || ci.isPartial) && !generated then fail s!"unsafe or partial constant {n}"
    for a in ← collectAxioms n do
      unless allowed.contains a do fail s!"{n} uses {a}"
  -- 3. authored names
  let mut known : Std.HashSet Name := {}
  let mut found := 0
  let authoredSet := authored.foldl (·.insert ·) ({} : Std.HashSet Name)
  for n in ownedSet do
    if (← findDeclarationRanges? n).isSome then
      known := known.insert n
      if let some (.thmInfo _) := env.find? n then
        found := found + 1
        unless authoredSet.contains n do fail s!"unexpected theorem {n}"
  unless found == authored.size do fail s!"{found} authored theorems, expected {authored.size}"
  for n₀ in ownedSet do
    let n := privateToUserName n₀
    unless (`I2).isPrefixOf n do fail s!"constant {n} outside the namespace"
    unless (rootOf known n).isSome do fail s!"unexpected constant {n}"
  -- 4 and 5. definitions and headline statements
  let owned := ownedSet.contains
  let act : AuditM Unit := do
    for n in ownedSet do
      if known.contains n then
        match env.find? n with
        | some (.thmInfo _) => pure ()
        | _ => push n (expName n)
    drain owned
    for (h, axs) in headlines do
      let some (.thmInfo t) := env.find? h | fail s!"missing headline {h}"
      let some (.thmInfo s) := env.find? (sigName h) | fail s!"missing expected statement of {h}"
      let some want := statementOf s.type | fail s!"malformed expected statement of {h}"
      need (t.levelParams == s.levelParams) s!"universe parameters of {h}"
      need (← eqExprStrict owned t.type want) s!"statement of {h}"
      let got := (← collectAxioms h).qsort Name.lt
      need (got == axs.qsort Name.lt) s!"axiom set of {h}"
    drain owned
  let ((), st) ← act.run {}
  auditInstances (library.push `Check) owned
  auditCheckLean
  let info := s!"modules={library.size} constants={ownedSet.size} theorems={authored.size} locked={st.locked.size} headlines={headlines.size} instances={registered.size}"
  IO.println info
  IO.println "I2_KERNEL_AUDIT_ALL_OK=1"

run_cmd liftTermElabM audit

end I2Audit
