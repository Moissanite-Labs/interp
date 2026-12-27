import TopIdObstructions.Rays
/-
Theorem 4, first half. For every k ≥ 1 there is a two-label table on k+3 bits, supported on 8·2^(k-1)
points, in which no two obstructions are disjoint and yet every order-k score makes at least two errors.
An explicit score makes exactly two. Here n = k-1 counts the lifted bits.
-/
namespace I2

/-- Membership in a list of numbers, decided by equality tests. The library instance would bring in an
order package that uses choice. -/
instance memDec (p : Nat) : ∀ l : List Nat, Decidable (p ∈ l)
  | [] => .isFalse List.not_mem_nil
  | q :: l => match Nat.decEq p q, memDec p l with
    | .isTrue h, _ => .isTrue (by rw [h]; exact .head _)
    | _, .isTrue h => .isTrue (.tail _ h)
    | .isFalse h, .isFalse h' => .isFalse (fun m => (List.mem_cons.1 m).elim h h')

/-! ### Products of polynomials -/
section Poly
variable {ι : Type}

theorem mon_append (x : ι → Bool) : ∀ S T : List ι, mon (S ++ T) x = mon S x * mon T x
  | [], T => (Int.one_mul _).symm
  | i :: S, T => by
      show (if x i then 1 else 0) * mon (S ++ T) x = (if x i then 1 else 0) * mon S x * mon T x
      rw [mon_append x S T, Int.mul_assoc]

theorem ev_cons (m) (p : Poly ι) (x) : ev (m :: p) x = m.1 * mon m.2 x + ev p x := by
  unfold ev; rw [List.map_cons, List.sum_cons]

theorem ev_append (x : ι → Bool) : ∀ p q : Poly ι, ev (p ++ q) x = ev p x + ev q x
  | [], q => (Int.zero_add _).symm
  | m :: p, q => by rw [List.cons_append, ev_cons, ev_cons, ev_append x p q, Int.add_assoc]

def pmul : Poly ι → Poly ι → Poly ι
  | [], _ => []
  | m :: p, q => q.map (fun a => (m.1 * a.1, m.2 ++ a.2)) ++ pmul p q

theorem ev_pmul (x : ι → Bool) : ∀ p q : Poly ι, ev (pmul p q) x = ev p x * ev q x
  | [], q => (Int.zero_mul _).symm
  | m :: p, q => by
      have h : ∀ q : Poly ι, ev (q.map (fun a => (m.1 * a.1, m.2 ++ a.2))) x = m.1 * mon m.2 x * ev q x := by
        intro q
        induction q with
        | nil => exact (Int.mul_zero _).symm
        | cons a q ih =>
          rw [List.map_cons, ev_cons, ev_cons, ih, Int.mul_add, mon_append]
          show m.1 * a.1 * (mon m.2 x * mon a.2 x) + _ = _
          rw [Int.mul_assoc m.1 a.1, Int.mul_left_comm a.1, ← Int.mul_assoc m.1]
      show ev (_ ++ pmul p q) x = _
      rw [ev_append, ev_pmul x p q, h, ev_cons, Int.add_mul]

theorem mem_pmul {a : Int × List ι} : ∀ {p q : Poly ι}, a ∈ pmul p q → ∃ b ∈ p, ∃ c ∈ q, a.2.length = b.2.length + c.2.length
  | [], _, h => absurd h List.not_mem_nil
  | m :: p, q, h => by
      rcases List.mem_append.1 h with h | h
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
        exact ⟨m, .head _, c, hc, List.length_append⟩
      · obtain ⟨b, hb, c, hc, e⟩ := mem_pmul h
        exact ⟨b, .tail _ hb, c, hc, e⟩

theorem mon_agree {x y : ι → Bool} : ∀ S : List ι, (∀ i ∈ S, x i = y i) → mon S x = mon S y
  | [], _ => rfl
  | i :: S, h => by
      show (if x i then 1 else 0) * mon S x = (if y i then 1 else 0) * mon S y
      rw [h i (.head _), mon_agree S (fun j hj => h j (.tail _ hj))]
end Poly

/-! ### The table -/
/-- The eight base points on four bits: four with label +, then four with label -. -/
def S8 : List Nat := [0, 8, 13, 14, 1, 4, 10, 12]
def sg (p : Nat) : Int := if p = 0 ∨ p = 8 ∨ p = 13 ∨ p = 14 then 1 else -1

/-- Append one bit to every point. -/
def stp (i : Nat) (b : Bool) (L : Arr Nat) : Arr Nat := L.map (fun a => (a.1, set1 i b a.2))
/-- The point with base part p and lifted bits u. -/
def pnt : (n : Nat) → Nat → Cube n → Nat → Bool
  | 0, p, _ => bits p
  | n+1, p, u => set1 (4+n) u.1 (pnt n p u.2)
/-- The array on the lifted table with weight μ p u at the point (p, u). -/
def arrF : (n : Nat) → (Nat → Cube n → Int) → Arr Nat
  | 0, μ => S8.map (fun p => (μ p (), bits p))
  | n+1, μ => stp (4+n) true (arrF n (fun p u => μ p (true, u))) ++ stp (4+n) false (arrF n (fun p u => μ p (false, u)))
/-- The labelled table: the weight is the label, +1 or -1. -/
def table (n : Nat) : Arr Nat := arrF n (fun p u => sg p * chi n u)

theorem stp_eq (i b L) : stp i b L = lft i b 1 L :=
  List.map_congr_left (fun a _ => by rw [Int.one_mul])

theorem mem_arrF : ∀ n μ a, a ∈ arrF n μ ↔ ∃ p ∈ S8, ∃ u : Cube n, a = (μ p u, pnt n p u)
  | 0, μ, a => by
      constructor
      · intro h
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
        exact ⟨p, hp, (), rfl⟩
      · rintro ⟨p, hp, u, rfl⟩
        exact List.mem_map.2 ⟨p, hp, rfl⟩
  | n+1, μ, a => by
      constructor
      · intro h
        rcases List.mem_append.1 h with h | h
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
          obtain ⟨p, hp, u, rfl⟩ := (mem_arrF n _ b).1 hb
          exact ⟨p, hp, (true, u), rfl⟩
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
          obtain ⟨p, hp, u, rfl⟩ := (mem_arrF n _ b).1 hb
          exact ⟨p, hp, (false, u), rfl⟩
      · rintro ⟨p, hp, ⟨b, u⟩, rfl⟩
        cases b
        · exact List.mem_append.2 (Or.inr (List.mem_map.2 ⟨_, (mem_arrF n _ _).2 ⟨p, hp, u, rfl⟩, rfl⟩))
        · exact List.mem_append.2 (Or.inl (List.mem_map.2 ⟨_, (mem_arrF n _ _).2 ⟨p, hp, u, rfl⟩, rfl⟩))

theorem pnt_low : ∀ n p (u : Cube n) t, t < 4 → pnt n p u t = bits p t
  | 0, _, _, _, _ => rfl
  | n+1, p, u, t, h => (ite_eq_right (show ¬ t = 4 + n by omega)).trans (pnt_low n p u.2 t h)

theorem pnt_high : ∀ n, ∀ p ∈ S8, ∀ (u : Cube n) t, 4 + n ≤ t → pnt n p u t = false
  | 0, p, hp, _, t, h => by
      have lt : ∀ p ∈ S8, p < 2^4 := by decide
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (lt p hp) (Nat.pow_le_pow_right (by decide) h))
  | n+1, p, hp, u, t, h => (ite_eq_right (show ¬ t = 4 + n by omega)).trans (pnt_high n p hp u.2 t (by omega))

/-! ### Pairings on the lifted table -/
theorem dot_stp (i b) (L : Arr Nat) (f) : dot (stp i b L) f = dot L (fun x => f (set1 i b x)) := by
  unfold dot stp; rw [List.map_map]; rfl
theorem dot_null {ι} (L : Arr ι) (f) (h : ∀ a ∈ L, f a.2 = 0) : dot L f = 0 := by
  rw [dot_congr L f (fun x => 0 * f x) (fun a ha => by rw [h a ha]; rfl), dot_scale, Int.zero_mul]

theorem dotF_lin (a b : Int) : ∀ n (μ ν : Nat → Cube n → Int) f,
    dot (arrF n (fun p u => a * μ p u + b * ν p u)) f = a * dot (arrF n μ) f + b * dot (arrF n ν) f
  | 0, μ, ν, f => by
      show dot (S8.map _) f = a * dot (S8.map _) f + b * dot (S8.map _) f
      induction S8 with
      | nil => exact (by simp : (0:Int) = a * 0 + b * 0)
      | cons p S ih =>
        rw [List.map_cons, List.map_cons, List.map_cons, dot_cons, dot_cons, dot_cons, ih]
        show (a * μ p () + b * ν p ()) * f (bits p) + _ = a * (μ p () * f (bits p) + _) + b * (ν p () * f (bits p) + _)
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_assoc, Int.mul_assoc]; omega
  | n+1, μ, ν, f => by
      unfold arrF
      rw [dot_append, dot_append, dot_append, dot_stp, dot_stp, dot_stp, dot_stp, dot_stp, dot_stp,
        dotF_lin a b n, dotF_lin a b n, Int.mul_add, Int.mul_add]; omega

theorem mon_set1 (i b x) : ∀ S : List Nat, i ∉ S → mon S (set1 i b x) = mon S x
  | S, h => mon_agree S (fun j hj => ite_eq_right (fun e : j = i => h (by rw [← e]; exact hj)))

theorem mon_off (x : Nat → Bool) (i) (h : x i = false) : ∀ S : List Nat, i ∈ S → mon S x = 0
  | j :: S, m => by
      show (if x j then 1 else 0) * mon S x = 0
      rcases List.mem_cons.1 m with e | e
      · rw [← e, h]; exact Int.zero_mul _
      · rw [mon_off x i h S e, Int.mul_zero]

/-- Descend one lifted bit: each half loses one order, their sum keeps it. -/
theorem ann_down {n j} {μ : Nat → Cube (n+1) → Int} (A : Ann (j+1) (arrF (n+1) μ)) :
    Ann j (arrF n (fun p u => μ p (false, u))) ∧
    Ann (j+1) (arrF n (fun p u => 1 * μ p (true, u) + 1 * μ p (false, u))) := by
  rw [ann_iff_dot] at A
  have hi : ∀ ν : Nat → Cube n → Int, ∀ a ∈ arrF n ν, a.2 (4+n) = false := by
    intro ν a ha
    obtain ⟨p, hp, u, rfl⟩ := (mem_arrF n ν a).1 ha
    exact pnt_high n p hp u _ (Nat.le_refl _)
  have both : ∀ S : List Nat, S.length ≤ j + 1 →
      dot (arrF n (fun p u => μ p (true, u))) (mon S) + dot (arrF n (fun p u => μ p (false, u))) (mon S) = 0 := by
    intro S hS
    by_cases m : 4 + n ∈ S
    · rw [dot_null _ _ (fun a ha => mon_off _ _ (hi _ a ha) S m), dot_null _ _ (fun a ha => mon_off _ _ (hi _ a ha) S m)]; rfl
    · have h := A S hS
      unfold arrF at h
      rw [dot_append, dot_stp, dot_stp] at h
      rwa [show (fun x => mon S (set1 (4+n) true x)) = mon S from funext (fun x => mon_set1 _ _ x S m),
        show (fun x => mon S (set1 (4+n) false x)) = mon S from funext (fun x => mon_set1 _ _ x S m)] at h
  constructor
  · rw [ann_iff_dot]
    intro S hS
    by_cases m : 4 + n ∈ S
    · exact dot_null _ _ (fun a ha => mon_off _ _ (hi _ a ha) S m)
    · have h := A ((4+n) :: S) (Nat.succ_le_succ hS)
      unfold arrF at h
      rw [dot_append, dot_stp, dot_stp] at h
      have e1 : (fun x => mon ((4+n) :: S) (set1 (4+n) true x)) = mon S := funext (fun x => by
        show (if set1 (4+n) true x (4+n) then 1 else 0) * mon S (set1 (4+n) true x) = _
        rw [show set1 (4+n) true x (4+n) = true from ite_eq_left rfl, mon_set1 _ _ x S m]; exact Int.one_mul _)
      rw [e1, dot_null (arrF n _) (fun x => mon ((4+n) :: S) (set1 (4+n) false x))
        (fun a _ => mon_off _ (4+n) (ite_eq_left rfl) _ (.head _))] at h
      have := both S (Nat.le_succ_of_le hS)
      omega
  · rw [ann_iff_dot]
    intro S hS
    rw [dotF_lin, Int.one_mul, Int.one_mul]; exact both S hS

/-! ### All order-k arrays on the table -/
/-- Rank fact: order two on the eight base points forces zero. It lifts to order k+1 on the table. -/
theorem rank_full : ∀ n (μ : Nat → Cube n → Int), Ann (n+2) (arrF n μ) → ∀ p ∈ S8, ∀ u, μ p u = 0
  | 0, μ, A, p, hp, () => by
      rw [ann_iff_dot] at A
      have t : μ 0 () * 1 + (μ 8 () * 1 + (μ 13 () * 1 + (μ 14 () * 1 + (μ 1 () * 1 + (μ 4 () * 1 +
        (μ 10 () * 1 + (μ 12 () * 1 + 0))))))) = 0 := A [] (by decide)
      have b0 : μ 0 () * 0 + (μ 8 () * 0 + (μ 13 () * 1 + (μ 14 () * 0 + (μ 1 () * 1 + (μ 4 () * 0 +
        (μ 10 () * 0 + (μ 12 () * 0 + 0))))))) = 0 := A [0] (by decide)
      have b1 : μ 0 () * 0 + (μ 8 () * 0 + (μ 13 () * 0 + (μ 14 () * 1 + (μ 1 () * 0 + (μ 4 () * 0 +
        (μ 10 () * 1 + (μ 12 () * 0 + 0))))))) = 0 := A [1] (by decide)
      have b2 : μ 0 () * 0 + (μ 8 () * 0 + (μ 13 () * 1 + (μ 14 () * 1 + (μ 1 () * 0 + (μ 4 () * 1 +
        (μ 10 () * 0 + (μ 12 () * 1 + 0))))))) = 0 := A [2] (by decide)
      have b3 : μ 0 () * 0 + (μ 8 () * 1 + (μ 13 () * 1 + (μ 14 () * 1 + (μ 1 () * 0 + (μ 4 () * 0 +
        (μ 10 () * 1 + (μ 12 () * 1 + 0))))))) = 0 := A [3] (by decide)
      have b02 : μ 0 () * 0 + (μ 8 () * 0 + (μ 13 () * 1 + (μ 14 () * 0 + (μ 1 () * 0 + (μ 4 () * 0 +
        (μ 10 () * 0 + (μ 12 () * 0 + 0))))))) = 0 := A [0, 2] (by decide)
      have b12 : μ 0 () * 0 + (μ 8 () * 0 + (μ 13 () * 0 + (μ 14 () * 1 + (μ 1 () * 0 + (μ 4 () * 0 +
        (μ 10 () * 0 + (μ 12 () * 0 + 0))))))) = 0 := A [1, 2] (by decide)
      have b23 : μ 0 () * 0 + (μ 8 () * 0 + (μ 13 () * 1 + (μ 14 () * 1 + (μ 1 () * 0 + (μ 4 () * 0 +
        (μ 10 () * 0 + (μ 12 () * 1 + 0))))))) = 0 := A [2, 3] (by decide)
      simp only [S8, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with e | e | e | e | e | e | e | e <;> rw [e] <;> omega
  | n+1, μ, A, p, hp, (b, u) => by
      have d := ann_down A
      have f := rank_full n _ d.1 p hp u
      have s := rank_full n _ (ann_pred d.2) p hp u
      have f : μ p (false, u) = 0 := f
      have s : 1 * μ p (true, u) + 1 * μ p (false, u) = 0 := s
      cases b
      · exact f
      · omega

/-- The five linear equations of an order-one array on the base points. -/
structure Base (m : Nat → Int) : Prop where
  all : m 0 + m 8 + m 13 + m 14 + m 1 + m 4 + m 10 + m 12 = 0
  b0 : m 13 + m 1 = 0
  b1 : m 14 + m 10 = 0
  b2 : m 13 + m 14 + m 4 + m 12 = 0
  b3 : m 8 + m 13 + m 14 + m 10 + m 12 = 0

/-- **Completeness.** Every order-k array on the table is parity in the lifted bits times an order-one
array on the base points. -/
theorem complete : ∀ n (μ : Nat → Cube n → Int), Ann (n+1) (arrF n μ) →
    ∃ m : Nat → Int, Base m ∧ ∀ p ∈ S8, ∀ u, μ p u = chi n u * m p
  | 0, μ, A => by
      rw [ann_iff_dot] at A
      have t : μ 0 () * 1 + (μ 8 () * 1 + (μ 13 () * 1 + (μ 14 () * 1 + (μ 1 () * 1 + (μ 4 () * 1 +
        (μ 10 () * 1 + (μ 12 () * 1 + 0))))))) = 0 := A [] (by decide)
      have b0 : μ 0 () * 0 + (μ 8 () * 0 + (μ 13 () * 1 + (μ 14 () * 0 + (μ 1 () * 1 + (μ 4 () * 0 +
        (μ 10 () * 0 + (μ 12 () * 0 + 0))))))) = 0 := A [0] (by decide)
      have b1 : μ 0 () * 0 + (μ 8 () * 0 + (μ 13 () * 0 + (μ 14 () * 1 + (μ 1 () * 0 + (μ 4 () * 0 +
        (μ 10 () * 1 + (μ 12 () * 0 + 0))))))) = 0 := A [1] (by decide)
      have b2 : μ 0 () * 0 + (μ 8 () * 0 + (μ 13 () * 1 + (μ 14 () * 1 + (μ 1 () * 0 + (μ 4 () * 1 +
        (μ 10 () * 0 + (μ 12 () * 1 + 0))))))) = 0 := A [2] (by decide)
      have b3 : μ 0 () * 0 + (μ 8 () * 1 + (μ 13 () * 1 + (μ 14 () * 1 + (μ 1 () * 0 + (μ 4 () * 0 +
        (μ 10 () * 1 + (μ 12 () * 1 + 0))))))) = 0 := A [3] (by decide)
      exact ⟨fun p => μ p (), ⟨by omega, by omega, by omega, by omega, by omega⟩, fun p _ () => (Int.one_mul _).symm⟩
  | n+1, μ, A => by
      have d := ann_down A
      obtain ⟨m, B, h⟩ := complete n _ d.1
      refine ⟨m, B, fun p hp ⟨b, u⟩ => ?_⟩
      have f : μ p (false, u) = chi n u * m p := h p hp u
      have s : 1 * μ p (true, u) + 1 * μ p (false, u) = 0 := rank_full n _ d.2 p hp u
      cases b
      · exact f
      · show _ = - chi n u * m p
        rw [Int.neg_mul]; omega

/-- An obstruction of the two-label table: a nonzero order-k weight that agrees in sign with the labels. -/
structure Obst (n : Nat) (μ : Nat → Cube n → Int) : Prop where
  ann : Ann (n+1) (arrF n μ)
  sign : ∀ p ∈ S8, ∀ u, 0 ≤ (sg p * chi n u) * μ p u
  some : ∃ p ∈ S8, ∃ u, μ p u ≠ 0

theorem chi_cz : ∀ n, chi n (cz n) = 1
  | 0 => rfl
  | n+1 => chi_cz n

/-- **Packing number one.** Any two obstructions share an observation. -/
theorem packing_one (n) {μ ν : Nat → Cube n → Int} (O : Obst n μ) (O' : Obst n ν) :
    ∃ p ∈ S8, ∃ u, μ p u ≠ 0 ∧ ν p u ≠ 0 := by
  have red : ∀ {μ}, Obst n μ → ∃ m : Nat → Int, Base m ∧ (∀ p ∈ S8, μ p (cz n) = m p) ∧
      (0 ≤ m 0 ∧ 0 ≤ m 8 ∧ 0 ≤ m 13 ∧ 0 ≤ m 14) ∧ (m 1 ≤ 0 ∧ m 4 ≤ 0 ∧ m 10 ≤ 0 ∧ m 12 ≤ 0) ∧
      (0 < m 13 ∨ 0 < m 8 ∨ m 4 < 0) := by
    intro μ O
    obtain ⟨m, B, h⟩ := complete n μ O.ann
    have z : ∀ p ∈ S8, μ p (cz n) = m p := fun p hp => by rw [h p hp, chi_cz, Int.one_mul]
    have s : ∀ p ∈ S8, 0 ≤ (sg p * 1) * m p := fun p hp => by
      have := O.sign p hp (cz n)
      rwa [z p hp, chi_cz] at this
    have s0 : 0 ≤ 1 * m 0 := s 0 (by decide)
    have s8 : 0 ≤ 1 * m 8 := s 8 (by decide)
    have s13 : 0 ≤ 1 * m 13 := s 13 (by decide)
    have s14 : 0 ≤ 1 * m 14 := s 14 (by decide)
    have s1 : 0 ≤ -1 * m 1 := s 1 (by decide)
    have s4 : 0 ≤ -1 * m 4 := s 4 (by decide)
    have s10 : 0 ≤ -1 * m 10 := s 10 (by decide)
    have s12 : 0 ≤ -1 * m 12 := s 12 (by decide)
    refine ⟨m, B, z, ⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega, by omega⟩, ?_⟩
    by_cases c1 : 0 < m 13
    · exact Or.inl c1
    by_cases c2 : 0 < m 8
    · exact Or.inr (Or.inl c2)
    by_cases c3 : m 4 < 0
    · exact Or.inr (Or.inr c3)
    exfalso
    obtain ⟨p, hp, u, nz⟩ := O.some
    apply nz
    have := B.all; have := B.b0; have := B.b1; have := B.b2; have := B.b3
    have mz : m p = 0 := by
      simp only [S8, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with e | e | e | e | e | e | e | e <;> rw [e] <;> omega
    rw [h p hp, mz, Int.mul_zero]
  obtain ⟨m, B, z, sp, sn, c⟩ := red O
  obtain ⟨m', B', z', sp', sn', c'⟩ := red O'
  have := B.all; have := B.b0; have := B.b1; have := B.b2; have := B.b3
  have := B'.all; have := B'.b0; have := B'.b1; have := B'.b2; have := B'.b3
  have fin : ∀ p ∈ S8, m p ≠ 0 → m' p ≠ 0 → ∃ p ∈ S8, ∃ u, μ p u ≠ 0 ∧ ν p u ≠ 0 := fun p hp a b =>
    ⟨p, hp, cz n, by rw [z p hp]; exact a, by rw [z' p hp]; exact b⟩
  rcases c with c | c | c <;> rcases c' with c' | c' | c'
  · exact fin 13 (by decide) (by omega) (by omega)
  · exact fin 12 (by decide) (by omega) (by omega)
  · exact fin 0 (by decide) (by omega) (by omega)
  · exact fin 12 (by decide) (by omega) (by omega)
  · exact fin 8 (by decide) (by omega) (by omega)
  · exact fin 10 (by decide) (by omega) (by omega)
  · exact fin 0 (by decide) (by omega) (by omega)
  · exact fin 10 (by decide) (by omega) (by omega)
  · exact fin 4 (by decide) (by omega) (by omega)

/-! ### The three squares -/
/-- Square 1 is +0, +13, -1, -12. Square 2 is +8, +14, -10, -12. Square 3 is +0, +14, -4, -10. -/
def sq : Nat → List Nat
  | 0 => [0, 13, 1, 12]
  | 1 => [8, 14, 10, 12]
  | _ => [0, 14, 4, 10]
def sqW (s : Nat) (n : Nat) (p : Nat) (u : Cube n) : Int := if p ∈ sq s then sg p * chi n u else 0

theorem arrF_neg : ∀ n (μ : Nat → Cube n → Int),
    arrF n (fun p u => - μ p u) = (arrF n μ).map (fun a => (-a.1, a.2))
  | 0, μ => by show S8.map _ = (S8.map _).map _; rw [List.map_map]; rfl
  | n+1, μ => by
      unfold arrF
      rw [List.map_append, arrF_neg n (fun p u => μ p (true, u)), arrF_neg n (fun p u => μ p (false, u))]
      unfold stp
      rw [List.map_map, List.map_map, List.map_map, List.map_map]; rfl

theorem sq_ann (s : Nat) (hs : s < 3) : ∀ n, Ann (n+1) (arrF n (sqW s n))
  | 0 => by
      have : ∀ s, s < 3 → Ann 1 (arrF 0 (sqW s 0)) := by
        intro s hs
        have fin : ∀ s, s < 3 → ∀ (i : Fin 4) (b : Bool), sm (side i.val b (arrF 0 (sqW s 0))) = 0 := by decide
        have tot : ∀ s, s < 3 → sm (arrF 0 (sqW s 0)) = 0 := by decide
        have low : ∀ a ∈ arrF 0 (sqW s 0), ∀ i, 4 ≤ i → a.2 i = false := by
          intro a ha i hi
          obtain ⟨p, hp, u, rfl⟩ := (mem_arrF 0 _ a).1 ha
          exact pnt_high 0 p hp u i hi
        refine ⟨tot s hs, fun i b => ?_⟩
        by_cases c : i < 4
        · exact fin s hs ⟨i, c⟩ b
        · have z := side_all (fun a ha => low a ha i (by omega))
          cases b
          · show sm _ = 0
            rw [z.1]; exact tot s hs
          · show sm _ = 0
            rw [z.2]; rfl
      exact this s hs
  | n+1 => by
      have ih := sq_ann s hs n
      have neg : (fun p u => sqW s (n+1) p (true, u)) = fun p u => - sqW s n p u := by
        funext p u
        unfold sqW
        split
        · show sg p * - chi n u = _
          rw [Int.mul_neg]
        · rfl
      have e : arrF (n+1) (sqW s (n+1)) = dbl (4+n) (arrF n (fun p u => - sqW s n p u)) := by
        show stp _ true (arrF n (fun p u => sqW s (n+1) p (true, u))) ++ stp _ false (arrF n (sqW s n)) = _
        rw [neg]
        unfold dbl
        rw [stp_eq]
        congr 1
        rw [arrF_neg]
        unfold lft stp
        rw [List.map_map]
        exact List.map_congr_left (fun a _ => by
          show (a.1, _) = (-1 * -a.1, _)
          rw [show -1 * -a.1 = a.1 by omega])
      rw [e]
      refine ann_dbl _ _ _ ?_
      rw [ann_iff_dot] at ih ⊢
      intro S hS
      have := dotF_lin (-1) 0 n (sqW s n) (sqW s n) (mon S)
      rw [ih S hS] at this
      rw [show (fun p u => - sqW s n p u) = fun p u => -1 * sqW s n p u + 0 * sqW s n p u from by
        funext p u; omega, this]; rfl

/-- Each square is an obstruction, for every k. -/
theorem sq_obst (s n : Nat) (hs : s < 3) : Obst n (sqW s n) := by
  have sq1 : ∀ p, sg p = 1 ∨ sg p = -1 := fun p => by unfold sg; split <;> first | exact Or.inl rfl | exact Or.inr rfl
  have one : ∀ p u, (sg p * chi n u) * (sg p * chi n u) = 1 := fun p u => by
    rcases sq1 p with a | a <;> rcases chi_sq n u with b | b <;> rw [a, b] <;> rfl
  refine ⟨sq_ann s hs n, fun p _ u => ?_, ?_⟩
  · unfold sqW; split
    · rw [one]; decide
    · rw [Int.mul_zero]; exact Int.le_refl 0
  · have h : ∀ s, s < 3 → ∃ p ∈ S8, p ∈ sq s := by decide
    obtain ⟨p, hp, hq⟩ := h s hs
    refine ⟨p, hp, cz n, fun z => ?_⟩
    unfold sqW at z
    rw [ite_eq_left hq] at z
    have := one p (cz n)
    rw [z] at this; exact absurd this (by decide)

/-- The squares meet in pairs and have no common point. -/
theorem sq_meet : (12 ∈ sq 0 ∧ 12 ∈ sq 1) ∧ (0 ∈ sq 0 ∧ 0 ∈ sq 2) ∧ (10 ∈ sq 1 ∧ 10 ∈ sq 2) ∧
    ∀ p ∈ S8, ¬ (p ∈ sq 0 ∧ p ∈ sq 1 ∧ p ∈ sq 2) := by decide

/-! ### Two errors are necessary -/
/-- The errors of a score difference g on the table: atoms whose label is not strictly matched. -/
def errs (n : Nat) (g : Poly Nat) : Arr Nat := (table n).filter (fun a => decide (a.1 * ev g a.2 ≤ 0))

theorem sum_nonpos {α : Type} (f : α → Int) : ∀ P : List α, (P.map f).sum = 0 → (∃ x ∈ P, f x ≠ 0 ∨ True) →
    ∃ x ∈ P, f x ≤ 0
  | [], _, ⟨_, h, _⟩ => absurd h List.not_mem_nil
  | [a], e, _ => ⟨a, .head _, by rw [List.map_cons, List.sum_cons] at e; have e : f a + 0 = 0 := e; omega⟩
  | a :: b :: P, e, _ => by
      by_cases h : f a ≤ 0
      · exact ⟨a, .head _, h⟩
      · have go : ∀ P : List α, (P.map f).sum < 0 → ∃ x ∈ P, f x ≤ 0 := by
          intro P
          induction P with
          | nil => intro h; exact absurd h (Int.lt_irrefl 0)
          | cons c P ih =>
            intro h
            rw [List.map_cons, List.sum_cons] at h
            by_cases k : f c ≤ 0
            · exact ⟨c, .head _, k⟩
            · obtain ⟨x, hx, k'⟩ := ih (by omega)
              exact ⟨x, .tail _ hx, k'⟩
        rw [List.map_cons, List.sum_cons] at e
        obtain ⟨x, hx, k⟩ := go (b :: P) (by omega)
        exact ⟨x, .tail _ hx, k⟩

/-- Every order-k score errs somewhere on every square. -/
theorem sq_error (s n : Nat) (hs : s < 3) (g : Poly Nat) (hg : Order (n+1) g) :
    ∃ p ∈ S8, p ∈ sq s ∧ ∃ u, (sg p * chi n u, pnt n p u) ∈ errs n g := by
  have z := dot_poly (sq_ann s hs n) g hg
  have key : ∃ a ∈ arrF n (sqW s n), a.1 ≠ 0 ∧ a.1 * ev g a.2 ≤ 0 := by
    have O := sq_obst s n hs
    obtain ⟨p, hp, u, nz⟩ := O.some
    have m : (sqW s n p u, pnt n p u) ∈ arrF n (sqW s n) := (mem_arrF n _ _).2 ⟨p, hp, u, rfl⟩
    have z' : dot (supp (arrF n (sqW s n))) (ev g) = 0 := by rw [dot_supp]; exact z
    obtain ⟨a, ha, h⟩ := sum_nonpos (fun a : Int × (Nat → Bool) => a.1 * ev g a.2) _ z'
      ⟨_, mem_supp.2 ⟨m, nz⟩, Or.inr trivial⟩
    exact ⟨a, (mem_supp.1 ha).1, (mem_supp.1 ha).2, h⟩
  obtain ⟨a, ha, nz, le⟩ := key
  obtain ⟨p, hp, u, rfl⟩ := (mem_arrF n _ a).1 ha
  have nz : sqW s n p u ≠ 0 := nz
  have le : sqW s n p u * ev g (pnt n p u) ≤ 0 := le
  by_cases q : p ∈ sq s
  · refine ⟨p, hp, q, u, List.mem_filter.2 ⟨(mem_arrF n _ _).2 ⟨p, hp, u, rfl⟩, decide_eq_true ?_⟩⟩
    unfold sqW at le
    rwa [ite_eq_left q] at le
  · unfold sqW at nz
    exact absurd (ite_eq_right q) nz

theorem bits_inj : ∀ p ∈ S8, ∀ q ∈ S8, (bits p 0 = bits q 0 ∧ bits p 1 = bits q 1 ∧ bits p 2 = bits q 2 ∧ bits p 3 = bits q 3) → p = q := by
  decide

/-- **Theorem 4, lower bound.** For every k ≥ 1 each score difference of order k makes at least two
errors on the table, although no two obstructions are disjoint. -/
theorem two_needed (n) (g : Poly Nat) (hg : Order (n+1) g) : 2 ≤ (errs n g).length := by
  obtain ⟨p0, h0, q0, u0, m0⟩ := sq_error 0 n (by decide) g hg
  obtain ⟨p1, h1, q1, u1, m1⟩ := sq_error 1 n (by decide) g hg
  obtain ⟨p2, h2, q2, u2, m2⟩ := sq_error 2 n (by decide) g hg
  match e : errs n g with
  | [] => rw [e] at m0; exact absurd m0 List.not_mem_nil
  | [a] =>
    exfalso
    rw [e] at m0 m1 m2
    have o : ∀ {x}, x ∈ [a] → x = a := fun h => by
      rcases List.mem_cons.1 h with r | r
      · exact r
      · exact absurd r List.not_mem_nil
    have same : ∀ {p q u v}, p ∈ S8 → q ∈ S8 → pnt n p u = pnt n q v → p = q := fun {p q u v} hp hq h =>
      bits_inj p hp q hq ⟨by rw [← pnt_low n p u 0 (by decide), h, pnt_low n q v 0 (by decide)],
        by rw [← pnt_low n p u 1 (by decide), h, pnt_low n q v 1 (by decide)],
        by rw [← pnt_low n p u 2 (by decide), h, pnt_low n q v 2 (by decide)],
        by rw [← pnt_low n p u 3 (by decide), h, pnt_low n q v 3 (by decide)]⟩
    have e1 := same h0 h1 (congrArg Prod.snd ((o m0).trans (o m1).symm))
    have e2 := same h0 h2 (congrArg Prod.snd ((o m0).trans (o m2).symm))
    rw [← e1] at q1
    rw [← e2] at q2
    exact sq_meet.2.2.2 p0 h0 ⟨q0, q1, q2⟩
  | _ :: _ :: _ => exact Nat.le_add_left 2 _

/-! ### Two errors suffice -/
/-- Parity of the lifted bits as a polynomial: the product of 1-2x over them. -/
def chiP : Nat → Poly Nat
  | 0 => [(1, [])]
  | n+1 => pmul [(1, []), (-2, [4+n])] (chiP n)
/-- Parity minus 2^n times the indicator of the zero corner. The top terms cancel. -/
def diffP : Nat → Poly Nat
  | 0 => []
  | n+1 => pmul [(2, []), (-2, [4+n])] (diffP n) ++ pmul [(-1, [])] (chiP n)
/-- -3 + 2a + 2b + 2c in the first three bits. -/
def linP : Poly Nat := [(-3, []), (2, [0]), (2, [1]), (2, [2])]
/-- 4(1 - a - b - c + ac + bc). -/
def quaP : Poly Nat := [(4, []), (-4, [0]), (-4, [1]), (-4, [2]), (4, [0, 2]), (4, [1, 2])]
/-- **The explicit score** χ(z)(-3+2a+2b+2c) + 4(1-a-b-c+ac+bc)(χ(z) - 2^(k-1)[z=0]). -/
def best (n : Nat) : Poly Nat := pmul (chiP n) linP ++ pmul quaP (diffP n)

/-- Indicator of the all-false corner. -/
def zc : (n : Nat) → Cube n → Bool
  | 0, _ => true
  | n+1, u => !u.1 && zc n u.2

theorem ev_pnt_skip (n p) (b : Bool) (u : Cube n) (P : Poly Nat) (h : ∀ m ∈ P, ∀ i ∈ m.2, i < 4 + n) :
    ev P (pnt (n+1) p (b, u)) = ev P (pnt n p u) := by
  induction P with
  | nil => rfl
  | cons m P ih =>
    rw [ev_cons, ev_cons, ih (fun a ha => h a (.tail _ ha)),
      mon_agree m.2 (fun i hi => show pnt (n+1) p (b, u) i = pnt n p u i from
        ite_eq_right (show ¬ i = 4 + n by have := h m (.head _) i hi; omega))]

theorem vars_pmul {B : Nat} : ∀ {P Q : Poly Nat}, (∀ m ∈ P, ∀ i ∈ m.2, i < B) → (∀ m ∈ Q, ∀ i ∈ m.2, i < B) →
    ∀ m ∈ pmul P Q, ∀ i ∈ m.2, i < B
  | [], _, _, _, _, h, _, _ => absurd h List.not_mem_nil
  | a :: P, Q, hP, hQ, m, h, i, hi => by
      rcases List.mem_append.1 h with h | h
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
        rcases List.mem_append.1 hi with hi | hi
        · exact hP a (.head _) i hi
        · exact hQ c hc i hi
      · exact vars_pmul (fun m hm => hP m (.tail _ hm)) hQ m h i hi

theorem vars_two (c d : Int) (n) : ∀ m ∈ ([(c, []), (d, [4+n])] : Poly Nat), ∀ i ∈ m.2, i < 4 + (n+1) := by
  intro m hm i hi
  rcases List.mem_cons.1 hm with e | hm
  · rw [e] at hi; exact absurd hi List.not_mem_nil
  · rcases List.mem_cons.1 hm with e | hm
    · rw [e] at hi
      rcases List.mem_cons.1 hi with e | hi
      · omega
      · exact absurd hi List.not_mem_nil
    · exact absurd hm List.not_mem_nil

theorem vars_chiP : ∀ n, ∀ m ∈ chiP n, ∀ i ∈ m.2, i < 4 + n
  | 0, m, hm, i, hi => by
      rcases List.mem_cons.1 hm with e | hm
      · rw [e] at hi; exact absurd hi List.not_mem_nil
      · exact absurd hm List.not_mem_nil
  | n+1, m, hm, i, hi => vars_pmul (vars_two _ _ n)
      (fun m hm i hi => Nat.lt_succ_of_lt (vars_chiP n m hm i hi)) m hm i hi

theorem vars_diffP : ∀ n, ∀ m ∈ diffP n, ∀ i ∈ m.2, i < 4 + n
  | 0, _, hm, _, _ => absurd hm List.not_mem_nil
  | n+1, m, hm, i, hi => by
      rcases List.mem_append.1 hm with h | h
      · exact vars_pmul (vars_two _ _ n) (fun m hm i hi => Nat.lt_succ_of_lt (vars_diffP n m hm i hi)) m h i hi
      · refine vars_pmul (P := [(-1, [])]) (fun a ha j hj => ?_) (fun m hm i hi => Nat.lt_succ_of_lt (vars_chiP n m hm i hi)) m h i hi
        rcases List.mem_cons.1 ha with e | ha
        · rw [e] at hj; exact absurd hj List.not_mem_nil
        · exact absurd ha List.not_mem_nil

theorem ev_two (c d : Int) (i : Nat) (x : Nat → Bool) : ev [(c, []), (d, [i])] x = c + d * (if x i then 1 else 0) := by
  show c * 1 + (d * ((if x i then 1 else 0) * 1) + 0) = _
  rw [Int.mul_one, Int.mul_one, Int.add_zero]

theorem ev_chiP : ∀ n p (u : Cube n), ev (chiP n) (pnt n p u) = chi n u
  | 0, _, _ => rfl
  | n+1, p, (b, u) => by
      show ev (pmul _ _) _ = _
      rw [ev_pmul, ev_two, ev_pnt_skip n p b u _ (vars_chiP n), ev_chiP n p u,
        show pnt (n+1) p (b, u) (4+n) = b from ite_eq_left rfl]
      cases b
      · show (1 + -2 * 0) * chi n u = chi n u
        omega
      · show (1 + -2 * 1) * chi n u = - chi n u
        omega

theorem ev_diffP : ∀ n p (u : Cube n), ev (diffP n) (pnt n p u) = chi n u - (if zc n u then 2^n else 0)
  | 0, _, _ => rfl
  | n+1, p, (b, u) => by
      show ev (_ ++ _) _ = _
      rw [ev_append, ev_pmul, ev_pmul, ev_two, ev_pnt_skip n p b u _ (vars_chiP n), ev_chiP n p u,
        ev_pnt_skip n p b u _ (vars_diffP n), ev_diffP n p u,
        show pnt (n+1) p (b, u) (4+n) = b from ite_eq_left rfl]
      have e : ev [((-1 : Int), ([] : List Nat))] (pnt (n+1) p (b, u)) = -1 := rfl
      rw [e]
      cases b
      · show (2 + -2 * 0) * (chi n u - _) + -1 * chi n u = chi n u - (if zc n u then 2^(n+1) else 0)
        cases zc n u
        · show (2 + -2 * 0) * (chi n u - 0) + -1 * chi n u = chi n u - 0
          omega
        · show (2 + -2 * 0) * (chi n u - 2^n) + -1 * chi n u = chi n u - 2^(n+1)
          rw [Int.pow_succ]; omega
      · show (2 + -2 * 1) * (chi n u - _) + -1 * chi n u = - chi n u - 0
        rw [show (2 + -2 * 1 : Int) = 0 from rfl, Int.zero_mul]; omega

theorem len_chiP : ∀ n, ∀ m ∈ chiP n, m.2.length ≤ n
  | 0 => by decide
  | n+1 => fun m hm => by
      obtain ⟨b, hb, c, hc, e⟩ := mem_pmul hm
      have h : ∀ b ∈ ([(1, []), (-2, [4+n])] : Poly Nat), b.2.length ≤ 1 := by
        intro b hb
        rcases List.mem_cons.1 hb with e | hb
        · rw [e]; exact Nat.zero_le 1
        · rcases List.mem_cons.1 hb with e | hb
          · rw [e]; exact Nat.le_refl 1
          · exact absurd hb List.not_mem_nil
      have := h b hb
      have := len_chiP n c hc
      omega

theorem len_diffP : ∀ n, ∀ m ∈ diffP n, m.2.length < n
  | 0 => fun _ hm => absurd hm List.not_mem_nil
  | n+1 => fun m hm => by
      rcases List.mem_append.1 hm with h | h
      · obtain ⟨b, hb, c, hc, e⟩ := mem_pmul h
        have h : ∀ b ∈ ([(2, []), (-2, [4+n])] : Poly Nat), b.2.length ≤ 1 := by
          intro b hb
          rcases List.mem_cons.1 hb with e | hb
          · rw [e]; exact Nat.zero_le 1
          · rcases List.mem_cons.1 hb with e | hb
            · rw [e]; exact Nat.le_refl 1
            · exact absurd hb List.not_mem_nil
        have := h b hb
        have := len_diffP n c hc
        omega
      · obtain ⟨b, hb, c, hc, e⟩ := mem_pmul h
        have h : ∀ b ∈ ([(-1, [])] : Poly Nat), b.2.length = 0 := by decide
        have := h b hb
        have := len_chiP n c hc
        omega

/-- The explicit score has interaction order k = n+1. -/
theorem best_order (n) : Order (n+1) (best n) := by
  intro m hm
  rcases List.mem_append.1 hm with h | h
  · obtain ⟨b, hb, c, hc, e⟩ := mem_pmul h
    have q : ∀ c ∈ linP, c.2.length ≤ 1 := by decide
    have := len_chiP n b hb
    have := q c hc
    omega
  · obtain ⟨b, hb, c, hc, e⟩ := mem_pmul h
    have q : ∀ b ∈ quaP, b.2.length ≤ 2 := by decide
    have := q b hb
    have := len_diffP n c hc
    omega

/-- Count table entries that satisfy a test on (p, u). -/
def cnt : (n : Nat) → (Nat → Cube n → Bool) → Nat
  | 0, r => (S8.filter (fun p => r p ())).length
  | n+1, r => cnt n (fun p u => r p (true, u)) + cnt n (fun p u => r p (false, u))

theorem cnt_eq : ∀ n (μ : Nat → Cube n → Int) (T : Int × (Nat → Bool) → Bool),
    ((arrF n μ).filter T).length = cnt n (fun p u => T (μ p u, pnt n p u))
  | 0, μ, T => by
      show ((S8.map _).filter T).length = _
      rw [List.filter_map, List.length_map]; rfl
  | n+1, μ, T => by
      unfold arrF
      rw [List.filter_append, List.length_append]
      unfold stp
      rw [List.filter_map, List.filter_map, List.length_map, List.length_map, cnt_eq n, cnt_eq n]; rfl

theorem cnt_congr : ∀ n (r t : Nat → Cube n → Bool), (∀ p ∈ S8, ∀ u, r p u = t p u) → cnt n r = cnt n t
  | 0, r, t, h => by
      show (S8.filter _).length = (S8.filter _).length
      rw [List.filter_congr (fun p hp => h p hp ())]
  | n+1, r, t, h => by
      show cnt n _ + cnt n _ = cnt n _ + cnt n _
      rw [cnt_congr n _ _ (fun p hp u => h p hp (true, u)), cnt_congr n _ _ (fun p hp u => h p hp (false, u))]

theorem cnt_corner (t : Nat → Bool) : ∀ n, cnt n (fun p u => zc n u && t p) = (S8.filter t).length
  | 0 => rfl
  | n+1 => by
      have z : ∀ n, cnt n (fun _ _ => false) = 0 := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => show cnt n (fun _ _ => false) + cnt n (fun _ _ => false) = 0; rw [ih]
      show cnt n (fun _ _ => false) + cnt n (fun p u => zc n u && t p) = _
      rw [z, cnt_corner t n, Nat.zero_add]

theorem chi_corner : ∀ n (u : Cube n), zc n u = true → chi n u = 1
  | 0, _, _ => rfl
  | n+1, (false, u), h => chi_corner n u h
  | _+1, (true, _), h => absurd h (by intro h; exact Bool.noConfusion h)

/-- **Theorem 4, upper bound.** For every k ≥ 1 the explicit score makes exactly two errors. -/
theorem two_enough (n) : (errs n (best n)).length = 2 := by
  unfold errs table
  rw [cnt_eq, cnt_congr n _ (fun p u => zc n u && (p == 0 || p == 8)), cnt_corner]
  · decide
  intro p hp u
  have low : ∀ P : Poly Nat, (∀ m ∈ P, ∀ i ∈ m.2, i < 4) → ev P (pnt n p u) = ev P (bits p) := by
    intro P
    induction P with
    | nil => intro _; rfl
    | cons m P ih =>
      intro h
      rw [ev_cons, ev_cons, ih (fun a ha => h a (.tail _ ha)),
        mon_agree m.2 (fun i hi => pnt_low n p u i (h m (.head _) i hi))]
  show decide (sg p * chi n u * ev (best n) (pnt n p u) ≤ 0) = _
  unfold best
  rw [ev_append, ev_pmul, ev_pmul, ev_chiP, ev_diffP, low linP (by decide), low quaP (by decide)]
  have tp : (1 : Int) ≤ 2^n := by
    have := Nat.two_pow_pos n
    have e : ((2^n : Nat) : Int) = 2^n := by rw [Int.natCast_pow]; rfl
    omega
  generalize (2 : Int)^n = T at tp
  have vals : ∀ p ∈ S8, (sg p = 1 ∧ ev linP (bits p) = -3 ∧ ev quaP (bits p) = 4 ∧ (p == 0 || p == 8) = true) ∨
      (sg p = 1 ∧ ev linP (bits p) = 1 ∧ ev quaP (bits p) = 0 ∧ (p == 0 || p == 8) = false) ∨
      (sg p = -1 ∧ ev linP (bits p) = -1 ∧ ev quaP (bits p) = 0 ∧ (p == 0 || p == 8) = false) := by decide
  cases z : zc n u
  · show _ = false
    refine decide_eq_false ?_
    rw [ite_eq_right (by decide)]
    rcases vals p hp with ⟨a, b, c, _⟩ | ⟨a, b, c, _⟩ | ⟨a, b, c, _⟩ <;> rw [a, b, c] <;>
      rcases chi_sq n u with s | s <;> rw [s] <;> decide
  · rw [chi_corner n u z, ite_eq_left rfl]
    rcases vals p hp with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;> rw [a, b, c, d]
    · exact decide_eq_true (by omega)
    · exact decide_eq_false (by omega)
    · exact decide_eq_false (by omega)

/-- **Theorem 4 for two score functions.** The table needs exactly two repairs at every order k ≥ 1, while
no two obstructions are disjoint. -/
theorem two_label (n) :
    (∀ s0 s1 : Poly Nat, Order (n+1) s0 → Order (n+1) s1 →
      2 ≤ ((table n).filter (fun a => decide (a.1 * (ev s1 a.2 - ev s0 a.2) ≤ 0))).length) ∧
    (∃ s0 s1 : Poly Nat, Order (n+1) s0 ∧ Order (n+1) s1 ∧
      ((table n).filter (fun a => decide (a.1 * (ev s1 a.2 - ev s0 a.2) ≤ 0))).length = 2) ∧
    (∀ μ ν, Obst n μ → Obst n ν → ∃ p ∈ S8, ∃ u, μ p u ≠ 0 ∧ ν p u ≠ 0) := by
  refine ⟨fun s0 s1 h0 h1 => ?_, ⟨[], best n, fun m hm => absurd hm List.not_mem_nil, best_order n, ?_⟩,
    fun _ _ a b => packing_one n a b⟩
  · have hg : Order (n+1) (s1 ++ pmul [(-1, [])] s0) := by
      intro m hm
      rcases List.mem_append.1 hm with h | h
      · exact h1 m h
      · obtain ⟨b, hb, c, hc, e⟩ := mem_pmul h
        have q : ∀ b ∈ ([(-1, [])] : Poly Nat), b.2.length = 0 := by decide
        have := q b hb
        have := h0 c hc
        omega
    have := two_needed n _ hg
    unfold errs at this
    rwa [show (fun a : Int × (Nat → Bool) => decide (a.1 * ev (s1 ++ pmul [(-1, [])] s0) a.2 ≤ 0))
        = fun a => decide (a.1 * (ev s1 a.2 - ev s0 a.2) ≤ 0) from funext (fun a => by
      rw [ev_append, ev_pmul, show ev [((-1 : Int), ([] : List Nat))] a.2 = -1 from rfl,
        show ev s1 a.2 + -1 * ev s0 a.2 = ev s1 a.2 - ev s0 a.2 by omega])] at this
  · have := two_enough n
    unfold errs at this
    rwa [show (fun a : Int × (Nat → Bool) => decide (a.1 * ev (best n) a.2 ≤ 0))
        = fun a => decide (a.1 * (ev (best n) a.2 - ev [] a.2) ≤ 0) from funext (fun a => by
      rw [show ev (best n) a.2 - ev [] a.2 = ev (best n) a.2 from Int.sub_zero _])] at this

/-- The table has 2^(k+2) different points on k+3 bits. -/
theorem table_size (n) : (table n).length = 2^(n+3) := by
  have h := cnt_eq n (fun p u => sg p * chi n u) (fun _ => true)
  rw [show ((arrF n fun p u => sg p * chi n u).filter fun _ => true) = arrF n (fun p u => sg p * chi n u) from
    List.filter_eq_self.2 (fun _ _ => rfl)] at h
  show (arrF n _).length = _
  rw [h]
  clear h
  induction n with
  | zero => rfl
  | succ n ih => show cnt n (fun _ _ => true) + cnt n (fun _ _ => true) = _; rw [ih, Nat.pow_succ 2 (n+3)]; omega
end I2
