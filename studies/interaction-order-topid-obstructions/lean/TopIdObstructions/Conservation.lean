/-
The conservation cone of Theorem 3. Token i has a win set w i and a signed array v i that is
nonnegative on its wins and nonpositive elsewhere. A solution is a nonnegative weighting of the
arrays whose sum vanishes at every point.

Solutions decompose over disjoint sink components of the exchange graph, each component carries one
ray, and all repair counts reduce to hitting each component once. Imports nothing beyond `Init`.
-/
namespace I2

/-! ### Finite sums and searches -/
def sumN : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => sumN n f + f n

theorem sumN_congr : ∀ n {f g : Nat → Int}, (∀ i, i < n → f i = g i) → sumN n f = sumN n g
  | 0, _, _, _ => rfl
  | n+1, _, _, h => by
      show sumN n _ + _ = sumN n _ + _
      rw [sumN_congr n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumN_lin (a b : Int) (f g : Nat → Int) : ∀ n,
    sumN n (fun i => a * f i + b * g i) = a * sumN n f + b * sumN n g
  | 0 => by simp [sumN]
  | n+1 => by
      show sumN n _ + (a * f n + b * g n) = a * (sumN n f + f n) + b * (sumN n g + g n)
      rw [sumN_lin a b f g n, Int.mul_add, Int.mul_add]; omega

theorem sumN_neg : ∀ n (f : Nat → Int), (∀ i, i < n → f i ≤ 0) →
    sumN n f ≤ 0 ∧ (sumN n f = 0 → ∀ i, i < n → f i = 0)
  | 0, _, _ => ⟨Int.le_refl 0, fun _ i hi => absurd hi (Nat.not_lt_zero i)⟩
  | n+1, f, h => by
      have p := sumN_neg n f (fun i hi => h i (Nat.lt_succ_of_lt hi))
      have q := h n (Nat.lt_succ_self n)
      refine ⟨by show sumN n f + f n ≤ 0; omega, fun e i hi => ?_⟩
      have e : sumN n f + f n = 0 := e
      by_cases c : i = n
      · rw [c]; omega
      · exact p.2 (by omega) i (by omega)

theorem list_neg {α : Type} (f : α → Int) : ∀ P : List α, (∀ x ∈ P, 0 ≤ f x) →
    0 ≤ (P.map f).sum ∧ ((P.map f).sum = 0 → ∀ x ∈ P, f x = 0)
  | [], _ => ⟨Int.le_refl 0, fun _ _ h => absurd h List.not_mem_nil⟩
  | a :: P, h => by
      have p := list_neg f P (fun x hx => h x (.tail _ hx))
      have q := h a (.head _)
      rw [List.map_cons, List.sum_cons]
      refine ⟨by omega, fun e x hx => ?_⟩
      rcases List.mem_cons.1 hx with r | r
      · rw [r]; omega
      · exact p.2 (by omega) x r

theorem sum_swap {α : Type} (n : Nat) (f : Nat → α → Int) : ∀ P : List α,
    (P.map (fun x => sumN n (fun i => f i x))).sum = sumN n (fun i => (P.map (f i)).sum)
  | [] => by
      show 0 = sumN n (fun _ => 0)
      induction n with
      | zero => rfl
      | succ n ih => show 0 = sumN n _ + 0; rw [← ih]; rfl
  | a :: P => by
      rw [List.map_cons, List.sum_cons, sum_swap n f P]
      have := sumN_lin 1 1 (fun i => f i a) (fun i => (P.map (f i)).sum) n
      rw [Int.one_mul, Int.one_mul] at this
      rw [← this]
      exact sumN_congr n (fun i _ => by rw [List.map_cons, List.sum_cons]; omega)

theorem search (p : Nat → Bool) : ∀ n, (∀ i, i < n → p i = false) ∨ ∃ i, i < n ∧ p i = true
  | 0 => Or.inl (fun i h => absurd h (Nat.not_lt_zero i))
  | n+1 => by
      rcases search p n with h | ⟨i, hi, e⟩
      · cases e : p n
        · refine Or.inl (fun i hi => ?_)
          by_cases c : i = n
          · rw [c]; exact e
          · exact h i (by omega)
        · exact Or.inr ⟨n, Nat.lt_succ_self n, e⟩
      · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, e⟩

/-! ### Rays, solutions and the exchange graph -/
section Cone
variable {X : Type}

/-- Arrays v i with disjoint win sets w i, the required signs, and total mass zero. -/
structure RaySys (N : Nat) (P : List X) (w : Nat → X → Bool) (v : Nat → X → Int) : Prop where
  disj : ∀ x ∈ P, ∀ i j, i < N → j < N → w i x = true → w j x = true → i = j
  inside : ∀ x ∈ P, ∀ i, i < N → w i x = true → 0 ≤ v i x
  outside : ∀ x ∈ P, ∀ i, i < N → w i x = false → v i x ≤ 0
  mass : ∀ i, i < N → (P.map (v i)).sum = 0

/-- Nonnegative weights on nonzero arrays with pointwise conservation. -/
structure Sol (N : Nat) (P : List X) (v : Nat → X → Int) (l : Nat → Int) : Prop where
  nn : ∀ i, i < N → 0 ≤ l i
  ray : ∀ i, i < N → 0 < l i → ∃ x ∈ P, v i x ≠ 0
  zero : ∀ x ∈ P, sumN N (fun i => l i * v i x) = 0

/-- Exchange edge: i is negative at a point where j is positive. -/
def Edge (P : List X) (v : Nat → X → Int) (i j : Nat) : Prop := ∃ x ∈ P, v i x < 0 ∧ 0 < v j x

def edgeB (P : List X) (v : Nat → X → Int) (i j : Nat) : Bool :=
  P.any (fun x => decide (v i x < 0) && decide (0 < v j x))

theorem edgeB_iff (P : List X) (v i j) : edgeB P v i j = true ↔ Edge P v i j := by
  unfold edgeB Edge
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x, hx, h⟩
    have h := Bool.and_eq_true_iff.1 h
    exact ⟨x, hx, of_decide_eq_true h.1, of_decide_eq_true h.2⟩
  · rintro ⟨x, hx, a, b⟩
    exact ⟨x, hx, Bool.and_eq_true_iff.2 ⟨decide_eq_true a, decide_eq_true b⟩⟩

variable {N : Nat} {P : List X} {w : Nat → X → Bool} {v : Nat → X → Int}

namespace RaySys

theorem win (R : RaySys N P w v) {x} (hx : x ∈ P) {j} (hj : j < N) (h : 0 < v j x) : w j x = true := by
  cases e : w j x
  · have := R.outside x hx j hj e; omega
  · rfl

theorem others (R : RaySys N P w v) {x} (hx : x ∈ P) {i j} (hi : i < N) (hj : j < N) (h : 0 < v j x)
    (ne : i ≠ j) : v i x ≤ 0 := by
  apply R.outside x hx i hi
  cases e : w i x
  · rfl
  · exact absurd (R.disj x hx i j hi hj e (R.win hx hj h)) ne

end RaySys

theorem pos_factor {a b : Int} (ha : 0 ≤ a) (h : 0 < a * b) : 0 < a ∧ 0 < b := by
  have a0 : a ≠ 0 := fun e => by rw [e, Int.zero_mul] at h; omega
  have ap : 0 < a := by omega
  exact ⟨ap, Int.pos_of_mul_pos_right (by omega : 0 < a * b) ap⟩

namespace Sol

/-- Conservation: a point where an active token is negative is won by an active token. -/
theorem no_leak {l} (S : Sol N P v l) {i} (hi : i < N) (li : 0 < l i) {x} (hx : x ∈ P) (h : v i x < 0) :
    ∃ j, j < N ∧ 0 < l j ∧ 0 < v j x := by
  rcases search (fun j => decide (0 < l j * v j x)) N with a | ⟨j, hj, e⟩
  · exfalso
    have z := (sumN_neg N (fun j => l j * v j x) (fun j hj => by
      have := of_decide_eq_false (a j hj); omega)).2 (S.zero x hx) i hi
    have := Int.mul_neg_of_pos_of_neg li h
    omega
  · have := pos_factor (S.nn j hj) (of_decide_eq_true e)
    exact ⟨j, hj, this.1, this.2⟩

/-- The support of a solution is closed under exchange edges. -/
theorem closed {l} (R : RaySys N P w v) (S : Sol N P v l) {i j} (hi : i < N) (hj : j < N) (li : 0 < l i)
    (e : Edge P v i j) : 0 < l j := by
  obtain ⟨x, hx, a, b⟩ := e
  obtain ⟨m, hm, lm, vm⟩ := S.no_leak hi li hx a
  have : m = j := R.disj x hx m j hm hj (R.win hx hm vm) (R.win hx hj b)
  rw [← this]; exact lm

/-- **Decomposition.** Restricting a solution to an edge-closed set of tokens gives a solution. -/
theorem restrict {l} (R : RaySys N P w v) (S : Sol N P v l) (Q : Nat → Bool)
    (cl : ∀ i j, i < N → j < N → Q i = true → 0 < l i → Edge P v i j → Q j = true) :
    Sol N P v (fun i => if Q i then l i else 0) := by
  have nn : ∀ i, i < N → 0 ≤ (if Q i then l i else 0) := fun i hi => by
    cases Q i
    · exact Int.le_refl 0
    · exact S.nn i hi
  have point : ∀ x ∈ P, 0 ≤ sumN N (fun i => (if Q i then l i else 0) * v i x) := by
    intro x hx
    rcases search (fun j => decide (0 < l j * v j x)) N with a | ⟨j, hj, e⟩
    · have z := (sumN_neg N (fun j => l j * v j x) (fun j hj => by
        have := of_decide_eq_false (a j hj); omega)).2 (S.zero x hx)
      rw [sumN_congr N (g := fun _ => 0) (fun i hi => by
        cases Q i
        · exact Int.zero_mul _
        · exact z i hi)]
      have := sumN_lin 0 0 (fun _ => 0) (fun _ => 0) N
      have e0 : sumN N (fun _ => 0) = 0 := by simpa using this
      rw [e0]; exact Int.le_refl 0
    · have p := pos_factor (S.nn j hj) (of_decide_eq_true e)
      cases q : Q j
      · -- the winner is outside Q: every member of Q is silent here
        rw [sumN_congr N (g := fun _ => 0) (fun i hi => by
          cases qi : Q i
          · exact Int.zero_mul _
          · show l i * v i x = 0
            have ne : i ≠ j := fun e => by rw [e, q] at qi; exact absurd qi (by decide)
            have le := R.others hx hi hj p.2 ne
            by_cases li : 0 < l i
            · by_cases vz : v i x = 0
              · rw [vz, Int.mul_zero]
              · have := cl i j hi hj qi li ⟨x, hx, by omega, p.2⟩
                rw [q] at this; exact absurd this (by decide)
            · have := S.nn i hi
              rw [show l i = 0 by omega, Int.zero_mul])]
        have := sumN_lin 0 0 (fun _ => 0) (fun _ => 0) N
        have e0 : sumN N (fun _ => 0) = 0 := by simpa using this
        rw [e0]; exact Int.le_refl 0
      · -- the winner is inside Q: the complement only contributes negatively
        have c := (sumN_neg N (fun i => (if Q i then 0 else l i) * v i x) (fun i hi => by
          cases qi : Q i
          · show l i * v i x ≤ 0
            have ne : i ≠ j := fun e => by rw [e, q] at qi; exact absurd qi (by decide)
            exact Int.mul_nonpos_of_nonneg_of_nonpos (S.nn i hi) (R.others hx hi hj p.2 ne)
          · show 0 * _ ≤ 0
            rw [Int.zero_mul]; exact Int.le_refl 0)).1
        have t := sumN_lin 1 1 (fun i => (if Q i then l i else 0) * v i x) (fun i => (if Q i then 0 else l i) * v i x) N
        rw [sumN_congr N (g := fun i => l i * v i x) (fun i _ => by
          cases Q i
          · show 1 * (0 * _) + 1 * (l i * _) = _
            rw [Int.zero_mul]; omega
          · show 1 * (l i * _) + 1 * (0 * _) = _
            rw [Int.zero_mul]; omega), S.zero x hx] at t
        omega
  have total : (P.map (fun x => sumN N (fun i => (if Q i then l i else 0) * v i x))).sum = 0 := by
    rw [sum_swap N (fun i x => (if Q i then l i else 0) * v i x),
      sumN_congr N (g := fun _ => 0) (fun i hi => by
        have m : ∀ (c : Int) (K : List X), (K.map (fun x => c * v i x)).sum = c * (K.map (v i)).sum := by
          intro c K
          induction K with
          | nil => exact (Int.mul_zero c).symm
          | cons a K ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, Int.mul_add]
        rw [m, R.mass i hi, Int.mul_zero])]
    have := sumN_lin 0 0 (fun _ => 0) (fun _ => 0) N
    simpa using this
  refine ⟨nn, fun i hi h => ?_, (list_neg _ P point).2 total⟩
  cases q : Q i
  · rw [q] at h; exact absurd h (Int.lt_irrefl 0)
  · rw [q] at h; exact S.ray i hi h

/-- No active token outside an edge-closed set sends mass into it. -/
theorem no_inflow {l} (R : RaySys N P w v) (S : Sol N P v l) (Q : Nat → Bool)
    (cl : ∀ i j, i < N → j < N → Q i = true → 0 < l i → Edge P v i j → Q j = true)
    {i j} (hi : i < N) (hj : j < N) (li : 0 < l i) (e : Edge P v i j) (qj : Q j = true) : Q i = true := by
  cases qi : Q i
  · exfalso
    obtain ⟨x, hx, a, b⟩ := e
    have r := (S.restrict R Q cl).zero x hx
    have t := sumN_lin 1 (-1) (fun i => l i * v i x) (fun i => (if Q i then l i else 0) * v i x) N
    have z0 := S.zero x hx
    rw [z0, r] at t
    have n := (sumN_neg N (fun m => 1 * (l m * v m x) + -1 * ((if Q m then l m else 0) * v m x)) (fun m hm => by
      cases qm : Q m
      · show 1 * (l m * v m x) + -1 * (0 * v m x) ≤ 0
        have ne : m ≠ j := fun e => by rw [e, qj] at qm; exact absurd qm (by decide)
        have := Int.mul_nonpos_of_nonneg_of_nonpos (S.nn m hm) (R.others hx hm hj b ne)
        rw [Int.zero_mul]; omega
      · show 1 * (l m * v m x) + -1 * (l m * v m x) ≤ 0
        omega)).2 (by rw [t]; rfl) i hi
    rw [qi] at n
    have n : 1 * (l i * v i x) + -1 * (0 * v i x) = 0 := n
    have := Int.mul_neg_of_pos_of_neg li a
    rw [Int.zero_mul] at n
    omega
  · rfl

end Sol

/-! ### Reachability -/
inductive Reach (N : Nat) (E : Nat → Nat → Prop) (i : Nat) : Nat → Prop
  | refl : Reach N E i i
  | step {j m} : Reach N E i j → j < N → m < N → E j m → Reach N E i m

def unmarked (Q : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => unmarked Q n + if Q n then 0 else 1

theorem unmarked_set (Q : Nat → Bool) (b : Nat) (hb : Q b = false) : ∀ n,
    unmarked (fun m => Q m || m == b) n + (if b < n then 1 else 0) = unmarked Q n
  | 0 => by rw [ite_eq_right (Nat.not_lt_zero b)]; rfl
  | n+1 => by
      have h := unmarked_set Q b hb n
      show unmarked _ n + (if (Q n || n == b) then 0 else 1) + _ = unmarked Q n + if Q n then 0 else 1
      by_cases c : n = b
      · subst c
        rw [ite_eq_right (Nat.lt_irrefl _)] at h
        rw [hb, show (n == n) = true from Nat.beq_refl n, ite_eq_left (Nat.lt_succ_self n)]
        simp only [Bool.or_true, ite_true, Bool.false_eq_true, ite_false]; omega
      · have e : (n == b) = false := by
          cases q : (n == b)
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true q) c
        rw [e, Bool.or_false]
        by_cases d : b < n
        · rw [ite_eq_left d] at h
          rw [ite_eq_left (Nat.lt_succ_of_lt d)]; omega
        · rw [ite_eq_right d] at h
          rw [ite_eq_right (show ¬ b < n + 1 by omega)]; omega

/-- The set reachable from i, as a Boolean set. -/
theorem closure (N : Nat) (e : Nat → Nat → Bool) (i : Nat) : ∃ Q : Nat → Bool, Q i = true ∧
    (∀ a b, a < N → b < N → Q a = true → e a b = true → Q b = true) ∧
    ∀ m, Q m = true → Reach N (fun a b => e a b = true) i m := by
  have go : ∀ fuel (Q : Nat → Bool), unmarked Q N ≤ fuel → Q i = true →
      (∀ m, Q m = true → Reach N (fun a b => e a b = true) i m) → ∃ Q : Nat → Bool, Q i = true ∧
      (∀ a b, a < N → b < N → Q a = true → e a b = true → Q b = true) ∧
      ∀ m, Q m = true → Reach N (fun a b => e a b = true) i m := by
    intro fuel
    induction fuel with
    | zero =>
      intro Q u qi r
      refine ⟨Q, qi, fun a b _ hb _ _ => ?_, r⟩
      have all : ∀ n, unmarked Q n = 0 → ∀ b, b < n → Q b = true := by
        intro n
        induction n with
        | zero => intro _ b hb; exact absurd hb (Nat.not_lt_zero b)
        | succ n ih =>
          intro h b hb
          have h : unmarked Q n + (if Q n then 0 else 1) = 0 := h
          by_cases c : b = n
          · rw [c]
            cases q : Q n
            · rw [q] at h; simp at h
            · rfl
          · exact ih (by omega) b (by omega)
      exact all N (by omega) b hb
    | succ fuel ih =>
      intro Q u qi r
      rcases search (fun a => Q a && (List.range N).any (fun b => e a b && !Q b)) N with h | ⟨a, ha, h⟩
      · refine ⟨Q, qi, fun a b ha hb qa eab => ?_, r⟩
        have := h a ha
        rw [qa, Bool.true_and, List.any_eq_false] at this
        have := this b (List.mem_range.2 hb)
        rw [eab, Bool.true_and] at this
        cases q : Q b
        · rw [q] at this; exact absurd rfl this
        · rfl
      · have h := Bool.and_eq_true_iff.1 h
        obtain ⟨b, hb, h2⟩ := List.any_eq_true.1 h.2
        have hb := List.mem_range.1 hb
        have h2 := Bool.and_eq_true_iff.1 h2
        have qb : Q b = false := by cases q : Q b <;> rw [q] at h2 <;> first | rfl | exact absurd h2.2 (by decide)
        have um := unmarked_set Q b qb N
        rw [ite_eq_left hb] at um
        refine ih (fun m => Q m || m == b) (by omega) (by rw [qi]; rfl) (fun m hm => ?_)
        rcases Bool.or_eq_true_iff.1 hm with q | q
        · exact r m q
        · rw [Nat.eq_of_beq_eq_true q]; exact .step (r a h.1) ha hb h2.1
  refine go (unmarked (fun m => m == i) N) _ (Nat.le_refl _) (Nat.beq_refl i) (fun m hm => ?_)
  rw [Nat.eq_of_beq_eq_true hm]; exact .refl

/-! ### Qualifying components -/
def Closed (N : Nat) (P : List X) (v : Nat → X → Int) (Q : Nat → Bool) : Prop :=
  ∀ i j, i < N → j < N → Q i = true → Edge P v i j → Q j = true

/-- A sink strongly connected component of the exchange graph that carries a strictly positive
solution. Strong connectivity is stated as path reachability inside the token set. -/
structure Comp (N : Nat) (P : List X) (v : Nat → X → Int) (Q : Nat → Bool) : Prop where
  closed : Closed N P v Q
  strong : ∀ i j, i < N → j < N → Q i = true → Q j = true → Reach N (Edge P v) i j
  some : ∃ i, i < N ∧ Q i = true
  sol : ∃ l, Sol N P v l ∧ ∀ i, i < N → (0 < l i ↔ Q i = true)

theorem reach_mono {N : Nat} {E E' : Nat → Nat → Prop} (h : ∀ a b, E a b → E' a b) {i m} (r : Reach N E i m) :
    Reach N E' i m := by
  induction r with
  | refl => exact .refl
  | step _ a b c ih => exact .step ih a b (h _ _ c)

theorem reach_trans {N : Nat} {E : Nat → Nat → Prop} {i j m} (r : Reach N E i j) (s : Reach N E j m) :
    Reach N E i m := by
  induction s with
  | refl => exact r
  | step _ a b c ih => exact .step ih a b c

theorem reach_in {Q : Nat → Bool} (cl : Closed N P v Q) {i m} (r : Reach N (Edge P v) i m) (h : Q i = true) :
    Q m = true := by
  induction r with
  | refl => exact h
  | step _ a b c ih => exact cl _ _ a b ih c

/-- **Conservation.** Every active token of a solution lies in a qualifying sink component made of
active tokens. -/
theorem component {l} (R : RaySys N P w v) (S : Sol N P v l) {i} (hi : i < N) (li : 0 < l i) :
    ∃ Q, Comp N P v Q ∧ Q i = true ∧ ∀ m, m < N → Q m = true → 0 < l m := by
  have cls : ∀ i, ∃ Q : Nat → Bool, Q i = true ∧ Closed N P v Q ∧ ∀ m, Q m = true → Reach N (Edge P v) i m := by
    intro i
    obtain ⟨Q, a, b, c⟩ := closure N (edgeB P v) i
    exact ⟨Q, a, fun a' b' ha hb q e => b a' b' ha hb q ((edgeB_iff P v a' b').2 e),
      fun m hm => reach_mono (fun a b h => (edgeB_iff P v a b).1 h) (c m hm)⟩
  have active : ∀ m, Reach N (Edge P v) i m → 0 < l m := by
    intro m r
    induction r with
    | refl => exact li
    | step _ a b c ih => exact S.closed R a b ih c
  obtain ⟨Q, qi, cl, r⟩ := cls i
  have act : ∀ m, m < N → Q m = true → 0 < l m := fun m _ q => active m (r m q)
  have back : ∀ m, m < N → Q m = true → Reach N (Edge P v) m i := by
    intro m hm qm
    obtain ⟨Q', q', cl', r'⟩ := cls m
    refine r' i ?_
    cases e : Q' i
    · exfalso
      have out : ∀ t, Reach N (Edge P v) i t → Q' t = false := by
        intro t rt
        induction rt with
        | refl => exact e
        | step s a b c ih =>
          rename_i j t
          cases qt : Q' t
          · rfl
          · have := S.no_inflow R Q' (fun a b ha hb q _ e => cl' a b ha hb q e) a b (active _ s) c qt
            rw [ih] at this; exact absurd this (by decide)
      rw [out m (r m qm)] at q'; exact absurd q' (by decide)
    · rfl
  refine ⟨Q, ⟨cl, fun a b ha _ qa qb => reach_trans (back a ha qa) (r b qb), ⟨i, hi, qi⟩,
    ⟨_, S.restrict R Q (fun a b ha hb q _ e => cl a b ha hb q e), fun m hm => ?_⟩⟩, qi, act⟩
  constructor
  · intro h
    cases q : Q m
    · rw [q] at h; exact absurd h (Int.lt_irrefl 0)
    · rfl
  · intro q
    show 0 < (if Q m then l m else 0)
    rw [q]; exact act m hm q

/-- The rest of the solution is again a solution, so repeated use splits a solution completely. -/
theorem complement {l} (R : RaySys N P w v) (S : Sol N P v l) {Q} (C : Comp N P v Q) :
    Sol N P v (fun i => if Q i then 0 else l i) := by
  have := S.restrict R (fun i => !Q i) (fun a b ha hb q la e => by
    cases qb : Q b
    · rfl
    · have := S.no_inflow R Q (fun a b ha hb q _ e => C.closed a b ha hb q e) ha hb la e qb
      rw [this] at q; exact absurd q (by decide))
  have e : (fun i => if (!Q i) = true then l i else 0) = fun i => if Q i then 0 else l i := by
    funext i; cases Q i <;> rfl
  rwa [e] at this

/-- Two components that share a token are equal. -/
theorem comp_eq {Q Q'} (C : Comp N P v Q) (C' : Comp N P v Q') {i} (hi : i < N) (q : Q i = true) (q' : Q' i = true) :
    ∀ m, m < N → Q m = Q' m := by
  intro m hm
  cases a : Q m <;> cases b : Q' m
  · rfl
  · have := reach_in C.closed (C'.strong i m hi hm q' b) q
    rw [a] at this; exact absurd this (by decide)
  · have := reach_in C'.closed (C.strong i m hi hm q a) q'
    rw [b] at this; exact absurd this (by decide)
  · rfl

theorem le_of_mul_le {a b c : Int} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b := by
  by_cases l : a ≤ b
  · exact l
  · have := Int.mul_lt_mul_of_pos_right (show b < a by omega) hc
    omega

/-- **Uniqueness.** A component carries one positive solution up to scale. -/
theorem comp_unique (R : RaySys N P w v) {Q} (C : Comp N P v Q) {l l'} (S : Sol N P v l) (S' : Sol N P v l')
    (h : ∀ i, i < N → (0 < l i ↔ Q i = true)) (h' : ∀ i, i < N → (0 < l' i ↔ Q i = true)) :
    ∃ a b : Int, 0 < a ∧ 0 < b ∧ ∀ i, i < N → a * l i = b * l' i := by
  have amin : ∀ n, n ≤ N → (∀ m, m < n → Q m = false) ∨ ∃ i0, i0 < n ∧ Q i0 = true ∧
      ∀ m, m < n → Q m = true → l i0 * l' m ≤ l m * l' i0 := by
    intro n
    induction n with
    | zero => intro _; exact Or.inl (fun m hm => absurd hm (Nat.not_lt_zero m))
    | succ n ih =>
      intro hn
      cases qn : Q n
      · rcases ih (by omega) with a | ⟨i0, h0, q0, a⟩
        · refine Or.inl (fun m hm => ?_)
          by_cases c : m = n
          · rw [c]; exact qn
          · exact a m (by omega)
        · refine Or.inr ⟨i0, by omega, q0, fun m hm qm => ?_⟩
          by_cases c : m = n
          · rw [c, qn] at qm; exact absurd qm (by decide)
          · exact a m (by omega) qm
      · have ln' : 0 < l' n := (h' n (by omega)).2 qn
        rcases ih (by omega) with a | ⟨i0, h0, q0, a⟩
        · refine Or.inr ⟨n, Nat.lt_succ_self n, qn, fun m hm qm => ?_⟩
          by_cases c : m = n
          · rw [c]; exact Int.le_refl _
          · rw [a m (by omega)] at qm; exact absurd qm (by decide)
        · by_cases c : l n * l' i0 < l i0 * l' n
          · refine Or.inr ⟨n, Nat.lt_succ_self n, qn, fun m hm qm => ?_⟩
            by_cases d : m = n
            · rw [d]; exact Int.le_refl _
            · have p0 : 0 < l' i0 := (h' i0 (by omega)).2 q0
              have pm : 0 < l' m := (h' m (by omega)).2 qm
              have x1 := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt c) (Int.le_of_lt pm)
              have x2 := Int.mul_le_mul_of_nonneg_right (a m (by omega) qm) (Int.le_of_lt ln')
              have e1 : l n * l' i0 * l' m = l n * l' m * l' i0 := Int.mul_right_comm _ _ _
              have e2 : l i0 * l' n * l' m = l i0 * l' m * l' n := Int.mul_right_comm _ _ _
              have e3 : l m * l' i0 * l' n = l m * l' n * l' i0 := Int.mul_right_comm _ _ _
              rw [e1, e2] at x1
              rw [e3] at x2
              exact le_of_mul_le (Int.le_trans x1 x2) p0
          · refine Or.inr ⟨i0, by omega, q0, fun m hm qm => ?_⟩
            by_cases d : m = n
            · rw [d]; omega
            · exact a m (by omega) qm
  obtain ⟨s, hs, qs⟩ := C.some
  rcases amin N (Nat.le_refl N) with a | ⟨i0, h0, q0, a⟩
  · rw [a s hs] at qs; exact absurd qs (by decide)
  have off : ∀ m, m < N → Q m = false → l m = 0 ∧ l' m = 0 := by
    intro m hm q
    have a1 := S.nn m hm
    have a2 := S'.nn m hm
    have b1 : ¬ 0 < l m := fun p => by have := (h m hm).1 p; rw [q] at this; exact absurd this (by decide)
    have b2 : ¬ 0 < l' m := fun p => by have := (h' m hm).1 p; rw [q] at this; exact absurd this (by decide)
    exact ⟨by omega, by omega⟩
  have K : Sol N P v (fun m => l' i0 * l m + (- l i0) * l' m) := by
    refine ⟨fun m hm => ?_, fun m hm p => ?_, fun x hx => ?_⟩
    · show 0 ≤ l' i0 * l m + (- l i0) * l' m
      cases q : Q m
      · rw [(off m hm q).1, (off m hm q).2, Int.mul_zero, Int.mul_zero]; exact Int.le_refl 0
      · have := a m hm q
        rw [Int.mul_comm (l' i0), Int.neg_mul]; omega
    · cases q : Q m
      · have p : 0 < l' i0 * l m + (- l i0) * l' m := p
        rw [(off m hm q).1, (off m hm q).2, Int.mul_zero, Int.mul_zero] at p; exact absurd p (Int.lt_irrefl 0)
      · exact S.ray m hm ((h m hm).2 q)
    · have := sumN_lin (l' i0) (- l i0) (fun m => l m * v m x) (fun m => l' m * v m x) N
      rw [S.zero x hx, S'.zero x hx] at this
      rw [sumN_congr N (g := fun m => l' i0 * (l m * v m x) + (- l i0) * (l' m * v m x)) (fun m _ => by
        rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc]), this]; simp
  refine ⟨l' i0, l i0, (h' i0 h0).2 q0, (h i0 h0).2 q0, fun m hm => ?_⟩
  cases q : Q m
  · rw [(off m hm q).1, (off m hm q).2, Int.mul_zero, Int.mul_zero]
  · have nn : 0 ≤ l' i0 * l m + (- l i0) * l' m := K.nn m hm
    by_cases z : 0 < l' i0 * l m + (- l i0) * l' m
    · exfalso
      have act : ∀ t, Reach N (Edge P v) m t → 0 < l' i0 * l t + (- l i0) * l' t := by
        intro t r
        induction r with
        | refl => exact z
        | step _ a b c ih => exact K.closed R a b ih c
      have := act i0 (C.strong m i0 hm h0 q q0)
      rw [Int.mul_comm (l' i0), Int.neg_mul] at this; omega
    · rw [Int.neg_mul] at z nn; omega

/-! ### Unit weights: the partition test -/
/-- **Partition test.** If all arrays have entries -1, 0, 1, then the indicator of a component is itself
a solution: every core point is a negative point of exactly one member. -/
theorem comp_unit (R : RaySys N P w v) (unit : ∀ i, i < N → ∀ x ∈ P, v i x = -1 ∨ v i x = 0 ∨ v i x = 1)
    {Q} (C : Comp N P v Q) : Sol N P v (fun i => if Q i then 1 else 0) := by
  obtain ⟨l, S, h⟩ := C.sol
  have mono : ∀ i j, i < N → j < N → 0 < l i → Edge P v i j → l i ≤ l j := by
    intro i j hi hj li ⟨x, hx, a, b⟩
    have vi : v i x = -1 := by rcases unit i hi x hx with e | e | e <;> omega
    have vj : v j x = 1 := by rcases unit j hj x hx with e | e | e <;> omega
    have ne : i ≠ j := fun e => by rw [e] at vi; omega
    by_cases c : l i ≤ l j
    · exact c
    exfalso
    -- drop everything except i and j: the remaining sum is nonpositive
    have key : ∀ n, n ≤ N → sumN n (fun m => l m * v m x) ≤
        (if j < n then l j else 0) - (if i < n then l i else 0) := by
      intro n
      induction n with
      | zero => intro _; rw [ite_eq_right (Nat.not_lt_zero j), ite_eq_right (Nat.not_lt_zero i)]; exact Int.le_refl 0
      | succ n ih =>
        intro hn
        have p := ih (by omega)
        clear ih
        show sumN n _ + l n * v n x ≤ _
        by_cases ei : n = i
        · rw [ei] at p ⊢
          rw [vi]
          rw [ite_eq_right (Nat.lt_irrefl i)] at p
          rw [ite_eq_left (Nat.lt_succ_self i)]
          by_cases jl : j < i
          · rw [ite_eq_left jl] at p; rw [ite_eq_left (by omega)]; omega
          · rw [ite_eq_right jl] at p; rw [ite_eq_right (by omega)]; omega
        · by_cases ej : n = j
          · rw [ej] at p ⊢
            rw [vj]
            rw [ite_eq_right (Nat.lt_irrefl j)] at p
            rw [ite_eq_left (Nat.lt_succ_self j)]
            by_cases il : i < j
            · rw [ite_eq_left il] at p; rw [ite_eq_left (by omega)]; omega
            · rw [ite_eq_right il] at p; rw [ite_eq_right (by omega)]; omega
          · have le := Int.mul_nonpos_of_nonneg_of_nonpos (S.nn n (by omega)) (R.others hx (by omega) hj b ej)
            have e1 : (if j < n + 1 then l j else 0) = if j < n then l j else 0 := by
              by_cases c : j < n
              · rw [ite_eq_left c, ite_eq_left (by omega)]
              · rw [ite_eq_right c, ite_eq_right (by omega)]
            have e2 : (if i < n + 1 then l i else 0) = if i < n then l i else 0 := by
              by_cases c : i < n
              · rw [ite_eq_left c, ite_eq_left (by omega)]
              · rw [ite_eq_right c, ite_eq_right (by omega)]
            rw [e1, e2]; omega
    have := key N (Nat.le_refl N)
    rw [S.zero x hx, ite_eq_left hj, ite_eq_left hi] at this
    omega
  have le : ∀ i j, i < N → Q i = true → Reach N (Edge P v) i j → l i ≤ l j ∧ 0 < l j := by
    intro i j hi qi r
    have li := (h i hi).2 qi
    induction r with
    | refl => exact ⟨Int.le_refl _, li⟩
    | step _ a b c ih =>
      have := mono _ _ a b ih.2 c
      exact ⟨by omega, by omega⟩
  obtain ⟨s, hs, qs⟩ := C.some
  have ls := (h s hs).2 qs
  have eq : ∀ i, i < N → l i = l s * (if Q i then 1 else 0) := by
    intro i hi
    cases q : Q i
    · have := S.nn i hi
      have b1 : ¬ 0 < l i := fun p => by have := (h i hi).1 p; rw [q] at this; exact absurd this (by decide)
      show l i = l s * 0
      omega
    · have a := le i s hi q (C.strong i s hi hs q qs)
      have b := le s i hs qs (C.strong s i hs hi qs q)
      show l i = l s * 1
      omega
  refine ⟨fun i _ => by cases Q i <;> decide, fun i hi p => ?_, fun x hx => ?_⟩
  · cases q : Q i
    · rw [q] at p; exact absurd p (by decide)
    · exact S.ray i hi ((h i hi).2 q)
  · have z := S.zero x hx
    rw [sumN_congr N (g := fun i => l s * ((if Q i then 1 else 0) * v i x) + 0 * 0) (fun i hi => by
      rw [eq i hi, Int.mul_assoc]; omega), sumN_lin (l s) 0 _ (fun _ => 0)] at z
    rcases Int.mul_eq_zero.1 (show l s * sumN N (fun i => (if Q i then 1 else 0) * v i x) = 0 by omega) with e | e
    · omega
    · exact e

/-! ### Cores -/
/-- The core of a component: the points where some member is positive. -/
def core (N : Nat) (v : Nat → X → Int) (Q : Nat → Bool) (x : X) : Prop := ∃ i, i < N ∧ Q i = true ∧ 0 < v i x

def coreB (N : Nat) (v : Nat → X → Int) (Q : Nat → Bool) (x : X) : Bool :=
  (List.range N).any (fun i => Q i && decide (0 < v i x))

theorem coreB_iff (N) (v : Nat → X → Int) (Q x) : coreB N v Q x = true ↔ core N v Q x := by
  unfold coreB core
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i, hi, h⟩
    have h := Bool.and_eq_true_iff.1 h
    exact ⟨i, List.mem_range.1 hi, h.1, of_decide_eq_true h.2⟩
  · rintro ⟨i, hi, a, b⟩
    exact ⟨i, List.mem_range.2 hi, Bool.and_eq_true_iff.2 ⟨a, decide_eq_true b⟩⟩

/-- Cores of different components are disjoint. -/
theorem cores_disjoint (R : RaySys N P w v) {Q Q'} (C : Comp N P v Q) (C' : Comp N P v Q') {x} (hx : x ∈ P)
    (a : core N v Q x) (b : core N v Q' x) : ∀ m, m < N → Q m = Q' m := by
  obtain ⟨i, hi, qi, vi⟩ := a
  obtain ⟨j, hj, qj, vj⟩ := b
  have e : i = j := R.disj x hx i j hi hj (R.win hx hi vi) (R.win hx hj vj)
  rw [← e] at qj
  exact comp_eq C C' hi qi qj

/-- A core is nonempty. -/
theorem core_some {Q} (C : Comp N P v Q) : ∃ x ∈ P, core N v Q x := by
  obtain ⟨l, S, h⟩ := C.sol
  obtain ⟨i, hi, qi⟩ := C.some
  have li := (h i hi).2 qi
  obtain ⟨x, hx, nz⟩ := S.ray i hi li
  by_cases p : 0 < v i x
  · exact ⟨x, hx, i, hi, qi, p⟩
  · obtain ⟨j, hj, lj, vj⟩ := S.no_leak hi li hx (by omega)
    exact ⟨x, hx, j, hj, (h j hj).1 lj, vj⟩

/-- Disjoint sets that all meet D cost at least the sum of their cheapest members. -/
theorem hit_cost {α : Type} (c : X → Nat) (m : α → Nat) (T : α → X → Prop) : ∀ (Qs : List α) (D : List X),
    Qs.Pairwise (fun a b => ∀ x ∈ D, ¬ (T a x ∧ T b x)) → (∀ q ∈ Qs, ∃ x ∈ D, T q x) →
    (∀ q ∈ Qs, ∀ x ∈ D, T q x → m q ≤ c x) → (Qs.map m).sum ≤ (D.map c).sum
  | [], _, _, _, _ => Nat.zero_le _
  | q :: Qs, D, pw, hit, lo => by
      obtain ⟨x, hx, tx⟩ := hit q (.head _)
      have p := List.pairwise_cons.1 pw
      have l := lo q (.head _) x hx tx
      obtain ⟨s, t, rfl⟩ := List.append_of_mem hx
      have sub : ∀ y ∈ s ++ t, y ∈ s ++ x :: t := fun y hy => by
        rcases List.mem_append.1 hy with h | h
        · exact List.mem_append.2 (Or.inl h)
        · exact List.mem_append.2 (Or.inr (.tail _ h))
      have r := hit_cost c m T Qs (s ++ t) (p.2.imp (fun h y hy => h y (sub y hy))) (fun q' hq' => by
        obtain ⟨y, hy, ty⟩ := hit q' (.tail _ hq')
        rcases List.mem_append.1 hy with h | h
        · exact ⟨y, List.mem_append.2 (Or.inl h), ty⟩
        · rcases List.mem_cons.1 h with e | h
          · rw [e] at ty; exact absurd ⟨tx, ty⟩ (p.1 q' hq' x hx)
          · exact ⟨y, List.mem_append.2 (Or.inr h), ty⟩)
        (fun q' hq' y hy ty => lo q' (.tail _ hq') y (sub y hy) ty)
      rw [List.map_append, List.sum_append] at r ⊢
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]; omega
end Cone
end I2
