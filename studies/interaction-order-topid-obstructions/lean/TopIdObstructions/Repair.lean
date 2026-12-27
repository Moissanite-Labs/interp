import TopIdObstructions.Rays
import TopIdObstructions.Conservation
/-
Theorem 3 for tables. A certificate is a family of sign-compatible order-k arrays, one per token,
that cancels at every observation. Certificates exist exactly when a qualifying component exists,
every score errs on every component core, and deleting one core point per component leaves none.
-/
namespace I2
section Repair
variable {ι : Type}

/-! ### Certificates -/
/-- Win set of token i in the table lab. -/
def wins (lab : (ι → Bool) → Nat) (i : Nat) (x : ι → Bool) : Bool := decide (lab x = i)

structure Cert (k N : Nat) (P : List (ι → Bool)) (lab : (ι → Bool) → Nat) (μ : Nat → (ι → Bool) → Int) : Prop where
  ann : ∀ i, i < N → Ann k (arrOn P (μ i))
  sign : ∀ i, i < N → Compat P (wins lab i) (μ i)
  zero : ∀ x ∈ P, sumN N (fun i => μ i x) = 0
  some : ∃ i, i < N ∧ ∃ x ∈ P, μ i x ≠ 0

/-- Scores of order k that are strictly correct at the observation x. -/
def Right (N : Nat) (lab : (ι → Bool) → Nat) (s : Nat → Poly ι) (x : ι → Bool) : Prop :=
  ∀ j, j < N → j ≠ lab x → ev (s j) x < ev (s (lab x)) x

/-- **Weak duality.** If scores of order k are correct wherever a certificate is positive, they do not
exist. Points outside the positive set carry no weight at all. -/
theorem cert_blocks {k N P} {lab : (ι → Bool) → Nat} {μ} (C : Cert k N P lab μ) (inN : ∀ x ∈ P, lab x < N)
    (s : Nat → Poly ι) (ord : ∀ i, i < N → Order k (s i))
    (ok : ∀ x ∈ P, 0 < μ (lab x) x → Right N lab s x) : False := by
  have term : ∀ x ∈ P, ∀ i, i < N → μ i x * (ev (s i) x + -1 * ev (s (lab x)) x) ≥ 0 ∧
      (μ i x * (ev (s i) x + -1 * ev (s (lab x)) x) = 0 → μ i x = 0 ∨ i = lab x) := by
    intro x hx i hi
    by_cases e : i = lab x
    · rw [e, show ev (s (lab x)) x + -1 * ev (s (lab x)) x = 0 by omega, Int.mul_zero]
      exact ⟨Int.le_refl 0, fun _ => Or.inr rfl⟩
    · have m : μ i x ≤ 0 := (C.sign i hi x hx).2 (decide_eq_false (fun h => e h.symm))
      by_cases z : μ i x = 0
      · rw [z, Int.zero_mul]; exact ⟨Int.le_refl 0, fun _ => Or.inl rfl⟩
      · have p : 0 < μ (lab x) x := by
          have w := (C.sign (lab x) (inN x hx) x hx).1 (decide_eq_true rfl)
          by_cases q : μ (lab x) x = 0
          · exfalso
            refine z ((sumN_neg N (fun i => μ i x) (fun j hj => ?_)).2 (C.zero x hx) i hi)
            by_cases c : j = lab x
            · show μ j x ≤ 0
              rw [c, q]; exact Int.le_refl 0
            · exact (C.sign j hj x hx).2 (decide_eq_false (fun h => c h.symm))
          · omega
        have lt := ok x hx p i hi e
        have := Int.mul_pos_of_neg_of_neg (show μ i x < 0 by omega) (show ev (s i) x + -1 * ev (s (lab x)) x < 0 by omega)
        exact ⟨Int.le_of_lt this, fun h => by omega⟩
  have pt : ∀ x ∈ P, sumN N (fun i => μ i x * (ev (s i) x + -1 * ev (s (lab x)) x)) = sumN N (fun i => μ i x * ev (s i) x) := by
    intro x hx
    have a := sumN_lin 1 (-1 * ev (s (lab x)) x) (fun i => μ i x * ev (s i) x) (fun i => μ i x) N
    rw [C.zero x hx, Int.mul_zero, Int.one_mul, Int.add_zero] at a
    rw [← a]
    exact sumN_congr N (fun i _ => by rw [Int.mul_add, Int.one_mul, Int.mul_comm (μ i x) (-1 * _)])
  have lo : ∀ x ∈ P, 0 ≤ sumN N (fun i => μ i x * ev (s i) x) ∧
      (sumN N (fun i => μ i x * ev (s i) x) = 0 → ∀ i, i < N → μ i x = 0) := by
    intro x hx
    rw [← pt x hx]
    have n := sumN_neg N (fun i => -1 * (μ i x * (ev (s i) x + -1 * ev (s (lab x)) x)) + 0 * 0) (fun i hi => by
      have := (term x hx i hi).1; omega)
    rw [sumN_lin (-1) 0 _ (fun _ => 0)] at n
    refine ⟨by have := n.1; omega, fun e i hi => ?_⟩
    have off : ∀ i, i < N → i ≠ lab x → μ i x = 0 := fun i hi c => by
      have := n.2 (by omega) i hi
      rcases (term x hx i hi).2 (by omega) with h | h
      · exact h
      · exact absurd h c
    by_cases c : i = lab x
    · have w := (C.sign (lab x) (inN x hx) x hx).1 (decide_eq_true rfl)
      have q := (sumN_neg N (fun i => -1 * μ i x + 0 * 0) (fun j hj => by
        by_cases d : j = lab x
        · rw [d]; omega
        · rw [off j hj d]; decide)).2 (by rw [sumN_lin (-1) 0 (fun i => μ i x) (fun _ => 0), C.zero x hx]; omega) i hi
      omega
    · exact off i hi c
  have tot : (P.map (fun x => sumN N (fun i => μ i x * ev (s i) x))).sum = 0 := by
    rw [sum_swap N (fun i x => μ i x * ev (s i) x), sumN_congr N (g := fun _ => 0) (fun i hi => by
      rw [← dot_arrOn]; exact dot_poly (C.ann i hi) (s i) (ord i hi))]
    simpa using sumN_lin 0 0 (fun _ => 0) (fun _ => 0) N
  obtain ⟨i, hi, x, hx, nz⟩ := C.some
  exact nz ((lo x hx).2 ((list_neg _ P (fun x hx => (lo x hx).1)).2 tot x hx) i hi)

/-! ### One ray per token -/
/-- v i is the ray of token i: a sign-compatible order-k array that is nonzero whenever the token has
a nonzero one. A token without one gets the zero array. -/
structure Rays (k N : Nat) (P : List (ι → Bool)) (lab : (ι → Bool) → Nat) (v : Nat → (ι → Bool) → Int) : Prop where
  ann : ∀ i, i < N → Ann k (arrOn P (v i))
  sign : ∀ i, i < N → Compat P (wins lab i) (v i)
  full : ∀ i, i < N → ∀ μ, Ann k (arrOn P μ) → Compat P (wins lab i) μ → (∃ x ∈ P, μ x ≠ 0) → ∃ x ∈ P, v i x ≠ 0

theorem Rays.sys {k N P} {lab : (ι → Bool) → Nat} {v} (V : Rays k N P lab v) : RaySys N P (wins lab) v where
  disj := fun _ _ _ _ _ _ a b => (of_decide_eq_true a).symm.trans (of_decide_eq_true b)
  inside := fun x hx i hi h => (V.sign i hi x hx).1 h
  outside := fun x hx i hi h => (V.sign i hi x hx).2 h
  mass := fun i hi => by
    have := (ann_iff_dot k _).1 (V.ann i hi) [] (Nat.zero_le k)
    rw [dot_arrOn] at this
    rwa [show (fun x => v i x * mon [] x) = v i from funext (fun x => Int.mul_one _)] at this

theorem zero_or {α : Type} (f : α → Int) : ∀ P : List α, (∀ x ∈ P, f x = 0) ∨ ∃ x ∈ P, f x ≠ 0
  | [] => Or.inl (fun _ h => absurd h List.not_mem_nil)
  | a :: P => by
      by_cases h : f a = 0
      · rcases zero_or f P with p | ⟨x, hx, n⟩
        · exact Or.inl (fun x hx => by
            rcases List.mem_cons.1 hx with e | e
            · rw [e]; exact h
            · exact p x e)
        · exact Or.inr ⟨x, .tail _ hx, n⟩
      · exact Or.inr ⟨a, .head _, h⟩

/-- Every certificate is, after one common scaling, a nonnegative combination of the rays. -/
theorem cert_sol {k N P} (hk : 2 ≤ k) (H : Apt P) {lab : (ι → Bool) → Nat} {v μ} (V : Rays k N P lab v)
    (small : ∀ i, i < N → (P.filter (wins lab i)).length < cap k) (C : Cert k N P lab μ) :
    ∃ (A : Int) (l : Nat → Int), 0 < A ∧ Sol N P v l ∧ (∀ i, i < N → ∀ x ∈ P, A * μ i x = l i * v i x) ∧
      ∃ i, i < N ∧ 0 < l i := by
  have one : ∀ i, i < N → ∃ a b : Int, 0 < a ∧ 0 ≤ b ∧ (∀ x ∈ P, a * μ i x = b * v i x) ∧
      (0 < b → ∃ x ∈ P, v i x ≠ 0) := by
    intro i hi
    rcases zero_or (μ i) P with z | nz
    · exact ⟨1, 0, by decide, Int.le_refl 0, fun x hx => by rw [z x hx]; simp, fun h => absurd h (by decide)⟩
    · have nv := V.full i hi (μ i) (C.ann i hi) (C.sign i hi) nz
      obtain ⟨a, b, ha, hb, e⟩ := single_ray k hk P H _ (small i hi) (μ i) (v i) (C.sign i hi) (V.sign i hi)
        (C.ann i hi) (V.ann i hi) nz nv
      exact ⟨a, b, ha, Int.le_of_lt hb, e, fun _ => nv⟩
  have all : ∀ n, n ≤ N → ∃ (A : Int) (l : Nat → Int), 0 < A ∧ ∀ i, i < n → 0 ≤ l i ∧
      (∀ x ∈ P, A * μ i x = l i * v i x) ∧ (0 < l i → ∃ x ∈ P, v i x ≠ 0) := by
    intro n
    induction n with
    | zero => intro _; exact ⟨1, fun _ => 0, by decide, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | succ n ih =>
      intro hn
      obtain ⟨A, l, hA, h⟩ := ih (by omega)
      obtain ⟨a, b, ha, hb, e, f⟩ := one n (by omega)
      refine ⟨A * a, fun i => if i = n then A * b else a * l i, Int.mul_pos hA ha, fun i hi => ?_⟩
      show 0 ≤ (if i = n then A * b else a * l i) ∧ (∀ x ∈ P, A * a * μ i x = (if i = n then A * b else a * l i) * v i x) ∧
        (0 < (if i = n then A * b else a * l i) → _)
      by_cases c : i = n
      · rw [ite_eq_left c, c]
        exact ⟨Int.mul_nonneg (Int.le_of_lt hA) hb, fun x hx => by rw [Int.mul_assoc, e x hx, Int.mul_assoc],
          fun p => f (pos_factor (Int.le_of_lt hA) p).2⟩
      · rw [ite_eq_right c]
        have t := h i (by omega)
        exact ⟨Int.mul_nonneg (Int.le_of_lt ha) t.1, fun x hx => by
          rw [Int.mul_comm A a, Int.mul_assoc, t.2.1 x hx, Int.mul_assoc],
          fun p => t.2.2 (pos_factor (Int.le_of_lt ha) p).2⟩
  obtain ⟨A, l, hA, h⟩ := all N (Nat.le_refl N)
  refine ⟨A, l, hA, ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2.2, fun x hx => ?_⟩, fun i hi => (h i hi).2.1, ?_⟩
  · rw [sumN_congr N (g := fun i => A * μ i x + 0 * 0) (fun i hi => by rw [← (h i hi).2.1 x hx]; omega),
      sumN_lin A 0 _ (fun _ => 0), C.zero x hx]; simp
  · obtain ⟨i, hi, x, hx, nz⟩ := C.some
    refine ⟨i, hi, ?_⟩
    have t := h i hi
    by_cases z : l i = 0
    · have e := t.2.1 x hx
      rw [z, Int.zero_mul] at e
      rcases Int.mul_eq_zero.1 e with r | r
      · omega
      · exact absurd r nz
    · have := t.1; omega

theorem ann_scale {k} {P : List (ι → Bool)} {μ} (c : Int) (A : Ann k (arrOn P μ)) : Ann k (arrOn P (fun x => c * μ x)) := by
  have := arrOn_lin c 0 A A
  rwa [show (fun x => c * μ x + 0 * μ x) = fun x => c * μ x from funext (fun x => by rw [Int.zero_mul, Int.add_zero])] at this

/-- The certificate of a component. It is positive exactly on the core and zero away from it. -/
theorem comp_cert {k N P} {lab : (ι → Bool) → Nat} {v} (V : Rays k N P lab v) {Q} (C : Comp N P v Q) :
    ∃ μ, Cert k N P lab μ ∧ (∀ x ∈ P, ∀ i, i < N → μ i x ≠ 0 → core N v Q x) := by
  obtain ⟨l, S, h⟩ := C.sol
  refine ⟨fun i x => l i * v i x, ⟨fun i hi => ann_scale (l i) (V.ann i hi), fun i hi x hx => ⟨fun w => ?_, fun w => ?_⟩, S.zero, ?_⟩,
    fun x hx i hi nz => ?_⟩
  · exact Int.mul_nonneg (S.nn i hi) ((V.sign i hi x hx).1 w)
  · exact Int.mul_nonpos_of_nonneg_of_nonpos (S.nn i hi) ((V.sign i hi x hx).2 w)
  · obtain ⟨i, hi, qi⟩ := C.some
    have li := (h i hi).2 qi
    obtain ⟨x, hx, nz⟩ := S.ray i hi li
    exact ⟨i, hi, x, hx, fun e => (Int.mul_eq_zero.1 e).elim (fun e => by omega) nz⟩
  · have li : 0 < l i := by
      have := S.nn i hi
      by_cases z : l i = 0
      · exact absurd (show l i * v i x = 0 by rw [z, Int.zero_mul]) nz
      · omega
    have vz : v i x ≠ 0 := fun e => nz (show l i * v i x = 0 by rw [e, Int.mul_zero])
    by_cases p : 0 < v i x
    · exact ⟨i, hi, (h i hi).1 li, p⟩
    · obtain ⟨j, hj, lj, vj⟩ := S.no_leak hi li hx (by omega)
      exact ⟨j, hj, (h j hj).1 lj, vj⟩

/-- **Theorem 3, recognition.** Below the cap a table has a certificate exactly when its exchange graph
has a qualifying sink component. -/
theorem recognition {k N P} (hk : 2 ≤ k) (H : Apt P) {lab : (ι → Bool) → Nat} {v} (V : Rays k N P lab v)
    (small : ∀ i, i < N → (P.filter (wins lab i)).length < cap k) :
    (∃ μ, Cert k N P lab μ) ↔ ∃ Q, Comp N P v Q := by
  constructor
  · rintro ⟨μ, C⟩
    obtain ⟨_, l, _, S, _, i, hi, li⟩ := cert_sol hk H V small C
    obtain ⟨Q, K, _⟩ := component V.sys S hi li
    exact ⟨Q, K⟩
  · rintro ⟨Q, K⟩
    obtain ⟨μ, C, _⟩ := comp_cert V K
    exact ⟨μ, C⟩

/-! ### Repair counts -/
/-- **Every score errs on every core.** -/
theorem core_obstructs {k N P} {lab : (ι → Bool) → Nat} {v} (V : Rays k N P lab v) (inN : ∀ x ∈ P, lab x < N)
    {Q} (K : Comp N P v Q) (s : Nat → Poly ι) (ord : ∀ i, i < N → Order k (s i)) :
    ¬ ∀ x ∈ P, core N v Q x → Right N lab s x := by
  intro ok
  obtain ⟨μ, C, sup⟩ := comp_cert V K
  exact cert_blocks C inN s ord (fun x hx p => ok x hx (sup x hx _ (inN x hx) (by omega)))

/-- Different token sets. -/
def Differ (N : Nat) (Q Q' : Nat → Bool) : Prop := ∃ m, m < N ∧ Q m ≠ Q' m

theorem errors_hit {k N P} {lab : (ι → Bool) → Nat} {v} (V : Rays k N P lab v) (inN : ∀ x ∈ P, lab x < N)
    (s : Nat → Poly ι) (ord : ∀ i, i < N → Order k (s i)) (D : List (ι → Bool))
    (out : ∀ x ∈ P, x ∈ D ∨ Right N lab s x) {Q} (K : Comp N P v Q) : ∃ x ∈ D, x ∈ P ∧ core N v Q x := by
  have dec : ∀ R : List (ι → Bool), (∀ x ∈ R, x ∈ P) →
      (∃ x ∈ D, x ∈ P ∧ core N v Q x) ∨ ∀ x ∈ R, core N v Q x → Right N lab s x := by
    intro R
    induction R with
    | nil => intro _; exact Or.inr (fun x hx => absurd hx List.not_mem_nil)
    | cons a R ih =>
      intro hR
      rcases ih (fun x hx => hR x (.tail _ hx)) with h | h
      · exact Or.inl h
      · cases e : coreB N v Q a
        · refine Or.inr (fun x hx c => ?_)
          rcases List.mem_cons.1 hx with r | r
          · rw [r] at c
            have := (coreB_iff N v Q a).2 c
            rw [e] at this; exact absurd this (by decide)
          · exact h x r c
        · rcases out a (hR a (.head _)) with d | d
          · exact Or.inl ⟨a, d, hR a (.head _), (coreB_iff N v Q a).1 e⟩
          · refine Or.inr (fun x hx c => ?_)
            rcases List.mem_cons.1 hx with r | r
            · rw [r]; exact d
            · exact h x r c
  rcases dec P (fun _ h => h) with h | h
  · exact h
  · exact absurd h (core_obstructs V inN K s ord)

/-- **Theorem 3, weighted lower bound.** If D contains every observation where the scores fail to be
strictly correct, its cost is at least the sum over components of the cheapest core cost. -/
theorem repair_lower {k N P} {lab : (ι → Bool) → Nat} {v} (V : Rays k N P lab v) (inN : ∀ x ∈ P, lab x < N)
    (s : Nat → Poly ι) (ord : ∀ i, i < N → Order k (s i)) (D : List (ι → Bool)) (sub : ∀ x ∈ D, x ∈ P)
    (out : ∀ x ∈ P, x ∈ D ∨ Right N lab s x)
    (Qs : List (Nat → Bool)) (comps : ∀ Q ∈ Qs, Comp N P v Q) (dif : Qs.Pairwise (Differ N))
    (cost : (ι → Bool) → Nat) (cheap : (Nat → Bool) → Nat) (lo : ∀ Q ∈ Qs, ∀ x ∈ P, core N v Q x → cheap Q ≤ cost x) :
    (Qs.map cheap).sum ≤ (D.map cost).sum := by
  have pw : Qs.Pairwise (fun a b => ∀ x ∈ D, ¬ (core N v a x ∧ core N v b x)) := by
    clear lo
    induction Qs with
    | nil => exact .nil
    | cons Q Qs ih =>
      have p := List.pairwise_cons.1 dif
      refine .cons (fun Q' h' x hx ⟨a, b⟩ => ?_) (ih (fun R hR => comps R (.tail _ hR)) p.2)
      obtain ⟨m, hm, ne⟩ := p.1 Q' h'
      exact ne (cores_disjoint V.sys (comps Q (.head _)) (comps Q' (.tail _ h')) (sub x hx) a b m hm)
  refine hit_cost cost cheap (fun Q x => core N v Q x) Qs D pw (fun Q hQ => ?_) (fun Q hQ x hx c => lo Q hQ x (sub x hx) c)
  obtain ⟨x, hx, _, c⟩ := errors_hit V inN s ord D out (comps Q hQ)
  exact ⟨x, hx, c⟩

theorem sum_ones {α : Type} : ∀ L : List α, (L.map (fun _ => 1)).sum = L.length
  | [] => rfl
  | _ :: L => by rw [List.map_cons, List.sum_cons, sum_ones L, List.length_cons]; omega

/-- **Theorem 3, Hamming lower bound.** With h different qualifying components, every order-k score
family has at least h errors. -/
theorem repair_count {k N P} {lab : (ι → Bool) → Nat} {v} (V : Rays k N P lab v) (inN : ∀ x ∈ P, lab x < N)
    (s : Nat → Poly ι) (ord : ∀ i, i < N → Order k (s i)) (D : List (ι → Bool)) (sub : ∀ x ∈ D, x ∈ P)
    (out : ∀ x ∈ P, x ∈ D ∨ Right N lab s x)
    (Qs : List (Nat → Bool)) (comps : ∀ Q ∈ Qs, Comp N P v Q) (dif : Qs.Pairwise (Differ N)) :
    Qs.length ≤ D.length := by
  have := repair_lower V inN s ord D sub out Qs comps dif (fun _ => 1) (fun _ => 1) (fun _ _ _ _ _ => Nat.le_refl 1)
  rwa [sum_ones, sum_ones] at this

/-- Relabelling form: a representable table that differs from lab only on D has at least h changes. -/
theorem relabel_count {k N P} {lab lab' : (ι → Bool) → Nat} {v} (V : Rays k N P lab v) (inN : ∀ x ∈ P, lab x < N)
    (s : Nat → Poly ι) (ord : ∀ i, i < N → Order k (s i)) (fits : ∀ x ∈ P, Right N lab' s x)
    (Qs : List (Nat → Bool)) (comps : ∀ Q ∈ Qs, Comp N P v Q) (dif : Qs.Pairwise (Differ N)) :
    Qs.length ≤ (P.filter (fun x => decide (lab' x ≠ lab x))).length := by
  refine repair_count V inN s ord _ (fun x hx => (List.mem_filter.1 hx).1) (fun x hx => ?_) Qs comps dif
  by_cases e : lab' x = lab x
  · right
    have := fits x hx
    unfold Right at this ⊢
    rw [e] at this; exact this
  · exact Or.inl (List.mem_filter.2 ⟨hx, decide_eq_true e⟩)

/-! ### Deleting core points -/
theorem sum_filter {α : Type} (p : α → Bool) (f : α → Int) : ∀ P : List α,
    ((P.filter p).map f).sum = (P.map (fun x => if p x then f x else 0)).sum
  | [] => rfl
  | a :: P => by
      rw [List.map_cons, List.sum_cons, ← sum_filter p f P]
      cases e : p a
      · rw [List.filter_cons_of_neg (by rw [e]; decide)]; exact (Int.zero_add _).symm
      · rw [List.filter_cons_of_pos e, List.map_cons, List.sum_cons]; rfl

theorem ann_filter {k} {P : List (ι → Bool)} (p : (ι → Bool) → Bool) (μ) :
    Ann k (arrOn (P.filter p) μ) ↔ Ann k (arrOn P (fun x => if p x then μ x else 0)) := by
  have e : ∀ S, dot (arrOn (P.filter p) μ) (mon S) = dot (arrOn P (fun x => if p x then μ x else 0)) (mon S) := by
    intro S
    rw [dot_arrOn, dot_arrOn, sum_filter]
    congr 2
    funext x
    cases p x
    · exact (Int.zero_mul _).symm
    · rfl
  rw [ann_iff_dot, ann_iff_dot]
  exact ⟨fun h S hS => by rw [← e]; exact h S hS, fun h S hS => by rw [e]; exact h S hS⟩

/-- **Theorem 3, exact hitting criterion.** After deleting the points marked by d, no certificate is
left exactly when d marks a core point of every qualifying component. -/
theorem deletion {k N P} (hk : 2 ≤ k) (H : Apt P) {lab : (ι → Bool) → Nat} {v} (V : Rays k N P lab v)
    (small : ∀ i, i < N → (P.filter (wins lab i)).length < cap k) (d : (ι → Bool) → Bool) :
    (¬ ∃ μ, Cert k N (P.filter (fun x => !d x)) lab μ) ↔ ∀ Q, Comp N P v Q → ∃ x ∈ P, d x = true ∧ core N v Q x := by
  constructor
  · intro no Q K
    cases e : P.any (fun x => d x && coreB N v Q x)
    · exfalso
      obtain ⟨μ, C, sup⟩ := comp_cert V K
      have off : ∀ x ∈ P, d x = true → ∀ i, i < N → μ i x = 0 := by
        intro x hx dx i hi
        by_cases z : μ i x = 0
        · exact z
        · have c := (coreB_iff N v Q x).2 (sup x hx i hi z)
          exact absurd (Bool.and_eq_true_iff.2 ⟨dx, c⟩) (List.any_eq_false.1 e x hx)
      refine no ⟨μ, fun i hi => ?_, fun i hi x hx => C.sign i hi x (List.mem_filter.1 hx).1,
        fun x hx => C.zero x (List.mem_filter.1 hx).1, ?_⟩
      · rw [ann_filter]
        have A := C.ann i hi
        rw [ann_iff_dot] at A ⊢
        intro S hS
        refine Eq.trans ?_ (A S hS)
        rw [dot_arrOn, dot_arrOn]
        congr 1
        refine List.map_congr_left (fun x hx => ?_)
        cases q : d x
        · rfl
        · show 0 * mon S x = μ i x * mon S x
          rw [off x hx q i hi]
      · obtain ⟨i, hi, x, hx, nz⟩ := C.some
        refine ⟨i, hi, x, List.mem_filter.2 ⟨hx, ?_⟩, nz⟩
        cases q : d x
        · rfl
        · exact absurd (off x hx q i hi) nz
    · obtain ⟨x, hx, h⟩ := List.any_eq_true.1 e
      have h := Bool.and_eq_true_iff.1 h
      exact ⟨x, hx, h.1, (coreB_iff N v Q x).1 h.2⟩
  · rintro hit ⟨μ, C⟩
    have E : Cert k N P lab (fun i x => if !d x then μ i x else 0) := by
      refine ⟨fun i hi => (ann_filter _ _).1 (C.ann i hi), fun i hi x hx => ?_, fun x hx => ?_, ?_⟩
      · cases q : d x
        · exact C.sign i hi x (List.mem_filter.2 ⟨hx, by rw [q]; rfl⟩)
        · exact ⟨fun _ => Int.le_refl 0, fun _ => Int.le_refl 0⟩
      · cases q : d x
        · exact C.zero x (List.mem_filter.2 ⟨hx, by rw [q]; rfl⟩)
        · show sumN N (fun _ => 0) = 0
          simpa using sumN_lin 0 0 (fun _ => 0) (fun _ => 0) N
      · obtain ⟨i, hi, x, hx, nz⟩ := C.some
        have m := List.mem_filter.1 hx
        refine ⟨i, hi, x, m.1, ?_⟩
        show (if (!d x) = true then μ i x else 0) ≠ 0
        rw [ite_eq_left m.2]; exact nz
    obtain ⟨A, l, hA, S, e, i, hi, li⟩ := cert_sol hk H V small E
    obtain ⟨Q, K, _, act⟩ := component V.sys S hi li
    obtain ⟨x, hx, dx, j, hj, qj, vj⟩ := hit Q K
    have lj := act j hj qj
    have := e j hj x hx
    rw [dx] at this
    have : A * 0 = l j * v j x := this
    have := Int.mul_pos lj vj
    omega

/-! ### Unit rays below five quarters -/
def sgn (m : Int) : Int := if 0 < m then 1 else if m < 0 then -1 else 0

theorem sgn_cases (m : Int) : (0 < m ∧ sgn m = 1) ∨ (m < 0 ∧ sgn m = -1) ∨ (m = 0 ∧ sgn m = 0) := by
  unfold sgn
  by_cases a : 0 < m
  · exact Or.inl ⟨a, ite_eq_left a⟩
  · rw [ite_eq_right a]
    by_cases b : m < 0
    · exact Or.inr (Or.inl ⟨b, ite_eq_left b⟩)
    · exact Or.inr (Or.inr ⟨by omega, ite_eq_right b⟩)

/-- Below 5·2^(k-2) positive points a nonzero order-k array is a multiple of a -1, 0, 1 array. -/
theorem unit_ray (j : Nat) {P : List (ι → Bool)} (H : Apt P) {μ : (ι → Bool) → Int} (A : Ann (j+2) (arrOn P μ))
    (nz : ∃ x ∈ P, μ x ≠ 0) (small : pos (arrOn P μ) < 5 * 2^j) :
    ∃ (c : Int) (u : (ι → Bool) → Int), 0 < c ∧ (∀ x ∈ P, μ x = c * u x) ∧ (∀ x, u x = -1 ∨ u x = 0 ∨ u x = 1) := by
  obtain ⟨x0, hx0, n0⟩ := nz
  have m0 : (μ x0, x0) ∈ arrOn P μ := mem_arrOn.2 ⟨hx0, rfl, n0⟩
  obtain ⟨_, c, hc, h⟩ := gap_shape j _ (arrOn_good H μ) (fun e => by rw [e] at m0; exact List.not_mem_nil m0) A small
  have abs : ∃ d : Int, 0 < d ∧ (c = d ∨ c = -d) := by
    by_cases p : 0 < c
    · exact ⟨c, p, Or.inl rfl⟩
    · exact ⟨-c, by omega, Or.inr (by omega)⟩
  obtain ⟨d, hd, cd⟩ := abs
  refine ⟨d, fun x => sgn (μ x), hd, fun x hx => ?_, fun x => ?_⟩
  · show μ x = d * sgn (μ x)
    by_cases z : μ x = 0
    · rcases sgn_cases (μ x) with s | s | s
      · omega
      · omega
      · rw [s.2, z, Int.mul_zero]
    · have t : μ x = c ∨ μ x = -c := h (μ x, x) (mem_arrOn.2 ⟨hx, rfl, z⟩)
      rcases sgn_cases (μ x) with s | s | s <;> rw [s.2] <;> omega
  · rcases sgn_cases (μ x) with s | s | s
    · exact Or.inr (Or.inr s.2)
    · exact Or.inl s.2
    · exact Or.inr (Or.inl s.2)

/-- Adding up at most: pointwise bounds pass to the finite sum. -/
theorem sumN_le : ∀ n {f g : Nat → Int}, (∀ i, i < n → f i ≤ g i) → sumN n f ≤ sumN n g
  | 0, _, _, _ => Int.le_refl 0
  | n+1, f, g, h => by
      have a := sumN_le n (fun i hi => h i (Nat.lt_succ_of_lt hi))
      have b := h n (Nat.lt_succ_self n)
      show sumN n f + f n ≤ sumN n g + g n
      omega

theorem sumN_delta (j : Nat) : ∀ n, sumN n (fun i => if i = j then 1 else 0) = if j < n then 1 else 0
  | 0 => by rw [ite_eq_right (Nat.not_lt_zero j)]; rfl
  | n+1 => by
      show sumN n _ + (if n = j then 1 else 0) = _
      rw [sumN_delta j n]
      by_cases a : n = j
      · rw [ite_eq_left a, ite_eq_right (by omega : ¬ j < n), ite_eq_left (by omega : j < n + 1)]; rfl
      · rw [ite_eq_right a]
        by_cases b : j < n
        · rw [ite_eq_left b, ite_eq_left (by omega : j < n + 1)]; rfl
        · rw [ite_eq_right b, ite_eq_right (by omega : ¬ j < n + 1)]; rfl

/-- **Theorem 3, partition form.** With unit rays a certificate exists exactly when some nonempty set of
active tokens has rays that sum to zero with all weights one. -/
theorem partition_iff {k N P} (hk : 2 ≤ k) (H : Apt P) {lab : (ι → Bool) → Nat} {v} (V : Rays k N P lab v)
    (small : ∀ i, i < N → (P.filter (wins lab i)).length < cap k)
    (unit : ∀ i, i < N → ∀ x ∈ P, v i x = -1 ∨ v i x = 0 ∨ v i x = 1) :
    (∃ μ, Cert k N P lab μ) ↔ ∃ Q : Nat → Bool, (∃ i, i < N ∧ Q i = true) ∧
      Sol N P v (fun i => if Q i then 1 else 0) := by
  constructor
  · intro h
    obtain ⟨Q, K⟩ := (recognition hk H V small).1 h
    exact ⟨Q, K.some, comp_unit V.sys unit K⟩
  · rintro ⟨Q, ⟨i, hi, qi⟩, S⟩
    obtain ⟨Q', K, _⟩ := component V.sys S hi (by rw [qi]; decide)
    exact (recognition hk H V small).2 ⟨Q', K⟩

/-- In a partition no observation is a negative point of two members, and each negative point of a member
is a positive point of another. So the positive halves and the negative halves tile the same set. -/
theorem partition_tiles {N} {X : Type} {P : List X} {w v} (R : RaySys N P w v)
    (unit : ∀ i, i < N → ∀ x ∈ P, v i x = -1 ∨ v i x = 0 ∨ v i x = 1) {Q : Nat → Bool}
    (S : Sol N P v (fun i => if Q i then 1 else 0)) {x} (hx : x ∈ P) {i} (hi : i < N) (qi : Q i = true) (ni : v i x < 0) :
    (∃ j, j < N ∧ Q j = true ∧ 0 < v j x) ∧ ∀ i', i' < N → Q i' = true → v i' x < 0 → i = i' := by
  obtain ⟨j, hj, lj, vj⟩ := S.no_leak hi (by rw [qi]; decide) hx ni
  have qj : Q j = true := by
    cases q : Q j
    · rw [q] at lj; exact absurd lj (Int.lt_irrefl 0)
    · rfl
  refine ⟨⟨j, hj, qj, vj⟩, fun i' hi' qi' ni' => ?_⟩
  by_cases e : i = i'
  · exact e
  exfalso
  have b := sumN_le N (f := fun m => (if Q m then 1 else 0) * v m x)
    (g := fun m => 1 * (if m = j then 1 else 0) + -1 * (1 * (if m = i then 1 else 0) + 1 * (if m = i' then 1 else 0))) (fun m hm => by
      show (if Q m then 1 else 0) * v m x ≤ _
      have um := unit m hm x hx
      have oth : m ≠ j → v m x ≤ 0 := R.others hx hm hj vj
      by_cases a : m = j
      · clear oth
        have ji : m ≠ i := fun e => by rw [← a] at vj; rw [← e] at ni; omega
        have ji' : m ≠ i' := fun e => by rw [← a] at vj; rw [← e] at ni'; omega
        rw [ite_eq_left a, ite_eq_right ji, ite_eq_right ji', a, qj]
        rw [a] at um
        show 1 * v j x ≤ _
        omega
      · rw [ite_eq_right a]
        have o := oth a
        clear oth
        by_cases c : m = i
        · have c' : m ≠ i' := fun e' => e (c.symm.trans e')
          rw [ite_eq_left c, ite_eq_right c', c, qi]
          rw [c] at um
          show 1 * v i x ≤ _
          omega
        · rw [ite_eq_right c]
          by_cases c' : m = i'
          · rw [ite_eq_left c', c', qi']
            rw [c'] at um
            show 1 * v i' x ≤ _
            omega
          · rw [ite_eq_right c']
            cases Q m
            · show 0 * v m x ≤ _
              rw [Int.zero_mul]; decide
            · show 1 * v m x ≤ _
              omega)
  rw [S.zero x hx, sumN_lin 1 (-1) (fun m => if m = j then 1 else 0), sumN_lin 1 1, sumN_delta, sumN_delta, sumN_delta,
    ite_eq_left hj, ite_eq_left hi, ite_eq_left hi'] at b
  omega
end Repair
end I2
