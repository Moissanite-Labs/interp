import TopIdObstructions.Cube
/-
Signed arrays as finite lists of weighted points over any coordinate type, the one-sided bound
2^k (known, Kahle 2010) and the choice of k+1 pivot coordinates.
-/
namespace I2

/-! ## Signed arrays: finite lists of weighted points over any coordinate type -/
section Arrays
variable {ι : Type}

abbrev Arr (ι : Type) := List (Int × (ι → Bool))

def sm (L : Arr ι) : Int := (L.map (fun a => a.1)).sum
def side (i : ι) (b : Bool) (L : Arr ι) : Arr ι := L.filter (fun a => a.2 i == b)
def pos (L : Arr ι) : Nat := (L.filter (fun a => decide (0 < a.1))).length

/-- `Ann k L`: the signed array annihilates every product of at most k literals. -/
def Ann : Nat → Arr ι → Prop
  | 0, L => sm L = 0
  | k+1, L => sm L = 0 ∧ ∀ i b, Ann k (side i b L)

/-- Nonzero weights on pairwise distinct points. -/
def Good (L : Arr ι) : Prop :=
  (∀ a ∈ L, a.1 ≠ 0) ∧ L.Pairwise (fun a b => ∃ i, a.2 i ≠ b.2 i)

theorem sm_cons (a) (L : Arr ι) : sm (a :: L) = a.1 + sm L := by
  unfold sm; rw [List.map_cons, List.sum_cons]

theorem side_cons (i b a) (L : Arr ι) :
    side i b (a :: L) = if a.2 i = b then a :: side i b L else side i b L := by
  unfold side
  by_cases h : a.2 i = b
  · rw [ite_eq_left h, List.filter_cons_of_pos (by rw [h]; exact beq_self_eq_true b)]
  · rw [ite_eq_right h, List.filter_cons_of_neg (by
      intro z; exact h (eq_of_beq z))]

theorem pos_cons (a) (L : Arr ι) : pos (a :: L) = (if 0 < a.1 then 1 else 0) + pos L := by
  unfold pos
  by_cases h : 0 < a.1
  · rw [ite_eq_left h, List.filter_cons_of_pos (p := fun a : Int × (ι → Bool) => decide (0 < a.1)) (decide_eq_true h), List.length_cons]; omega
  · rw [ite_eq_right h, List.filter_cons_of_neg (by
      intro z; exact h (of_decide_eq_true z))]; omega

theorem mem_side {i : ι} {b} {L : Arr ι} {a} : a ∈ side i b L ↔ a ∈ L ∧ a.2 i = b := by
  unfold side
  rw [List.mem_filter]
  exact ⟨fun h => ⟨h.1, eq_of_beq h.2⟩, fun h => ⟨h.1, by rw [h.2]; exact beq_self_eq_true b⟩⟩

theorem sm_split (i : ι) : ∀ L : Arr ι, sm L = sm (side i true L) + sm (side i false L)
  | [] => rfl
  | a :: L => by
      have h := sm_split i L
      rw [side_cons, side_cons, sm_cons]
      cases e : a.2 i
      · rw [ite_eq_right (by decide), ite_eq_left rfl, sm_cons]; omega
      · rw [ite_eq_left rfl, ite_eq_right (by decide), sm_cons]; omega

theorem pos_split (i : ι) : ∀ L : Arr ι, pos L = pos (side i true L) + pos (side i false L)
  | [] => rfl
  | a :: L => by
      have h := pos_split i L
      rw [side_cons, side_cons, pos_cons]
      cases e : a.2 i
      · rw [ite_eq_right (show ¬(false = true) by decide), ite_eq_left (show false = false from rfl), pos_cons]; omega
      · rw [ite_eq_left (show true = true from rfl), ite_eq_right (show ¬(true = false) by decide), pos_cons]; omega

theorem good_side (i : ι) (b) {L : Arr ι} (G : Good L) : Good (side i b L) :=
  ⟨fun a h => G.1 a (mem_side.1 h).1, G.2.filter _⟩

theorem side_comm (i j : ι) (b c) : ∀ L : Arr ι, side i b (side j c L) = side j c (side i b L)
  | [] => rfl
  | a :: L => by
      have h := side_comm i j b c L
      rw [side_cons j c a L, side_cons i b a L]
      by_cases p : a.2 j = c
      · by_cases q : a.2 i = b
        · rw [ite_eq_left p, ite_eq_left q, side_cons, side_cons, ite_eq_left p, ite_eq_left q, h]
        · rw [ite_eq_left p, ite_eq_right q, side_cons, ite_eq_right q, h]
      · by_cases q : a.2 i = b
        · rw [ite_eq_right p, ite_eq_left q, side_cons, ite_eq_right p, h]
        · rw [ite_eq_right p, ite_eq_right q, h]

theorem ann_sum : ∀ {k} {L : Arr ι}, Ann k L → sm L = 0
  | 0, _, h => h
  | _+1, _, h => h.1

theorem ann_pred : ∀ {k} {L : Arr ι}, Ann (k+1) L → Ann k L
  | 0, _, h => h.1
  | _+1, _, h => ⟨h.1, fun i b => ann_pred (h.2 i b)⟩

/-- Nonempty with zero sum: two distinct atoms, separated by some coordinate. -/
theorem two_sides {L : Arr ι} (G : Good L) (ne : L ≠ []) (z : sm L = 0) :
    ∃ i, side i true L ≠ [] ∧ side i false L ≠ [] := by
  match L, G, ne, z with
  | [], _, ne, _ => exact absurd rfl ne
  | [a], G, _, z =>
    have h : a.1 + 0 = 0 := z
    exact absurd (by omega) (G.1 a (.head _))
  | a :: b :: L, G, _, _ =>
    obtain ⟨i, hi⟩ := (List.pairwise_cons.1 G.2).1 b (.head _)
    refine ⟨i, ?_⟩
    have ma : ∀ v, a.2 i = v → side i v (a :: b :: L) ≠ [] := fun v e z =>
      List.not_mem_nil (z ▸ mem_side.2 ⟨.head _, e⟩ : a ∈ ([] : Arr ι))
    have mb : ∀ v, b.2 i = v → side i v (a :: b :: L) ≠ [] := fun v e z =>
      List.not_mem_nil (z ▸ mem_side.2 ⟨.tail _ (.head _), e⟩ : b ∈ ([] : Arr ι))
    cases ea : a.2 i <;> cases eb : b.2 i
    · exact absurd (ea.trans eb.symm) hi
    · exact ⟨mb _ eb, ma _ ea⟩
    · exact ⟨ma _ ea, mb _ eb⟩
    · exact absurd (ea.trans eb.symm) hi

theorem pos_of_zero {L : Arr ι} (G : Good L) (ne : L ≠ []) (z : sm L = 0) : 1 ≤ pos L := by
  have aux : ∀ M : Arr ι, pos M = 0 → (∀ a ∈ M, a.1 ≠ 0) → sm M ≤ 0 ∧ (sm M = 0 → M = []) := by
    intro M
    induction M with
    | nil => intro _ _; exact ⟨Int.le_refl 0, fun _ => rfl⟩
    | cons a M ih =>
      intro p g
      rw [pos_cons] at p
      have na : ¬ 0 < a.1 := by intro h; rw [ite_eq_left h] at p; omega
      have h := ih (by omega) (fun x hx => g x (.tail _ hx))
      have a0 := g a (.head _)
      rw [sm_cons]
      exact ⟨by omega, fun e => by omega⟩
  by_cases h : pos L = 0
  · exact absurd ((aux L h G.1).2 z) ne
  · omega

/-- One-sided support bound (known: Kahle, Lemma 9). -/
theorem one_sided : ∀ k (L : Arr ι), Good L → L ≠ [] → Ann k L → 2^k ≤ pos L
  | 0, _, G, ne, A => pos_of_zero G ne A
  | k+1, L, G, ne, A => by
      obtain ⟨i, h1, h2⟩ := two_sides G ne A.1
      have a := one_sided k _ (good_side i true G) h1 (A.2 i true)
      have b := one_sided k _ (good_side i false G) h2 (A.2 i false)
      rw [pos_split i L, Nat.pow_succ]; omega

/-! ### Fibres over n pivot coordinates -/
def nx (q : Nat → ι) : Nat → ι := fun t => q (t+1)

def fib : (n : Nat) → (Nat → ι) → Cube n → Arr ι → Arr ι
  | 0, _, _, L => L
  | n+1, q, u, L => fib n (nx q) u.2 (side (q 0) u.1 L)

def chi : (n : Nat) → Cube n → Int
  | 0, _ => 1
  | n+1, u => if u.1 then - chi n u.2 else chi n u.2

/-- Parity-twisted marginal on the pivots. -/
def tw (n : Nat) (q : Nat → ι) (L : Arr ι) (u : Cube n) : Int := chi n u * sm (fib n q u L)

theorem fib_side : ∀ n (q : Nat → ι) (u) (i b) (L : Arr ι),
    fib n q u (side i b L) = side i b (fib n q u L)
  | 0, _, _, _, _, _ => rfl
  | n+1, q, u, i, b, L => by
      simp only [fib]
      rw [side_comm, fib_side n]

theorem good_fib : ∀ n (q : Nat → ι) (u) (L : Arr ι), Good L → Good (fib n q u L)
  | 0, _, _, _, G => G
  | n+1, q, u, _, G => good_fib n (nx q) u.2 _ (good_side _ _ G)

theorem mem_fib : ∀ n (q : Nat → ι) (u) (L : Arr ι) a, a ∈ fib n q u L →
    a ∈ L ∧ ∀ t, t < n → a.2 (q t) = co n t u
  | 0, _, _, _, _, h => ⟨h, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  | n+1, q, u, L, a, h => by
      have r := mem_fib n (nx q) u.2 _ a h
      have s := mem_side.1 r.1
      refine ⟨s.1, fun t ht => ?_⟩
      match t with
      | 0 => exact s.2
      | t+1 => exact r.2 t (by omega)

theorem tw_split (n) (q : Nat → ι) (i : ι) (L : Arr ι) (u) :
    tw n q L u = tw n q (side i true L) u + tw n q (side i false L) u := by
  unfold tw
  rw [fib_side, fib_side, ← Int.mul_add, ← sm_split]

/-- Annihilating j literals means the twisted marginal has degree < n - j. -/
theorem tw_low : ∀ n j (q : Nat → ι) (L : Arr ι), Ann j L → Low n (n - j) (tw n q L)
  | 0, j, q, L, A => by
      rw [Nat.zero_sub]
      intro u
      show 1 * sm L = 0
      rw [ann_sum A]; rfl
  | n+1, j, q, L, A => by
      have sp : ∀ u, tw (n+1) q L (true, u) - tw (n+1) q L (false, u)
          = (-1) * tw n (nx q) L u + 0 * tw n (nx q) L u := by
        intro u
        rw [tw_split n (nx q) (q 0) L u]
        show - chi n u * sm (fib n (nx q) u (side (q 0) true L))
          - chi n u * sm (fib n (nx q) u (side (q 0) false L)) = _
        rw [Int.neg_mul]; unfold tw; omega
      have dif : ∀ r, Low n r (tw n (nx q) L) →
          Low n r (fun u => tw (n+1) q L (true, u) - tw (n+1) q L (false, u)) :=
        fun r H => low_congr n r _ _ (fun u => (sp u).symm) (low_lin n r (-1) 0 _ _ H H)
      match j, A with
      | 0, A =>
        rw [Nat.sub_zero]
        refine ⟨?_, dif n (tw_low n 0 (nx q) L A)⟩
        have top : ∀ m (f : Cube m → Int), Low m (m+1) f := by
          intro m
          induction m with
          | zero => intro f; trivial
          | succ m ih => intro f; exact ⟨low_mono m (m+1) _ (ih _), ih _⟩
        exact top n _
      | j+1, A =>
        have a0 : Low n (n - j) (fun u => tw (n+1) q L (false, u)) :=
          low_congr n (n-j) _ _ (fun _ => rfl) (tw_low n j (nx q) _ (A.2 (q 0) false))
        have a1 : Low n (n - j) (tw n (nx q) (side (q 0) true L)) :=
          tw_low n j (nx q) _ (A.2 (q 0) true)
        have e : n + 1 - (j+1) = n - j := by omega
        rw [e]
        by_cases z : n - j = 0
        · rw [z] at a0 a1 ⊢
          have b0 := (low_zero n _).1 a0
          have b1 := (low_zero n _).1 a1
          intro u
          match u with
          | (false, v) => exact b0 v
          | (true, v) =>
            show - chi n v * sm (fib n (nx q) v (side (q 0) true L)) = 0
            have := b1 v
            unfold tw at this
            rw [Int.neg_mul, this]; rfl
        · obtain ⟨s, hs⟩ : ∃ s, n - j = s + 1 := ⟨n - j - 1, by omega⟩
          have b := dif (n - (j+1)) (tw_low n (j+1) (nx q) L A)
          have es : n - (j+1) = s := by omega
          rw [es] at b
          rw [hs] at a0 ⊢
          exact ⟨a0, b⟩

/-- Constructive choice of pivots. -/
theorem pivots : ∀ j (L : Arr ι), Good L → L ≠ [] → Ann j L →
    2^(j+1) ≤ pos L ∨ ∃ q : Nat → ι, ∃ u, tw (j+1) q L u ≠ 0
  | 0, L, G, ne, A => by
      obtain ⟨i, h1, h2⟩ := two_sides G ne A
      have s := sm_split i L
      have z : sm L = 0 := A
      by_cases t : sm (side i true L) = 0
      · left
        have a := pos_of_zero (good_side i true G) h1 t
        have b := pos_of_zero (good_side i false G) h2 (by omega)
        rw [pos_split i L]; omega
      · refine Or.inr ⟨fun _ => i, (true, ()), ?_⟩
        show (-1) * sm (side i true L) ≠ 0
        omega
  | j+1, L, G, ne, A => by
      obtain ⟨i, h1, h2⟩ := two_sides G ne A.1
      have lift : ∀ b, (∃ q : Nat → ι, ∃ u, tw (j+1) q (side i b L) u ≠ 0) →
          ∃ q : Nat → ι, ∃ u, tw (j+1+1) q L u ≠ 0 := by
        rintro b ⟨q, u, h⟩
        refine ⟨fun t => match t with | 0 => i | t+1 => q t, (b, u), ?_⟩
        cases b
        · exact h
        · show - chi (j+1) u * sm (fib (j+1) q u (side i true L)) ≠ 0
          unfold tw at h
          rw [Int.neg_mul]; omega
      rcases pivots j _ (good_side i true G) h1 (A.2 i true) with a | a
      · rcases pivots j _ (good_side i false G) h2 (A.2 i false) with b | b
        · left; rw [pos_split i L, Nat.pow_succ]; omega
        · exact Or.inr (lift false b)
      · exact Or.inr (lift true a)

def ind (x : Int) : Nat := if 0 < x then 1 else 0

theorem count_two : ∀ n (q : Nat → ι) (L : Arr ι) (f g : Cube n → Int),
    (∀ u, ind (chi n u * f u) + ind (chi n u * g u) ≤ pos (fib n q u L)) →
    V n f + V n g ≤ pos L
  | 0, _, L, f, g, h => by
      have := h ()
      simp only [chi, Int.one_mul, ind, fib] at this
      exact this
  | n+1, q, L, f, g, h => by
      have a := count_two n (nx q) (side (q 0) false L) (fun u => f (false,u)) (fun u => g (false,u))
        (fun u => h (false, u))
      have b := count_two n (nx q) (side (q 0) true L) (fun u => - f (true,u)) (fun u => - g (true,u))
        (fun u => by
          have e := h (true, u)
          have k : ∀ x : Int, chi (n+1) (true,u) * x = chi n u * (-x) := fun x => by
            show - chi n u * x = _
            rw [Int.neg_mul, Int.mul_neg]
          rw [k, k] at e
          exact e)
      simp only [V]
      rw [pos_split (q 0) L]; omega

theorem count_part : ∀ n (q : Nat → ι) (L K : Arr ι) (f : Cube n → Int),
    (∀ u, ind (chi n u * f u) + pos (fib n q u K) ≤ pos (fib n q u L)) →
    V n f + pos K ≤ pos L
  | 0, _, L, K, f, h => by
      have := h ()
      simp only [chi, Int.one_mul, ind, fib] at this
      exact this
  | n+1, q, L, K, f, h => by
      have a := count_part n (nx q) (side (q 0) false L) (side (q 0) false K) (fun u => f (false,u))
        (fun u => h (false, u))
      have b := count_part n (nx q) (side (q 0) true L) (side (q 0) true K) (fun u => - f (true,u))
        (fun u => by
          have e := h (true, u)
          have k : ∀ x : Int, chi (n+1) (true,u) * x = chi n u * (-x) := fun x => by
            show - chi n u * x = _
            rw [Int.neg_mul, Int.mul_neg]
          rw [k] at e
          exact e)
      simp only [V]
      rw [pos_split (q 0) L, pos_split (q 0) K]; omega

theorem chi_sq : ∀ n (u : Cube n), chi n u = 1 ∨ chi n u = -1
  | 0, _ => Or.inl rfl
  | n+1, (true, u) => by
      show - chi n u = 1 ∨ - chi n u = -1
      have := chi_sq n u; omega
  | n+1, (false, u) => chi_sq n u

theorem ind_sm (L : Arr ι) : ind (sm L) ≤ pos L := by
  have aux : ∀ M : Arr ι, pos M = 0 → sm M ≤ 0 := by
    intro M
    induction M with
    | nil => intro _; exact Int.le_refl 0
    | cons a M ih =>
      intro p
      rw [pos_cons] at p
      have na : ¬ 0 < a.1 := by intro h; rw [ite_eq_left h] at p; omega
      have := ih (by omega)
      rw [sm_cons]; omega
  unfold ind
  by_cases h : 0 < sm L
  · rw [ite_eq_left h]
    by_cases z : pos L = 0
    · have := aux L z; omega
    · omega
  · rw [ite_eq_right h]; omega

/-- Sign bookkeeping in one fibre: a, b are the two split sums. -/
theorem fibre_signs (e a b c : Int) (he : e = 1 ∨ e = -1) (h : e * a + e * b = c) :
    ind (e * c) + ind (e * (c * ((e * a) * (e * b)))) ≤ ind a + ind b := by
  have key : ∀ a b : Int, ind (a+b) + ind ((a+b)*(a*b)) ≤ ind a + ind b := by
    intro a b
    unfold ind
    by_cases p : 0 < a <;> by_cases q : 0 < b
    · rw [ite_eq_left p, ite_eq_left q]; split <;> split <;> omega
    · have m : a * b ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      by_cases r : 0 < a + b
      · have : ¬ 0 < (a+b)*(a*b) := by
          have := Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ a+b by omega) m; omega
        rw [ite_eq_left p, ite_eq_right q, ite_eq_left r, ite_eq_right this]; omega
      · rw [ite_eq_left p, ite_eq_right q, ite_eq_right r]; split <;> omega
    · have m : a * b ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      by_cases r : 0 < a + b
      · have : ¬ 0 < (a+b)*(a*b) := by
          have := Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ a+b by omega) m; omega
        rw [ite_eq_right p, ite_eq_left q, ite_eq_left r, ite_eq_right this]; omega
      · rw [ite_eq_right p, ite_eq_left q, ite_eq_right r]; split <;> omega
    · have m : 0 ≤ a * b := Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      have r : ¬ 0 < a + b := by omega
      have : ¬ 0 < (a+b)*(a*b) := by
        have := Int.mul_nonpos_of_nonpos_of_nonneg (show a+b ≤ 0 by omega) m; omega
      rw [ite_eq_right p, ite_eq_right q, ite_eq_right r, ite_eq_right this]; omega
  rcases he with rfl | rfl
  · have hc : c = a + b := by omega
    subst hc
    simp only [Int.one_mul]
    exact key a b
  · have hc : c = -(a + b) := by omega
    subst hc
    have k := key a b
    have e1 : (-1 : Int) * -(a+b) = a+b := by omega
    have e2 : (-1 : Int) * (-(a+b) * (-1 * a * (-1 * b))) = (a+b)*(a*b) := by
      have : (-1 : Int) * a * (-1 * b) = a * b := by
        rw [Int.neg_one_mul, Int.neg_one_mul, Int.neg_mul_neg]
      rw [this, Int.neg_one_mul, Int.neg_mul, Int.neg_neg]
    rw [e1, e2]
    exact k

theorem v_pow (n r) (f : Cube n → Int) (hr : r ≤ n) (H : Low n r f) (u) (h : f u ≠ 0) :
    2^n ≤ 2^r * V n f := by
  by_cases c : 2^r * V n f < 2^n
  · exact absurd (violators n r f hr H c u) h
  · omega

theorem nil_or {α : Type} : ∀ L : List α, L = [] ∨ L ≠ []
  | [] => Or.inl rfl
  | _ :: _ => Or.inr (List.cons_ne_nil _ _)

theorem nil_of {α : Type} : ∀ L : List α, (∀ a, a ∉ L) → L = []
  | [], _ => rfl
  | a :: _, h => absurd (List.Mem.head _) (h a)
end Arrays

/-! ## Fidelity: `Ann k` is annihilation of all monomials of degree at most k -/
section Fidelity
variable {ι : Type}
/-- Keep the atoms on which every coordinate in S equals 1. Its sum is the moment of ∏_{i∈S} x_i. -/
def ones : List ι → Arr ι → Arr ι
  | [], L => L
  | i :: S, L => ones S (side i true L)

theorem ones_side (i b) : ∀ (S : List ι) (L : Arr ι), ones S (side i b L) = side i b (ones S L)
  | [], _ => rfl
  | j :: S, L => by
      show ones S (side j true (side i b L)) = side i b (ones S (side j true L))
      rw [side_comm, ones_side i b S]

theorem ann_iff_monomials : ∀ k (L : Arr ι),
    Ann k L ↔ ∀ S : List ι, S.length ≤ k → sm (ones S L) = 0
  | 0, L => ⟨fun h S hS => by
        match S, hS with
        | [], _ => exact h, fun h => h [] (Nat.le_refl 0)⟩
  | k+1, L => by
      constructor
      · intro h S hS
        match S, hS with
        | [], _ => exact h.1
        | i :: S, hS =>
          exact (ann_iff_monomials k _).1 (h.2 i true) S (Nat.le_of_succ_le_succ hS)
      · intro h
        have ht : ∀ i (S : List ι), S.length ≤ k → sm (ones S (side i true L)) = 0 :=
          fun i S hS => h (i :: S) (Nat.succ_le_succ hS)
        refine ⟨h [] (Nat.zero_le _), fun i b => (ann_iff_monomials k _).2 (fun S hS => ?_)⟩
        cases b
        · have s := sm_split i (ones S L)
          rw [← ones_side, ← ones_side] at s
          have a := ht i S hS
          have c := h S (Nat.le_succ_of_le hS)
          omega
        · exact ht i S hS
end Fidelity

end I2
