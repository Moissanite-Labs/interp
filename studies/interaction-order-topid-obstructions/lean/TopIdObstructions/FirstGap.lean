import TopIdObstructions.Arrays
/-
Theorem 1A: no positive support size lies strictly between 2^k and 5·2^(k-2), for every k ≥ 2 and
every coordinate type, with the block-cube form below the gap and sharpness for every k ≥ 2.
-/
namespace I2

section Gap
variable {ι : Type}

/-- **One-sided 5/4 gap.** Fewer than 5·2^j positive atoms (k = j+2) forces a signed block cube:
every pivot fibre is one atom of weight ±c, and every coordinate is constant or a literal of a pivot. -/
theorem gap (j : Nat) (L : Arr ι) (G : Good L) (ne : L ≠ []) (A : Ann (j+2) L)
    (small : pos L < 5 * 2^j) :
    ∃ q : Nat → ι, ∃ c : Int, c ≠ 0 ∧
      (∀ u : Cube (j+3), ∃ x, fib (j+3) q u L = [(chi (j+3) u * c, x)]) ∧
      (∀ y, (∃ s, ∀ a ∈ L, a.2 y = s) ∨
        ∃ t, t < j+3 ∧ ∃ s : Bool, ∀ a ∈ L, (a.2 y = true ↔ a.2 (q t) = s)) := by
  have p2 : 2^(j+2) = 4 * 2^j := by rw [Nat.pow_add]; omega
  have p3 : 2^(j+3) = 8 * 2^j := by rw [Nat.pow_add]; omega
  have pp : 0 < 2^j := Nat.two_pow_pos j
  rcases pivots (j+2) L G ne A with h | ⟨q, u0, h0⟩
  · have : 2^(j+2+1) = 8 * 2^j := p3
    exfalso; omega
  have H1 : Low (j+3) 1 (tw (j+3) q L) := by
    have := tw_low (j+3) (j+2) q L A
    rwa [show j+3-(j+2) = 1 by omega] at this
  have h0' : tw (j+3) q L u0 ≠ 0 := h0
  have hcst := fun u => low_const (j+3) _ H1 u u0
  have hc : ∃ c, c = tw (j+3) q L u0 := ⟨_, rfl⟩
  obtain ⟨c, ec⟩ := hc
  rw [← ec] at h0' hcst
  have Vc : 4 * 2^j ≤ V (j+3) (fun _ => c) := by
    have := v_pow (j+3) 1 (fun _ => c) (by omega)
      (low_congr _ _ _ _ hcst H1) u0 h0'
    omega
  have H2 : ∀ y b, Low (j+3) 2 (tw (j+3) q (side y b L)) := fun y b => by
    have := tw_low (j+3) (j+1) q _ (A.2 y b)
    rwa [show j+3-(j+1) = 2 by omega] at this
  have sp : ∀ y u, tw (j+3) q (side y true L) u + tw (j+3) q (side y false L) u = c :=
    fun y u => by rw [← tw_split]; exact hcst u
  -- the product of the two split functions vanishes
  have prod0 : ∀ y u, tw (j+3) q (side y true L) u * tw (j+3) q (side y false L) u = 0 := by
    intro y u
    have P : Low (j+3) 3 (fun u => c * (tw (j+3) q (side y true L) u * tw (j+3) q (side y false L) u)) :=
      low_one_mul _ 3 (fun _ => c) _ (low_congr _ _ _ _ hcst H1)
        (low_two_mul _ _ _ (H2 y true) (H2 y false))
    by_cases z : c * (tw (j+3) q (side y true L) u * tw (j+3) q (side y false L) u) = 0
    · rcases Int.mul_eq_zero.1 z with z | z
      · exact absurd z h0'
      · exact z
    · have Vp := v_pow (j+3) 3 _ (by omega) P u z
      have tot := count_two (j+3) q L (fun _ => c)
        (fun u => c * (tw (j+3) q (side y true L) u * tw (j+3) q (side y false L) u)) (fun v => by
          have f := fibre_signs (chi (j+3) v) (sm (side y true (fib (j+3) q v L)))
            (sm (side y false (fib (j+3) q v L))) c (chi_sq _ v) (by
              have := sp y v
              unfold tw at this
              rw [fib_side, fib_side] at this
              exact this)
          have i1 := ind_sm (side y true (fib (j+3) q v L))
          have i2 := ind_sm (side y false (fib (j+3) q v L))
          have ps := pos_split y (fib (j+3) q v L)
          unfold tw
          rw [fib_side, fib_side]
          omega)
      omega
  have bool : ∀ y b u, tw (j+3) q (side y b L) u = 0 ∨ tw (j+3) q (side y b L) u = c := by
    intro y b u
    have s := sp y u
    rcases Int.mul_eq_zero.1 (prod0 y u) with z | z <;> cases b <;> omega
  -- a facet on which the b-part has zero sums carries no b-atoms at all
  have facet : ∀ y b t s, t < j+3 → (∀ u, co (j+3) t u = s → tw (j+3) q (side y b L) u = 0) →
      side (q t) s (side y b L) = [] := by
    intro y b t s ht hz
    rcases nil_or (side (q t) s (side y b L)) with e | e
    · exact e
    · have low := one_sided j _ (good_side (q t) s (good_side y b G)) e ((A.2 y b).2 (q t) s)
      have tot := count_part (j+3) q L (side (q t) s (side y b L)) (fun _ => c) (fun v => by
        have ps := pos_split y (fib (j+3) q v L)
        have tv := hcst v
        have cs := chi_sq (j+3) v
        by_cases cv : co (j+3) t v = s
        · have z := hz v cv
          have s0 := sp y v
          have hb : pos (fib (j+3) q v (side (q t) s (side y b L)))
              ≤ pos (side y b (fib (j+3) q v L)) := by
            rw [fib_side, fib_side]
            have := pos_split (q t) (side y b (fib (j+3) q v L))
            cases s <;> omega
          have hn : ind (chi (j+3) v * c) ≤ pos (side y (!b) (fib (j+3) q v L)) := by
            have w : tw (j+3) q (side y (!b) L) v = c := by
              cases b
              · show tw (j+3) q (side y true L) v = c
                omega
              · show tw (j+3) q (side y false L) v = c
                omega
            have w2 : chi (j+3) v * c = sm (side y (!b) (fib (j+3) q v L)) := by
              rw [← w]; unfold tw; rw [fib_side]
              rcases cs with cs | cs <;> rw [cs] <;> omega
            rw [w2]; exact ind_sm _
          cases b
          · have hn' : ind (chi (j+3) v * c) ≤ pos (side y true (fib (j+3) q v L)) := hn
            omega
          · have hn' : ind (chi (j+3) v * c) ≤ pos (side y false (fib (j+3) q v L)) := hn
            omega
        · have em : fib (j+3) q v (side (q t) s (side y b L)) = [] := by
            apply nil_of
            intro a ha
            have r := mem_fib _ _ _ _ _ ha
            exact cv ((r.2 t ht).symm.trans (mem_side.1 r.1).2)
          rw [em]
          have w2 : chi (j+3) v * c = sm (fib (j+3) q v L) := by
            rw [← tv]; unfold tw
            rcases cs with cs | cs <;> rw [cs] <;> omega
          rw [w2]
          have := ind_sm (fib (j+3) q v L)
          have pn : pos ([] : Arr ι) = 0 := rfl
          omega)
      exfalso; omega
  -- every coordinate is constant or a literal
  have lit : ∀ y, (∃ s, ∀ a ∈ L, a.2 y = s) ∨
      ∃ t, t < j+3 ∧ ∃ s : Bool, ∀ a ∈ L, (a.2 y = true ↔ a.2 (q t) = s) := by
    intro y
    have kill : ∀ b, (∀ u, tw (j+3) q (side y b L) u = 0) → ∀ a ∈ L, a.2 y ≠ b := by
      intro b hz a ha e
      have f := facet y b 0 (a.2 (q 0)) (by omega) (fun u _ => hz u)
      exact List.not_mem_nil (f ▸ mem_side.2 ⟨mem_side.2 ⟨ha, e⟩, rfl⟩ : a ∈ ([] : Arr ι))
    rcases literal (j+3) _ c h0' (H2 y true) (bool y true) with a | a | ⟨t, ht, s, a⟩
    · refine Or.inl ⟨false, fun x hx => ?_⟩
      have := kill true a x hx
      cases e : x.2 y
      · rfl
      · exact absurd e this
    · refine Or.inl ⟨true, fun x hx => ?_⟩
      have := kill false (fun u => by have := sp y u; have := a u; omega) x hx
      cases e : x.2 y
      · exact absurd e this
      · rfl
    · refine Or.inr ⟨t, ht, s, fun x hx => ?_⟩
      have f1 := facet y true t (!s) ht (fun u hu => (a u).2 (by rw [hu]; cases s <;> decide))
      have f0 := facet y false t s ht (fun u hu => by
        have := sp y u; have := (a u).1 hu; omega)
      constructor
      · intro e
        cases es : (x.2 (q t) == s)
        · have ne' : x.2 (q t) = !s := by
            revert es; cases x.2 (q t) <;> cases s <;> decide
          exact absurd (f1 ▸ mem_side.2 ⟨mem_side.2 ⟨hx, e⟩, ne'⟩ : x ∈ ([] : Arr ι)) List.not_mem_nil
        · exact eq_of_beq es
      · intro e
        cases es : x.2 y
        · exact absurd (f0 ▸ mem_side.2 ⟨mem_side.2 ⟨hx, es⟩, e⟩ : x ∈ ([] : Arr ι)) List.not_mem_nil
        · rfl
  refine ⟨q, c, h0', fun u => ?_, lit⟩
  have w : chi (j+3) u * sm (fib (j+3) q u L) = c := hcst u
  have Gf := good_fib (j+3) q u L G
  have mf := mem_fib (j+3) q u L
  match e : fib (j+3) q u L with
  | [] => rw [e] at w; exact absurd (by rw [← w]; exact Int.mul_zero _) h0'
  | [a] =>
    refine ⟨a.2, ?_⟩
    rw [e] at w
    have s1 : sm [a] = a.1 := by rw [sm_cons]; exact Int.add_zero _
    rw [s1] at w
    have : a.1 = chi (j+3) u * c := by
      rw [← w]; rcases chi_sq (j+3) u with cs | cs <;> rw [cs] <;> omega
    rw [← this]
  | a :: b :: M =>
    rw [e] at Gf mf
    obtain ⟨i, hi⟩ := (List.pairwise_cons.1 Gf.2).1 b (.head _)
    have ma := mf a (.head _)
    have mb := mf b (.tail _ (.head _))
    exfalso
    rcases lit i with ⟨s, h⟩ | ⟨t, ht, s, h⟩
    · exact hi ((h a ma.1).trans (h b mb.1).symm)
    · have ab : a.2 (q t) = b.2 (q t) := (ma.2 t ht).trans (mb.2 t ht).symm
      have l1 := h a ma.1
      have l2 := h b mb.1
      rw [ab] at l1
      apply hi
      cases x : a.2 i <;> cases y : b.2 i
      · rfl
      · exact absurd (l1.2 (l2.1 y)) (by rw [x]; decide)
      · exact absurd (l2.2 (l1.1 x)) (by rw [y]; decide)
      · rfl

end Gap

/-! ## Consequences used by the multiclass theorem -/
section Consequences
variable {ι : Type}

/-- Below the cap the positive support has exactly 2^k atoms. -/
theorem fib_count : ∀ n (q : Nat → ι) (L : Arr ι), (∀ u, (fib n q u L).length = 1) → L.length = 2^n
  | 0, _, _, h => h ()
  | n+1, q, L, h => by
      have a := fib_count n (nx q) (side (q 0) true L) (fun u => h (true, u))
      have b := fib_count n (nx q) (side (q 0) false L) (fun u => h (false, u))
      have sp : ∀ M : Arr ι, M.length = (side (q 0) true M).length + (side (q 0) false M).length := by
        intro M
        induction M with
        | nil => rfl
        | cons x M ih =>
          rw [side_cons, side_cons]
          cases e : x.2 (q 0)
          · rw [ite_eq_right (show ¬(false = true) by decide), ite_eq_left (show false = false from rfl),
              List.length_cons, List.length_cons]; omega
          · rw [ite_eq_left (show true = true from rfl), ite_eq_right (show ¬(true = false) by decide),
              List.length_cons, List.length_cons]; omega
      rw [sp L, a, b, Nat.pow_succ]; omega

theorem mem_own_fib : ∀ n (q : Nat → ι) (L : Arr ι) a, a ∈ L → ∃ u, a ∈ fib n q u L
  | 0, _, _, _, h => ⟨(), h⟩
  | n+1, q, L, a, h => by
      obtain ⟨u, hu⟩ := mem_own_fib n (nx q) (side (q 0) (a.2 (q 0)) L) a (mem_side.2 ⟨h, rfl⟩)
      exact ⟨(a.2 (q 0), u), hu⟩

/-- Total support 2^(k+1) and a single absolute weight. -/
theorem gap_shape (j : Nat) (L : Arr ι) (G : Good L) (ne : L ≠ []) (A : Ann (j+2) L)
    (small : pos L < 5 * 2^j) :
    L.length = 2^(j+3) ∧ ∃ c : Int, c ≠ 0 ∧ ∀ a ∈ L, a.1 = c ∨ a.1 = -c := by
  obtain ⟨q, c, hc, h, _⟩ := gap j L G ne A small
  refine ⟨fib_count _ q L (fun u => ?_), c, hc, fun a ha => ?_⟩
  · obtain ⟨x, hx⟩ := h u
    rw [hx]; rfl
  · obtain ⟨u, hu⟩ := mem_own_fib (j+3) q L a ha
    obtain ⟨x, hx⟩ := h u
    rw [hx] at hu
    rcases List.mem_cons.1 hu with e | e
    · rw [e]
      show chi (j+3) u * c = c ∨ chi (j+3) u * c = -c
      rcases chi_sq (j+3) u with s | s <;> rw [s] <;> omega
    · exact absurd e List.not_mem_nil

end Consequences

/-! ## Sharpness: a circuit-type array with exactly 5·2^j positive atoms, for every j -/
def set1 (i : Nat) (b : Bool) (x : Nat → Bool) : Nat → Bool := fun t => if t = i then b else x t
def lft (i : Nat) (b : Bool) (e : Int) (L : Arr Nat) : Arr Nat :=
  L.map (fun a => (e * a.1, set1 i b a.2))
def dbl (i : Nat) (L : Arr Nat) : Arr Nat := lft i true 1 L ++ lft i false (-1) L

theorem sm_append {ι} (L M : Arr ι) : sm (L ++ M) = sm L + sm M := by
  unfold sm; rw [List.map_append, List.sum_append]
theorem side_append {ι} (i : ι) (b) (L M : Arr ι) : side i b (L ++ M) = side i b L ++ side i b M := by
  unfold side; exact List.filter_append ..
theorem pos_append {ι} (L M : Arr ι) : pos (L ++ M) = pos L + pos M := by
  unfold pos; rw [List.filter_append, List.length_append]

theorem sm_lft (i b e) : ∀ L : Arr Nat, sm (lft i b e L) = e * sm L
  | [] => (Int.mul_zero e).symm
  | a :: L => by
      show sm ((e * a.1, set1 i b a.2) :: lft i b e L) = _
      rw [sm_cons, sm_cons, sm_lft i b e L, Int.mul_add]

theorem side_lft_same (i b e) : ∀ L : Arr Nat, side i b (lft i b e L) = lft i b e L
  | [] => rfl
  | a :: L => by
      show side i b ((e * a.1, set1 i b a.2) :: lft i b e L) = _
      rw [side_cons, ite_eq_left (show set1 i b a.2 i = b from ite_eq_left rfl), side_lft_same i b e L]
      rfl
theorem side_lft_opp (i b c e) (h : b ≠ c) : ∀ L : Arr Nat, side i c (lft i b e L) = []
  | [] => rfl
  | a :: L => by
      show side i c ((e * a.1, set1 i b a.2) :: lft i b e L) = _
      have : set1 i b a.2 i = b := ite_eq_left rfl
      rw [side_cons, ite_eq_right (fun w => h (this.symm.trans w)), side_lft_opp i b c e h L]
theorem side_lft_ne (i t b c e) (h : t ≠ i) : ∀ L : Arr Nat,
    side t c (lft i b e L) = lft i b e (side t c L)
  | [] => rfl
  | a :: L => by
      show side t c ((e * a.1, set1 i b a.2) :: lft i b e L) = _
      have k : set1 i b a.2 t = a.2 t := ite_eq_right h
      rw [side_cons, side_cons, side_lft_ne i t b c e h L]
      by_cases z : a.2 t = c
      · rw [ite_eq_left z, ite_eq_left (k.trans z)]; rfl
      · rw [ite_eq_right z, ite_eq_right (fun w => z (k.symm.trans w))]

theorem ann_nil {ι} : ∀ k, Ann k ([] : Arr ι)
  | 0 => rfl
  | k+1 => ⟨rfl, fun _ _ => ann_nil k⟩

theorem ann_lft (i b e) : ∀ k (L : Arr Nat), Ann k L → Ann k (lft i b e L)
  | 0, L, h => by
      show sm _ = 0
      rw [sm_lft, show sm L = 0 from h, Int.mul_zero]
  | k+1, L, h => by
      refine ⟨by rw [sm_lft, h.1, Int.mul_zero], fun t c => ?_⟩
      by_cases ti : t = i
      · subst ti
        by_cases bc : b = c
        · subst bc; rw [side_lft_same]; exact ann_lft t b e k L (ann_pred h)
        · rw [side_lft_opp t b c e bc]; exact ann_nil k
      · rw [side_lft_ne i t b c e ti]; exact ann_lft i b e k _ (h.2 t c)

theorem ann_dbl (i) : ∀ k (L : Arr Nat), Ann k L → Ann (k+1) (dbl i L)
  | k, L, h => by
      refine ⟨by unfold dbl; rw [sm_append, sm_lft, sm_lft]; omega, fun t c => ?_⟩
      by_cases ti : t = i
      · subst ti
        unfold dbl
        rw [side_append]
        cases c
        · rw [side_lft_opp t true false 1 (by decide), side_lft_same]
          exact ann_lft t false (-1) k L h
        · rw [side_lft_opp t false true (-1) (by decide), side_lft_same, List.append_nil]
          exact ann_lft t true 1 k L h
      · have e : side t c (dbl i L) = dbl i (side t c L) := by
          unfold dbl
          rw [side_append, side_lft_ne i t _ c _ ti, side_lft_ne i t _ c _ ti]
        rw [e]
        match k, h with
        | 0, _ =>
          show sm _ = 0
          unfold dbl; rw [sm_append, sm_lft, sm_lft]; omega
        | k+1, h => exact ann_dbl i k _ (h.2 t c)

def neg (L : Arr Nat) : Nat := (L.filter (fun a => decide (a.1 < 0))).length

theorem pos_lft_one (i b) : ∀ L : Arr Nat, pos (lft i b 1 L) = pos L
  | [] => rfl
  | a :: L => by
      show pos ((1 * a.1, set1 i b a.2) :: lft i b 1 L) = _
      rw [pos_cons, pos_cons, pos_lft_one i b L, Int.one_mul]
theorem neg_cons (a) (L : Arr Nat) : neg (a :: L) = (if a.1 < 0 then 1 else 0) + neg L := by
  unfold neg
  by_cases h : a.1 < 0
  · rw [ite_eq_left h, List.filter_cons_of_pos (p := fun a : Int × (Nat → Bool) => decide (a.1 < 0))
      (decide_eq_true h), List.length_cons]; omega
  · rw [ite_eq_right h, List.filter_cons_of_neg (by intro z; exact h (of_decide_eq_true z))]; omega
theorem pos_lft_neg (i b) : ∀ L : Arr Nat, pos (lft i b (-1) L) = neg L
  | [] => rfl
  | a :: L => by
      show pos ((-1 * a.1, set1 i b a.2) :: lft i b (-1) L) = _
      rw [pos_cons, neg_cons, pos_lft_neg i b L]
      show (if 0 < -1 * a.1 then 1 else 0) + _ = _
      by_cases h : a.1 < 0
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]
theorem neg_lft_one (i b) : ∀ L : Arr Nat, neg (lft i b 1 L) = neg L
  | [] => rfl
  | a :: L => by
      show neg ((1 * a.1, set1 i b a.2) :: lft i b 1 L) = _
      rw [neg_cons, neg_cons, neg_lft_one i b L, Int.one_mul]
theorem neg_lft_neg (i b) : ∀ L : Arr Nat, neg (lft i b (-1) L) = pos L
  | [] => rfl
  | a :: L => by
      show neg ((-1 * a.1, set1 i b a.2) :: lft i b (-1) L) = _
      rw [neg_cons, pos_cons, neg_lft_neg i b L]
      show (if -1 * a.1 < 0 then 1 else 0) + _ = _
      by_cases h : 0 < a.1
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- Bits of a natural number as a point. -/
def bits (n : Nat) : Nat → Bool := fun i => n.testBit i
/-- (-1)^|z| (|z|-2) on four bits. -/
def base : Arr Nat :=
  [(1, bits 1), (1, bits 2), (1, bits 4), (1, bits 8), (2, bits 15),
   (-2, bits 0), (-1, bits 7), (-1, bits 11), (-1, bits 13), (-1, bits 14)]
def wit : Nat → Arr Nat
  | 0 => base
  | j+1 => dbl (j+4) (wit j)

/-- Points of `wit j` are separated by coordinates below j+4. -/
def Apart (n : Nat) (L : Arr Nat) : Prop :=
  (∀ a ∈ L, a.1 ≠ 0) ∧ L.Pairwise (fun a b => ∃ i, i < n ∧ a.2 i ≠ b.2 i)

theorem sep_lft (n b e) (he : e ≠ 0) (L : Arr Nat) (S : Apart n L) : Apart n (lft n b e L) := by
  refine ⟨fun a ha => ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    intro z
    rcases Int.mul_eq_zero.1 z with z | z
    · exact he z
    · exact S.1 x hx z
  · refine List.pairwise_map.2 (S.2.imp ?_)
    rintro a b ⟨i, hi, h⟩
    refine ⟨i, hi, ?_⟩
    show set1 n _ a.2 i ≠ set1 n _ b.2 i
    unfold set1
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact h

theorem sep_dbl (n) (L : Arr Nat) (S : Apart n L) : Apart (n+1) (dbl n L) := by
  have s1 := sep_lft n true 1 (by decide) L S
  have s2 := sep_lft n false (-1) (by decide) L S
  refine ⟨fun a ha => ?_, ?_⟩
  · rcases List.mem_append.1 ha with h | h
    · exact s1.1 a h
    · exact s2.1 a h
  · refine List.pairwise_append.2 ⟨s1.2.imp ?_, s2.2.imp ?_, fun a ha b hb => ?_⟩
    · rintro a b ⟨i, hi, h⟩; exact ⟨i, by omega, h⟩
    · rintro a b ⟨i, hi, h⟩; exact ⟨i, by omega, h⟩
    · obtain ⟨x, _, rfl⟩ := List.mem_map.1 ha
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 hb
      refine ⟨n, by omega, ?_⟩
      show set1 n true x.2 n ≠ set1 n false y.2 n
      unfold set1
      rw [ite_eq_left rfl, ite_eq_left rfl]
      decide

theorem sep_base : Apart 4 base := by unfold Apart base; decide

/-- Low coordinates decide annihilation for `base`; coordinates ≥ 4 are constantly false. -/
theorem base_high : ∀ a ∈ base, ∀ i, 4 ≤ i → a.2 i = false := by
  have h : ∀ n, n < 16 → ∀ i, 4 ≤ i → bits n i = false := by
    intro n hn i hi
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) hi : 2^4 ≤ 2^i))
  intro a ha
  unfold base at ha
  repeat' (first | (cases ha; done) | (rcases List.mem_cons.1 ha with rfl | ha; exact h _ (by decide)))

theorem side_all {i : Nat} {L : Arr Nat} (h : ∀ a ∈ L, a.2 i = false) :
    side i false L = L ∧ side i true L = [] := by
  constructor
  · unfold side
    exact List.filter_eq_self.2 (fun a ha => by rw [h a ha]; rfl)
  · apply nil_of
    intro a ha
    have := mem_side.1 ha
    exact absurd ((h a this.1).symm.trans this.2) (by decide)

theorem ann_low : ∀ k (L : Arr Nat), (∀ a ∈ L, ∀ i, 4 ≤ i → a.2 i = false) →
    sm L = 0 → (∀ i, i < 4 → ∀ b, Ann k (side i b L)) → Ann k L → Ann (k+1) L
  | k, L, h, z, s, A => ⟨z, fun i b => by
      by_cases hi : i < 4
      · exact s i hi b
      · have e := side_all (fun a ha => h a ha i (by omega))
        cases b
        · rw [e.1]; exact A
        · rw [e.2]; exact ann_nil k⟩

theorem base_ann : Ann 2 base := by
  have sub : ∀ i b, ∀ a ∈ side i b base, ∀ t, 4 ≤ t → a.2 t = false :=
    fun i b a ha => base_high a (mem_side.1 ha).1
  have z0 : Ann 0 base := by unfold Ann; decide
  have z1 : ∀ i, i < 4 → ∀ b, Ann 0 (side i b base) := by unfold Ann; decide
  have z2 : ∀ i, i < 4 → ∀ b, ∀ t, t < 4 → ∀ c, Ann 0 (side t c (side i b base)) := by
    unfold Ann; decide
  exact ann_low 1 base base_high z0
    (fun i hi b => ann_low 0 _ (sub i b) (z1 i hi b) (z2 i hi b) (z1 i hi b))
    (ann_low 0 base base_high z0 z1 z0)

/-- **Sharpness.** For every k = j+2 a good array annihilating degree k has exactly 5·2^j positives. -/
theorem sharp : ∀ j, Apart (j+4) (wit j) ∧ Ann (j+2) (wit j) ∧
    pos (wit j) = 5 * 2^j ∧ neg (wit j) = 5 * 2^j
  | 0 => ⟨sep_base, base_ann, by decide, by decide⟩
  | j+1 => by
      obtain ⟨s, a, p, n⟩ := sharp j
      refine ⟨sep_dbl (j+4) _ s, ann_dbl (j+4) (j+2) _ a, ?_, ?_⟩
      · show pos (dbl (j+4) (wit j)) = _
        unfold dbl
        rw [pos_append, pos_lft_one, pos_lft_neg, p, n, Nat.pow_succ]; omega
      · show neg (dbl (j+4) (wit j)) = _
        unfold dbl
        have ap : ∀ L M : Arr Nat, neg (L ++ M) = neg L + neg M := by
          intro L M; unfold neg; rw [List.filter_append, List.length_append]
        rw [ap, neg_lft_one, neg_lft_neg, p, n, Nat.pow_succ]; omega

theorem sharp_good (j) : Good (wit j) :=
  ⟨(sharp j).1.1, (sharp j).1.2.imp (fun ⟨i, _, h⟩ => ⟨i, h⟩)⟩

end I2
