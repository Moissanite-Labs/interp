import TopIdObstructions.Events
import TopIdObstructions.FirstGap
/-
Theorem 1B. For k = j+4 every signed array of order k with fewer than 11·2^(k-3) positive atoms is
one of three explicit arrays, in every ambient dimension and over every coordinate type.
-/
namespace I2
section Second
variable {ι : Type}

/-- On `L`, coordinate y is constant, or is a literal of one of the n pivots. -/
def Coords (n : Nat) (q : Nat → ι) (L : Arr ι) : Prop :=
  ∀ y, (∃ s, ∀ a ∈ L, a.2 y = s) ∨ ∃ t, t < n ∧ ∃ s : Bool, ∀ a ∈ L, (a.2 y = true ↔ a.2 (q t) = s)

/-- `L` is the array χ·g on the n pivots, with one atom where g ≠ 0 and none where g = 0. All other
coordinates are constants, copies or complemented copies of pivots. -/
def Form (n : Nat) (q : Nat → ι) (L : Arr ι) (g : Cube n → Int) : Prop :=
  (∀ u, (g u = 0 ∧ fib n q u L = []) ∨ (g u ≠ 0 ∧ ∃ x, fib n q u L = [(chi n u * g u, x)])) ∧ Coords n q L

theorem ann_side_sub : ∀ k (i : ι) (b : Bool) (L : Arr ι), Ann k L → Ann k (side i b L) →
    Ann k (side i (!b) L)
  | 0, i, b, L, h, hb => by
      have s := sm_split i L
      have h0 : sm L = 0 := h
      have hb0 : sm (side i b L) = 0 := hb
      show sm _ = 0
      cases b
      · show sm (side i true L) = 0; omega
      · show sm (side i false L) = 0; omega
  | k+1, i, b, L, h, hb => by
      refine ⟨ann_side_sub 0 i b L h.1 hb.1, fun y c => ?_⟩
      rw [side_comm]
      exact ann_side_sub k i b _ (h.2 y c) (by rw [side_comm]; exact hb.2 y c)

theorem side_empty (i j : ι) (b c) (L : Arr ι) (h : side i b (side j c L) = []) :
    side j (!c) (side i b L) = side i b L := by
  unfold side at h ⊢
  refine List.filter_eq_self.2 (fun a ha => ?_)
  have m := List.mem_filter.1 ha
  cases e : (a.2 j == !c)
  · exfalso
    have hc : (a.2 j == c) = true := by revert e; cases a.2 j <;> cases c <;> decide
    have : a ∈ List.filter (fun a => a.2 i == b) (List.filter (fun a => a.2 j == c) L) :=
      List.mem_filter.2 ⟨List.mem_filter.2 ⟨m.1, hc⟩, m.2⟩
    rw [h] at this
    exact List.not_mem_nil this
  · rfl

theorem pos_side_le (i : ι) (b) (L : Arr ι) : pos (side i b L) + pos (side i (!b) L) = pos L := by
  have := pos_split i L
  cases b
  · show pos (side i false L) + pos (side i true L) = _; omega
  · show pos (side i true L) + pos (side i false L) = _; omega

theorem sm_side_le (i : ι) (b) (L : Arr ι) : sm (side i b L) + sm (side i (!b) L) = sm L := by
  have := sm_split i L
  cases b
  · show sm (side i false L) + sm (side i true L) = _; omega
  · show sm (side i true L) + sm (side i false L) = _; omega

theorem chi_tw (n) (q : Nat → ι) (L : Arr ι) (u) : chi n u * tw n q L u = sm (fib n q u L) := by
  unfold tw
  rcases chi_sq n u with h | h <;> rw [h] <;> omega

/-- Everything known about a small array on j+5 pivots with constant twisted marginal c. -/
structure Small (j : Nat) (q : Nat → ι) (c : Int) (L : Arr ι) : Prop where
  good : Good L
  ann : Ann (j+4) L
  small : pos L < 22 * 2^j
  ne : c ≠ 0
  mar : ∀ u, tw (j+5) q L u = c

namespace Small
variable {j : Nat} {q : Nat → ι} {c : Int} {L : Arr ι}

theorem split (h : Small j q c L) (y : ι) (b : Bool) (u) :
    tw (j+5) q (side y (!b) L) u = c - tw (j+5) q (side y b L) u := by
  have := tw_split (j+5) q y L u
  rw [h.mar] at this
  cases b
  · show tw (j+5) q (side y true L) u = _; omega
  · show tw (j+5) q (side y false L) u = _; omega

theorem low (h : Small j q c L) (y : ι) (b : Bool) : Low (j+5) 2 (tw (j+5) q (side y b L)) := by
  have := tw_low (j+5) (j+3) q _ (h.ann.2 y b)
  rwa [show j+5-(j+3) = 2 by omega] at this

theorem vc (h : Small j q c L) : 16 * 2^j ≤ V (j+5) (fun _ => c) :=
  v_units j 1 4 (fun _ => c) rfl (low_fun_const _ c) (cz _) h.ne

theorem tots (h : Small j q c L) : tot (j+5) (fun u => pos (fib (j+5) q u L)) < 22 * 2^j := by
  rw [← pos_tot]; exact h.small

theorem two (h : Small j q c L) (y : ι) (b : Bool) :
    V (j+5) (tw (j+5) q (side y b L)) + V (j+5) (fun u => c - tw (j+5) q (side y b L) u) < 22 * 2^j := by
  refine Nat.lt_of_le_of_lt ?_ h.tots
  rw [v_tot, v_tot, ← tot_add]
  refine tot_le _ _ _ (fun u => ?_)
  rw [← h.split, chi_tw, chi_tw, fib_side, fib_side, ← pos_side_le y b (fib (j+5) q u L)]
  exact Nat.add_le_add (ind_sm _) (ind_sm _)

theorem cost (h : Small j q c L) (y : ι) (b : Bool) :
    Cost (j+5) c (fun u => pos (fib (j+5) q u L)) (tw (j+5) q (side y b L)) := by
  intro u
  have f := fibre_signs (chi (j+5) u) (sm (side y b (fib (j+5) q u L))) (sm (side y (!b) (fib (j+5) q u L)))
    c (chi_sq _ u) (by
      have := h.mar u
      unfold tw at this
      rw [← Int.mul_add, sm_side_le]; exact this)
  have i1 := ind_sm (side y b (fib (j+5) q u L))
  have i2 := ind_sm (side y (!b) (fib (j+5) q u L))
  have p := pos_side_le y b (fib (j+5) q u L)
  unfold I2.cost
  rw [← h.split]
  unfold tw
  rw [fib_side, fib_side]
  show _ ≤ pos (fib (j+5) q u L)
  omega

theorem sub_units {M : Arr ι} (i : Nat) (G : Good M) (A : Ann (j+i) M) : M = [] ∨ 2^i * 2^j ≤ pos M := by
  rcases nil_or M with e | e
  · exact Or.inl e
  · right
    have := one_sided (j+i) M G e A
    rwa [Nat.pow_add, Nat.mul_comm] at this

/-- A part of a split with zero fibre sums is empty. -/
theorem hidden_const (h : Small j q c L) (y : ι) (b : Bool)
    (z : ∀ u, tw (j+5) q (side y b L) u = 0) : side y b L = [] := by
  rcases sub_units 3 (good_side y b h.good) (h.ann.2 y b) with e | e
  · exact e
  exfalso
  have t := count_part (j+5) q L (side y b L) (fun _ => c) (fun u => by
    have s := h.split y b u
    rw [z u, Int.sub_zero] at s
    rw [← s, chi_tw, fib_side, fib_side, ← pos_side_le y b (fib (j+5) q u L), Nat.add_comm]
    exact Nat.add_le_add_left (ind_sm _) _)
  have := h.vc
  have := h.small
  omega

/-- A bit whose split is flat is constant or an exact copy of a pivot literal. -/
theorem flat_coord (h : Small j q c L) (y : ι) (f : Flat (j+5) c (tw (j+5) q (side y true L))) :
    (∃ s, ∀ a ∈ L, a.2 y = s) ∨ ∃ t, t < j+5 ∧ ∃ s : Bool, ∀ a ∈ L, (a.2 y = true ↔ a.2 (q t) = s) := by
  have none : ∀ b, side y b L = [] → ∀ a ∈ L, a.2 y = !b := by
    intro b e a ha
    cases x : a.2 y <;> cases b
    · exact absurd (e ▸ mem_side.2 ⟨ha, x⟩ : a ∈ ([] : Arr ι)) List.not_mem_nil
    · rfl
    · rfl
    · exact absurd (e ▸ mem_side.2 ⟨ha, x⟩ : a ∈ ([] : Arr ι)) List.not_mem_nil
  rcases literal (j+5) _ c h.ne (h.low y true) f with a | a | ⟨t, ht, s, a⟩
  · exact Or.inl ⟨false, none true (h.hidden_const y true a)⟩
  · refine Or.inl ⟨true, none false (h.hidden_const y false (fun u => ?_))⟩
    have := h.split y true u
    rw [a u, Int.sub_self] at this
    exact this
  · refine Or.inr ⟨t, ht, s, ?_⟩
    -- the two wrong parts
    have G1 := good_side (q t) (!s) (good_side y true h.good)
    have G2 := good_side (q t) s (good_side y false h.good)
    have A1 : Ann (j+2) (side (q t) (!s) (side y true L)) := (h.ann.2 y true).2 (q t) (!s)
    have A2 : Ann (j+2) (side (q t) s (side y false L)) := (h.ann.2 y false).2 (q t) s
    have cnt : V (j+5) (fun _ => c) + (pos (side (q t) (!s) (side y true L)) + pos (side (q t) s (side y false L)))
        ≤ pos L := by
      rw [v_tot, pos_tot (j+5) q (side (q t) (!s) (side y true L)), pos_tot (j+5) q (side (q t) s (side y false L)),
        pos_tot (j+5) q L, ← tot_add, ← tot_add]
      refine tot_le _ _ _ (fun u => ?_)
      have loc : ∀ b M, b ≠ co (j+5) t u → fib (j+5) q u (side (q t) b M) = [] := by
        intro b M hb
        apply nil_of
        intro x hx
        have r := mem_fib _ _ _ _ _ hx
        exact hb ((mem_side.1 r.1).2.symm.trans (r.2 t ht))
      have sub : ∀ b y' b', pos (fib (j+5) q u (side (q t) b (side y' b' L))) ≤ pos (side y' b' (fib (j+5) q u L)) := by
        intro b y' b'
        rw [fib_side, fib_side, ← pos_side_le (q t) b (side y' b' (fib (j+5) q u L))]
        exact Nat.le_add_right _ _
      have ps := pos_side_le y true (fib (j+5) q u L)
      have sp := h.split y true u
      by_cases cv : co (j+5) t u = s
      · rw [loc (!s) _ (by rw [cv]; cases s <;> decide), ← (a u).1 cv, chi_tw, fib_side]
        have x := sub s y false
        have x' := ind_sm (side y true (fib (j+5) q u L))
        have pn : pos ([] : Arr ι) = 0 := rfl
        show _ ≤ pos (fib (j+5) q u L)
        have ps' : pos (side y true (fib (j+5) q u L)) + pos (side y false (fib (j+5) q u L))
          = pos (fib (j+5) q u L) := ps
        omega
      · rw [loc s _ (fun e => cv e.symm)]
        have x := sub (!s) y true
        have e : tw (j+5) q (side y false L) u = c := by
          have : tw (j+5) q (side y false L) u = c - tw (j+5) q (side y true L) u := sp
          rw [this, (a u).2 cv, Int.sub_zero]
        have x' := ind_sm (side y false (fib (j+5) q u L))
        have pn : pos ([] : Arr ι) = 0 := rfl
        have e' : chi (j+5) u * c = sm (side y false (fib (j+5) q u L)) := by
          rw [← fib_side, ← chi_tw, e]
        rw [e']
        show _ ≤ pos (fib (j+5) q u L)
        have ps' : pos (side y true (fib (j+5) q u L)) + pos (side y false (fib (j+5) q u L))
          = pos (fib (j+5) q u L) := ps
        omega
    have vc := h.vc
    have sm := h.small
    have E1 : side (q t) (!s) (side y true L) = [] := by
      rcases sub_units 2 G1 A1 with e | e
      · exact e
      · exfalso
        rcases sub_units 2 G2 A2 with e' | e'
        · have w := side_empty (q t) y s false L e'
          have w1 : Ann (j+3) (side (q t) s (side y true L)) := by
            rw [side_comm]
            have w' : side y true (side (q t) s L) = side (q t) s L := w
            rw [w']; exact h.ann.2 (q t) s
          have w2 := ann_side_sub (j+3) (q t) s _ (h.ann.2 y true) w1
          rcases sub_units 3 G1 w2 with e3 | e3
          · rw [e3] at e
            have : pos ([] : Arr ι) = 0 := rfl
            have := Nat.two_pow_pos j
            omega
          · omega
        · omega
    have E2 : side (q t) s (side y false L) = [] := by
      rcases sub_units 2 G2 A2 with e | e
      · exact e
      · exfalso
        have w := side_empty (q t) y (!s) true L E1
        have w1 : Ann (j+3) (side (q t) (!s) (side y false L)) := by
          rw [side_comm]
          have w' : side y false (side (q t) (!s) L) = side (q t) (!s) L := w
          rw [w']; exact h.ann.2 (q t) (!s)
        have w2 := ann_side_sub (j+3) (q t) (!s) _ (h.ann.2 y false) w1
        rw [Bool.not_not] at w2
        rcases sub_units 3 G2 w2 with e3 | e3
        · rw [e3] at e
          have : pos ([] : Arr ι) = 0 := rfl
          have := Nat.two_pow_pos j
          omega
        · omega
    intro x hx
    constructor
    · intro e
      cases es : (x.2 (q t) == s)
      · have ne' : x.2 (q t) = !s := by revert es; cases x.2 (q t) <;> cases s <;> decide
        exact absurd (E1 ▸ mem_side.2 ⟨mem_side.2 ⟨hx, e⟩, ne'⟩ : x ∈ ([] : Arr ι)) List.not_mem_nil
      · exact eq_of_beq es
    · intro e
      cases es : x.2 y
      · exact absurd (E2 ▸ mem_side.2 ⟨mem_side.2 ⟨hx, es⟩, e⟩ : x ∈ ([] : Arr ι)) List.not_mem_nil
      · rfl

theorem _root_.I2.exc_base {n : Nat} {c : Int} {A : Cube n → Int} (E : Exc n c A) (u) :
    ind (chi n u * A u) + ind (chi n u * (c - A u)) ≤ 1 := by
  have val : A u = -c ∨ A u = 0 ∨ A u = c ∨ A u = 2 * c := by
    rcases E with ⟨t1, t2, s1, s2, _, _, _, e⟩ | ⟨t1, t2, s1, s2, _, _, _, e⟩ | ⟨t1, t2, t3, s1, s2, s3, _, _, _, _, _, _, e⟩
    · have := e u
      rcases lit_01 n t1 s1 u with x | x <;> rcases lit_01 n t2 s2 u with y | y <;> rw [x, y] at this <;> omega
    · have : c - A u = _ := e u
      rcases lit_01 n t1 s1 u with x | x <;> rcases lit_01 n t2 s2 u with y | y <;> rw [x, y] at this <;> omega
    · have := e u
      rcases lit_01 n t1 s1 u with x | x <;> rcases lit_01 n t2 s2 u with y | y <;>
        rcases lit_01 n t3 s3 u with z | z <;> rw [x, y, z] at this <;> omega
  unfold ind
  rcases chi_sq n u with k | k <;> rw [k] <;> split <;> split <;> omega

/-- Splitting two equal conditional masses a, b with common off-diagonal mass h costs p(h) more. -/
theorem _root_.I2.duplicate (a b h : Int) (base : ind a + ind b ≤ 1) :
    ind a + ind b + ind h ≤ ind (a - h) + ind (b - h) + (ind h + ind h) := by
  unfold ind at base ⊢
  revert base
  split <;> split <;> split <;> split <;> split <;> intro base <;> omega

/-- Two exceptional bits with the same split agree on every atom. -/
theorem twins (h : Small j q c L) (y z : ι) (b : Bool) (E : Exc (j+5) c (tw (j+5) q (side y true L)))
    (sum : V (j+5) (tw (j+5) q (side y true L)) + V (j+5) (fun u => c - tw (j+5) q (side y true L) u) = 20 * 2^j)
    (same : ∀ u, tw (j+5) q (side z b L) u = tw (j+5) q (side y true L) u) :
    ∀ a ∈ L, (a.2 y = true ↔ a.2 z = b) := by
  have G1 := good_side z (!b) (good_side y true h.good)
  have G2 := good_side z b (good_side y false h.good)
  have A1 : Ann (j+2) (side z (!b) (side y true L)) := (h.ann.2 y true).2 z (!b)
  have A2 : Ann (j+2) (side z b (side y false L)) := (h.ann.2 y false).2 z b
  -- masses of the four cells of one fibre
  have m1 : ∀ u, sm (side z b (side y true (fib (j+5) q u L))) + sm (side z (!b) (side y true (fib (j+5) q u L)))
      = chi (j+5) u * tw (j+5) q (side y true L) u := fun u => by
    rw [sm_side_le, chi_tw, fib_side]
  have m2 : ∀ u, sm (side z b (side y false (fib (j+5) q u L))) + sm (side z (!b) (side y false (fib (j+5) q u L)))
      = chi (j+5) u * (c - tw (j+5) q (side y true L) u) := fun u => by
    rw [sm_side_le, ← h.split y true, chi_tw, fib_side]; rfl
  have m3 : ∀ u, sm (side z b (side y true (fib (j+5) q u L))) + sm (side z b (side y false (fib (j+5) q u L)))
      = chi (j+5) u * tw (j+5) q (side y true L) u := fun u => by
    rw [← same, chi_tw, fib_side, side_comm z y, side_comm z y, ← sm_split]
  have mh : ∀ u, chi (j+5) u * tw (j+5) q (side z (!b) (side y true L)) u
      = sm (side z (!b) (side y true (fib (j+5) q u L))) := fun u => by
    rw [chi_tw, fib_side, fib_side]
  have p4 : ∀ u, pos (fib (j+5) q u L) = pos (side z b (side y true (fib (j+5) q u L)))
      + pos (side z (!b) (side y true (fib (j+5) q u L))) + (pos (side z b (side y false (fib (j+5) q u L)))
      + pos (side z (!b) (side y false (fib (j+5) q u L)))) := fun u => by
    rw [pos_side_le, pos_side_le]; exact pos_split y _
  -- the off-diagonal mass vanishes
  have hlow : Low (j+5) 3 (tw (j+5) q (side z (!b) (side y true L))) := by
    have := tw_low (j+5) (j+2) q _ A1
    rwa [show j+5-(j+2) = 3 by omega] at this
  have ps := Nat.two_pow_pos j
  have sml := h.small
  have hz : ∀ u, tw (j+5) q (side z (!b) (side y true L)) u = 0 := by
    intro w
    by_cases nz : tw (j+5) q (side z (!b) (side y true L)) w = 0
    · exact nz
    exfalso
    have vh := v_units j 3 2 _ rfl hlow w nz
    have t : V (j+5) (tw (j+5) q (side y true L)) + V (j+5) (fun u => c - tw (j+5) q (side y true L) u)
        + V (j+5) (tw (j+5) q (side z (!b) (side y true L))) ≤ pos L := by
      rw [v_tot, v_tot, v_tot, ← tot_add, ← tot_add, pos_tot (j+5) q L]
      refine tot_le _ _ _ (fun u => ?_)
      have d := duplicate (chi (j+5) u * tw (j+5) q (side y true L) u)
        (chi (j+5) u * (c - tw (j+5) q (side y true L) u))
        (chi (j+5) u * tw (j+5) q (side z (!b) (side y true L)) u) (exc_base E u)
      have a1 := m1 u
      have a2 := m2 u
      have a3 := m3 u
      have a4 := mh u
      have i1 := ind_sm (side z b (side y true (fib (j+5) q u L)))
      have i2 := ind_sm (side z (!b) (side y true (fib (j+5) q u L)))
      have i3 := ind_sm (side z b (side y false (fib (j+5) q u L)))
      have i4 := ind_sm (side z (!b) (side y false (fib (j+5) q u L)))
      have e3 : sm (side z b (side y false (fib (j+5) q u L))) = sm (side z (!b) (side y true (fib (j+5) q u L))) := by
        omega
      rw [a4, ← a2, ← a1, e3] at d
      rw [e3] at i3
      rw [p4, a4, ← a1, ← a2, e3]
      rw [show sm (side z b (side y true (fib (j+5) q u L))) + sm (side z (!b) (side y true (fib (j+5) q u L)))
          - sm (side z (!b) (side y true (fib (j+5) q u L))) = sm (side z b (side y true (fib (j+5) q u L))) by omega,
        show sm (side z (!b) (side y true (fib (j+5) q u L))) + sm (side z (!b) (side y false (fib (j+5) q u L)))
          - sm (side z (!b) (side y true (fib (j+5) q u L))) = sm (side z (!b) (side y false (fib (j+5) q u L))) by omega] at d
      omega
    omega
  -- hence no atom lies in an off-diagonal cell
  have t : V (j+5) (tw (j+5) q (side y true L)) + V (j+5) (fun u => c - tw (j+5) q (side y true L) u)
      + (pos (side z (!b) (side y true L)) + pos (side z b (side y false L))) ≤ pos L := by
    rw [v_tot, v_tot, pos_tot (j+5) q (side z (!b) (side y true L)), pos_tot (j+5) q (side z b (side y false L)),
      ← tot_add, ← tot_add, ← tot_add, pos_tot (j+5) q L]
    refine tot_le _ _ _ (fun u => ?_)
    have a1 := m1 u
    have a2 := m2 u
    have a3 := m3 u
    have a4 := mh u
    rw [hz u, Int.mul_zero] at a4
    have i1 := ind_sm (side z b (side y true (fib (j+5) q u L)))
    have i4 := ind_sm (side z (!b) (side y false (fib (j+5) q u L)))
    rw [p4, fib_side, fib_side, fib_side, fib_side, ← a1, ← a2,
      show sm (side z b (side y false (fib (j+5) q u L))) = 0 by omega, ← a4, Int.add_zero, Int.zero_add]
    omega
  have E1 : side z (!b) (side y true L) = [] := by
    rcases sub_units 2 G1 A1 with e | e
    · exact e
    · omega
  have E2 : side z b (side y false L) = [] := by
    rcases sub_units 2 G2 A2 with e | e
    · exact e
    · omega
  intro x hx
  constructor
  · intro e
    cases es : (x.2 z == b)
    · have ne' : x.2 z = !b := by revert es; cases x.2 z <;> cases b <;> decide
      exact absurd (E1 ▸ mem_side.2 ⟨mem_side.2 ⟨hx, e⟩, ne'⟩ : x ∈ ([] : Arr ι)) List.not_mem_nil
    · exact eq_of_beq es
  · intro e
    cases es : x.2 y
    · exact absurd (E2 ▸ mem_side.2 ⟨mem_side.2 ⟨hx, es⟩, e⟩ : x ∈ ([] : Arr ι)) List.not_mem_nil
    · rfl

end Small

/-! ### Assembling the classification -/
/-- Either every corner satisfies a decidable property or some corner fails it. -/
theorem cube_search : ∀ n (P : Cube n → Bool), (∀ u, P u = true) ∨ ∃ u, P u = false
  | 0, P => by
      cases h : P ()
      · exact Or.inr ⟨(), h⟩
      · exact Or.inl (fun u => by cases u; exact h)
  | n+1, P => by
      rcases cube_search n (fun u => P (false, u)) with a | ⟨u, h⟩
      · rcases cube_search n (fun u => P (true, u)) with b | ⟨u, h⟩
        · refine Or.inl (fun u => ?_)
          match u with
          | (false, v) => exact a v
          | (true, v) => exact b v
        · exact Or.inr ⟨(true, u), h⟩
      · exact Or.inr ⟨(false, u), h⟩

/-- Distinct atoms in one cell are separated by a pivot literal, so a cell has at most one atom. -/
theorem form_of_coords {n} {q : Nat → ι} {L : Arr ι} {g : Cube n → Int} (G : Good L) (C : Coords n q L)
    (m : ∀ u, tw n q L u = g u) : Form n q L g := by
  refine ⟨fun u => ?_, C⟩
  have w : chi n u * g u = sm (fib n q u L) := by rw [← m, chi_tw]
  have Gf := good_fib n q u L G
  have mf := mem_fib n q u L
  match e : fib n q u L with
  | [] =>
    left
    rw [e] at w
    have z : chi n u * g u = 0 := w
    refine ⟨?_, rfl⟩
    rcases chi_sq n u with s | s <;> rw [s] at z <;> omega
  | [a] =>
    right
    rw [e] at w Gf
    have s1 : sm [a] = a.1 := by rw [sm_cons]; exact Int.add_zero _
    rw [s1] at w
    have a0 := Gf.1 a (.head _)
    refine ⟨fun z => a0 (by rw [← w, z, Int.mul_zero]), a.2, by rw [w]⟩
  | a :: b :: M =>
    exfalso
    rw [e] at Gf mf
    obtain ⟨i, hi⟩ := (List.pairwise_cons.1 Gf.2).1 b (.head _)
    have ma := mf a (.head _)
    have mb := mf b (.tail _ (.head _))
    rcases C i with ⟨s, h⟩ | ⟨t, ht, s, h⟩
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

/-- First circuit: parity on k+1 bits. -/
def Row1 (k : Nat) (L : Arr ι) : Prop := ∃ q c, c ≠ 0 ∧ Form (k+1) q L (fun _ => c)

/-- Second circuit: parity times (x1 + x2 + x3 - 1) on k+2 bits. -/
def Row2 (k : Nat) (L : Arr ι) : Prop := ∃ q c, c ≠ 0 ∧ ∃ t1 t2 t3 s1 s2 s3,
  t1 < k+2 ∧ t2 < k+2 ∧ t3 < k+2 ∧ t1 ≠ t2 ∧ t1 ≠ t3 ∧ t2 ≠ t3 ∧
  Form (k+2) q L (fun u => c * (lit (k+2) t1 s1 u + lit (k+2) t2 s2 u + lit (k+2) t3 s3 u - 1))

/-- Third circuit: parity times (x1 + x2 + x3 + x4 - 2) on k+2 bits. -/
def Row3 (k : Nat) (L : Arr ι) : Prop := ∃ q c, c ≠ 0 ∧ ∃ t1 t2 t3 t4 s1 s2 s3 s4,
  t1 < k+2 ∧ t2 < k+2 ∧ t3 < k+2 ∧ t4 < k+2 ∧ t1 ≠ t2 ∧ t1 ≠ t3 ∧ t1 ≠ t4 ∧ t2 ≠ t3 ∧ t2 ≠ t4 ∧ t3 ≠ t4 ∧
  Form (k+2) q L (fun u => c * (lit (k+2) t1 s1 u + lit (k+2) t2 s2 u + lit (k+2) t3 s3 u + lit (k+2) t4 s4 u - 2))

/-- The pivot list with one more coordinate in front. -/
def ext (y : ι) (q : Nat → ι) : Nat → ι
  | 0 => y
  | t+1 => q t

theorem tw_ext {j q c} {L : Arr ι} (h : Small j q c L) (y : ι) (b : Bool) (u) :
    tw (j+6) (ext y q) L (b, u) = if b then - tw (j+5) q (side y true L) u
      else c - tw (j+5) q (side y true L) u := by
  cases b
  · exact h.split y true u
  · show - chi (j+5) u * _ = - (chi (j+5) u * _)
    exact Int.neg_mul _ _

/-- Number of negative atoms. -/
def negs (L : Arr ι) : Nat := (L.filter (fun a => decide (a.1 < 0))).length

theorem negs_cons (a) (L : Arr ι) : negs (a :: L) = (if a.1 < 0 then 1 else 0) + negs L := by
  unfold negs
  by_cases h : a.1 < 0
  · rw [ite_eq_left h, List.filter_cons_of_pos (p := fun a : Int × (ι → Bool) => decide (a.1 < 0))
      (decide_eq_true h), List.length_cons]; omega
  · rw [ite_eq_right h, List.filter_cons_of_neg (by intro z; exact h (of_decide_eq_true z))]; omega

theorem negs_split (i : ι) : ∀ L : Arr ι, negs L = negs (side i true L) + negs (side i false L)
  | [] => rfl
  | a :: L => by
      have h := negs_split i L
      rw [side_cons, side_cons, negs_cons]
      cases e : a.2 i
      · rw [ite_eq_right (show ¬(false = true) by decide), ite_eq_left (show false = false from rfl), negs_cons]; omega
      · rw [ite_eq_left (show true = true from rfl), ite_eq_right (show ¬(true = false) by decide), negs_cons]; omega

theorem negs_tot : ∀ n (q : Nat → ι) (L : Arr ι), negs L = tot n (fun u => negs (fib n q u L))
  | 0, _, _ => rfl
  | n+1, q, L => by
      simp only [tot]
      rw [negs_split (q 0) L, negs_tot n (nx q) (side (q 0) true L), negs_tot n (nx q) (side (q 0) false L)]
      exact Nat.add_comm _ _

/-- In the listed form both signed counts are violator counts of the affine form. -/
theorem Form.counts {n} {q : Nat → ι} {L : Arr ι} {g : Cube n → Int} (F : Form n q L g) :
    pos L = V n g ∧ negs L = V n (fun u => - g u) := by
  constructor
  · rw [pos_tot n q L, v_tot]
    congr 1; funext u
    rcases F.1 u with ⟨h, e⟩ | ⟨_, x, e⟩
    · rw [e, h, Int.mul_zero]; rfl
    · rw [e, pos_cons]; rfl
  · rw [negs_tot n q L, v_tot]
    congr 1; funext u
    rcases F.1 u with ⟨h, e⟩ | ⟨_, x, e⟩
    · rw [e, h, Int.neg_zero, Int.mul_zero]; rfl
    · rw [e, negs_cons]
      show (if chi n u * g u < 0 then 1 else 0) + 0 = ind (chi n u * - g u)
      unfold ind
      rw [Int.mul_neg]
      by_cases h : chi n u * g u < 0
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem V_both_le : ∀ n (f : Cube n → Int), V n f + V n (fun u => - f u) ≤ 2^n
  | 0, f => by
      show (if 0 < f () then 1 else 0) + (if 0 < - f () then 1 else 0) ≤ 1
      split <;> split <;> omega
  | n+1, f => by
      have a := V_both_le n (fun u => f (false, u))
      have b := V_both_le n (fun u => - f (true, u))
      simp only [V]
      rw [Nat.pow_succ]
      have a' : V n (fun u => f (false, u)) + V n (fun u => - f (false, u)) ≤ 2^n := a
      have b' : V n (fun u => - f (true, u)) + V n (fun u => - - f (true, u)) ≤ 2^n := b
      omega

/-- **Theorem 1B, classification.** For k ≥ 4 a signed array of order k with fewer than 11·2^(k-3)
positive atoms is one of the three listed arrays, up to scaling, permuting and flipping coordinates,
and adjoining constant, copied or complemented coordinates. The numbers of positive and of negative
atoms are both 2^k in the first case and both 5·2^(k-2) in the other two. Here k = j+4. -/
theorem second_gap (j : Nat) (L : Arr ι) (G : Good L) (ne : L ≠ []) (A : Ann (j+4) L)
    (small : pos L < 11 * 2^(j+1)) :
    (Row1 (j+4) L ∧ pos L = 2^(j+4) ∧ negs L = 2^(j+4)) ∨
    ((Row2 (j+4) L ∨ Row3 (j+4) L) ∧ pos L = 5 * 2^(j+2) ∧ negs L = 5 * 2^(j+2)) := by
  rw [Nat.pow_succ, show 11 * (2^j * 2) = 22 * 2^j by omega] at small
  rw [show 2^(j+4) = 16 * 2^j by rw [Nat.pow_add]; omega, show 5 * 2^(j+2) = 20 * 2^j by rw [Nat.pow_add]; omega]
  rcases pivots (j+4) L G ne A with h | ⟨q, u0, h0⟩
  · exfalso
    have : 2^(j+4+1) = 2^j * 32 := Nat.pow_add 2 j 5
    omega
  have H1 : Low (j+5) 1 (tw (j+5) q L) := by
    have := tw_low (j+5) (j+4) q L A
    rwa [show j+5-(j+4) = 1 by omega] at this
  obtain ⟨c, ec⟩ : ∃ c, c = tw (j+5) q L u0 := ⟨_, rfl⟩
  have S : Small j q c L := ⟨G, A, small, by rw [ec]; exact h0, fun u => by rw [ec]; exact low_const _ _ H1 u u0⟩
  rcases cube_search (j+5) (fun u => decide ((fib (j+5) q u L).length ≤ 1)) with a | ⟨u, hu⟩
  · -- one atom per fibre: every split is flat
    left
    have fl : ∀ y, Flat (j+5) c (tw (j+5) q (side y true L)) := by
      intro y u
      have l := of_decide_eq_true (a u)
      have s := S.split y true u
      have p : (fib (j+5) q u L).length
          = (side y true (fib (j+5) q u L)).length + (side y false (fib (j+5) q u L)).length := by
        generalize fib (j+5) q u L = M
        induction M with
        | nil => rfl
        | cons x M ih =>
          rw [side_cons, side_cons]
          cases e : x.2 y
          · rw [ite_eq_right (show ¬(false = true) by decide), ite_eq_left (show false = false from rfl),
              List.length_cons, List.length_cons]; omega
          · rw [ite_eq_left (show true = true from rfl), ite_eq_right (show ¬(true = false) by decide),
              List.length_cons, List.length_cons]; omega
      have zero : ∀ b, (side y b (fib (j+5) q u L)).length = 0 → tw (j+5) q (side y b L) u = 0 := by
        intro b hb
        unfold tw
        rw [fib_side, List.eq_nil_of_length_eq_zero hb]
        exact Int.mul_zero _
      by_cases z : (side y true (fib (j+5) q u L)).length = 0
      · exact Or.inl (zero true z)
      · right
        have := zero false (by omega)
        have s' : tw (j+5) q (side y false L) u = c - tw (j+5) q (side y true L) u := s
        omega
    have F := form_of_coords G (fun y => S.flat_coord y (fl y)) S.mar
    refine ⟨⟨q, c, S.ne, F⟩, ?_⟩
    rw [F.counts.1, F.counts.2]
    have a := v_units j 1 4 (fun _ => c) rfl (low_fun_const _ c) (cz _) S.ne
    have b := v_units j 1 4 (fun _ => - c) rfl (low_fun_const _ (-c)) (cz _) (fun z => S.ne (by omega))
    have t := V_both_le (j+5) (fun _ => c)
    rw [Nat.pow_add] at t
    refine ⟨?_, ?_⟩ <;> omega
  · -- two atoms in one fibre: the bit that separates them is exceptional
    right
    obtain ⟨y0, hy0⟩ : ∃ i, ¬ ((∃ s, ∀ a ∈ L, a.2 i = s) ∨
        ∃ t, t < j+5 ∧ ∃ s : Bool, ∀ a ∈ L, (a.2 i = true ↔ a.2 (q t) = s)) := by
      have l := of_decide_eq_false hu
      have Gf := good_fib (j+5) q u L G
      have mf := mem_fib (j+5) q u L
      match e : fib (j+5) q u L, l with
      | [], l => exact absurd (Nat.zero_le 1) l
      | [_], l => exact absurd (Nat.le_refl 1) l
      | a :: b :: M, _ =>
        rw [e] at Gf mf
        obtain ⟨i, hi⟩ := (List.pairwise_cons.1 Gf.2).1 b (.head _)
        have ma := mf a (.head _)
        have mb := mf b (.tail _ (.head _))
        refine ⟨i, ?_⟩
        rintro (⟨s, h⟩ | ⟨t, ht, s, h⟩)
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
    have sh := fun y => shape j c S.ne _ (S.low y true) (S.two y true)
    rcases sh y0 with f | ⟨E0, sum0, bal0⟩
    · exact absurd (S.flat_coord y0 f) hy0
    have co6 : Coords (j+6) (ext y0 q) L := by
      intro y
      have flat' : (∃ s, ∀ a ∈ L, a.2 y = s) ∨
          (∃ t, t < j+5 ∧ ∃ s : Bool, ∀ a ∈ L, (a.2 y = true ↔ a.2 (q t) = s)) →
          (∃ s, ∀ a ∈ L, a.2 y = s) ∨
          ∃ t, t < j+6 ∧ ∃ s : Bool, ∀ a ∈ L, (a.2 y = true ↔ a.2 (ext y0 q t) = s) := by
        rintro (h | ⟨t, ht, s, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨t+1, Nat.succ_lt_succ ht, s, h⟩
      rcases sh y with f | ⟨E, sum, _⟩
      · exact flat' (S.flat_coord y f)
      · right
        rcases agree j c S.ne _ _ _ (S.low y true) (S.low y0 true) (S.cost y true) (S.cost y0 true) S.tots E E0 with g | g
        · exact ⟨0, Nat.succ_pos _, true, S.twins y y0 true E sum g⟩
        · refine ⟨0, Nat.succ_pos _, false, S.twins y y0 false E sum (fun u => ?_)⟩
          have := S.split y0 true u
          rw [g u] at this
          have this : tw (j+5) q (side y0 false L) u = _ := this
          rw [this]; omega
    have cnt : pos L = 20 * 2^j ∧ negs L = 20 * 2^j := by
      have F := form_of_coords (g := tw (j+6) (ext y0 q) L) G co6 (fun _ => rfl)
      have e0 : ∀ u, tw (j+6) (ext y0 q) L (false, u) = c - tw (j+5) q (side y0 true L) u := fun u => by
        rw [tw_ext S]; rfl
      have e1 : ∀ u, tw (j+6) (ext y0 q) L (true, u) = - tw (j+5) q (side y0 true L) u := fun u => by
        rw [tw_ext S]; rfl
      rw [F.counts.1, F.counts.2]
      constructor
      · show V (j+5) _ + V (j+5) _ = _
        rw [v_congr _ _ _ e0, v_congr _ (fun u => - tw (j+6) (ext y0 q) L (true, u))
          (tw (j+5) q (side y0 true L)) (fun u => by rw [e1, Int.neg_neg]), Nat.add_comm]
        exact sum0
      · show V (j+5) (fun u => - tw (j+6) (ext y0 q) L (false, u))
          + V (j+5) (fun u => - - tw (j+6) (ext y0 q) L (true, u)) = _
        rw [v_congr _ _ _ (fun u => congrArg Neg.neg (e0 u)),
          v_congr _ (fun u => - - tw (j+6) (ext y0 q) L (true, u))
          (fun u => - tw (j+5) q (side y0 true L) u) (fun u => by rw [e1, Int.neg_neg]), Nat.add_comm, bal0]
        exact sum0
    refine ⟨?_, cnt⟩
    rcases E0 with ⟨t1, t2, s1, s2, l1, l2, n1, e⟩ | ⟨t1, t2, s1, s2, l1, l2, n1, e⟩ | ⟨t1, t2, t3, s1, s2, s3, l1, l2, l3, n1, n2, n3, e⟩
    · refine Or.inl ⟨ext y0 q, -c, fun z => S.ne (by omega), t1+1, t2+1, 0, s1, s2, true, by omega, by omega, by omega,
        by omega, by omega, by omega, form_of_coords G co6 ?_⟩
      intro u
      match u with
      | (false, v) =>
        rw [tw_ext S]
        show c - _ = -c * (lit (j+5) t1 s1 v + lit (j+5) t2 s2 v + 0 - 1)
        rw [e, Int.add_zero, Int.mul_sub, Int.neg_mul]; omega
      | (true, v) =>
        rw [tw_ext S]
        show - _ = -c * (lit (j+5) t1 s1 v + lit (j+5) t2 s2 v + 1 - 1)
        rw [e, Int.add_sub_cancel, Int.neg_mul]
    · refine Or.inl ⟨ext y0 q, c, S.ne, t1+1, t2+1, 0, s1, s2, false, by omega, by omega, by omega,
        by omega, by omega, by omega, form_of_coords G co6 ?_⟩
      intro u
      match u with
      | (false, v) =>
        rw [tw_ext S]
        show c - _ = c * (lit (j+5) t1 s1 v + lit (j+5) t2 s2 v + 1 - 1)
        rw [Int.add_sub_cancel]; exact e v
      | (true, v) =>
        rw [tw_ext S]
        show - _ = c * (lit (j+5) t1 s1 v + lit (j+5) t2 s2 v + 0 - 1)
        have := e v
        have this : c - tw (j+5) q (side y0 true L) v = _ := this
        rw [Int.add_zero, Int.mul_sub, ← this]; omega
    · refine Or.inr ⟨ext y0 q, -c, fun z => S.ne (by omega), t1+1, t2+1, t3+1, 0, s1, s2, s3, true, by omega, by omega,
        by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, form_of_coords G co6 ?_⟩
      intro u
      match u with
      | (false, v) =>
        rw [tw_ext S]
        show c - _ = -c * (lit (j+5) t1 s1 v + lit (j+5) t2 s2 v + lit (j+5) t3 s3 v + 0 - 2)
        rw [e, Int.add_zero, Int.mul_sub, Int.mul_sub, Int.neg_mul, Int.neg_mul]; omega
      | (true, v) =>
        rw [tw_ext S]
        show - _ = -c * (lit (j+5) t1 s1 v + lit (j+5) t2 s2 v + lit (j+5) t3 s3 v + 1 - 2)
        rw [e, Int.neg_mul]
        congr 2; omega

end Second
end I2
