import TopIdObstructions.Arrays
/-
Affine functions on the cube, by coefficient lists.

An alternating count of a strictly monotone affine function on the 6-cube is at least 22, by a
matching of 22 neighbouring pairs of corners. This is the binomial ratio 10/32. Doubling gives
11·2^(n-5) for every n ≥ 6, so an affine function with fewer violators has an inactive bit.
The zero set is then large, which leaves at most four active bits, all with equal weight up to sign.
-/
namespace I2

/-- Constant `a0` plus the sum of the coefficients whose bit is set. -/
def af : (n : Nat) → List Int → Int → Cube n → Int
  | 0, _, a0, _ => a0
  | n+1, as, a0, u => af n as.tail (a0 + if u.1 then as.headD 0 else 0) u.2

/-- Alternating count of positive values, by coefficient list. -/
def VL : Bool → Int → List Int → Nat
  | s, a0, [] => ind (if s then -a0 else a0)
  | s, a0, a :: as => VL s a0 as + VL (!s) (a0 + a) as

/-- Number of corners with a nonzero value, by coefficient list. -/
def NZ : Int → List Int → Nat
  | a0, [] => if a0 = 0 then 0 else 1
  | a0, a :: as => NZ a0 as + NZ (a0 + a) as

theorem v_af : ∀ n (as : List Int) (a0 : Int), as.length = n →
    V n (af n as a0) = VL false a0 as ∧ V n (fun u => - af n as a0 u) = VL true a0 as
  | 0, [], _, _ => ⟨rfl, rfl⟩
  | n+1, a :: as, a0, h => by
      have l : as.length = n := Nat.succ.inj h
      have p := v_af n as a0 l
      have q := v_af n as (a0 + a) l
      have e0 : ∀ u, af (n+1) (a :: as) a0 (false, u) = af n as a0 u := fun u => by
        show af n as (a0 + 0) u = _
        rw [Int.add_zero]
      have e1 : ∀ u, af (n+1) (a :: as) a0 (true, u) = af n as (a0 + a) u := fun _ => rfl
      constructor
      · show V n _ + V n _ = _
        rw [v_congr n _ _ e0, v_congr n _ _ (fun u => congrArg Neg.neg (e1 u)), p.1, q.2]
        rfl
      · have h0 : V n (fun u => - af (n+1) (a :: as) a0 (false, u)) = V n (fun u => - af n as a0 u) :=
          v_congr n _ _ (fun u => congrArg Neg.neg (e0 u))
        have h1 : V n (fun u => - - af (n+1) (a :: as) a0 (true, u)) = V n (af n as (a0 + a)) :=
          v_congr n _ _ (fun u => by rw [e1, Int.neg_neg])
        show V n (fun u => - af (n+1) (a :: as) a0 (false, u))
          + V n (fun u => - - af (n+1) (a :: as) a0 (true, u)) = VL true a0 as + VL false (a0 + a) as
        rw [h0, h1, p.2, q.1]

/-- Every polynomial of degree at most one is given by a coefficient list. -/
theorem low_af : ∀ n (f : Cube n → Int), Low n 2 f →
    ∃ as : List Int, ∃ a0, as.length = n ∧ ∀ u, f u = af n as a0 u
  | 0, f, _ => ⟨[], f (), rfl, fun u => by cases u; rfl⟩
  | n+1, f, H => by
      obtain ⟨as, a0, l, h⟩ := low_af n _ H.1
      have K := low_const n _ H.2
      refine ⟨(f (true, cz n) - f (false, cz n)) :: as, a0, congrArg Nat.succ l, fun u => ?_⟩
      have sh : ∀ m (bs : List Int) (b0 d : Int) (v : Cube m), af m bs (b0 + d) v = af m bs b0 v + d := by
        intro m
        induction m with
        | zero => intro bs b0 d v; rfl
        | succ m ih =>
          intro bs b0 d v
          show af m bs.tail (b0 + d + _) v.2 = af m bs.tail (b0 + _) v.2 + d
          rw [ih, ih, ih]; omega
      match u with
      | (false, v) =>
        show f (false, v) = af n as (a0 + 0) v
        rw [Int.add_zero]; exact h v
      | (true, v) =>
        show f (true, v) = af n as (a0 + (f (true, cz n) - f (false, cz n))) v
        rw [sh]
        have k : f (true, v) - f (false, v) = f (true, cz n) - f (false, cz n) := K v (cz n)
        have hv : f (false, v) = af n as a0 v := h v
        omega

theorem VL_perm {as bs : List Int} (p : as.Perm bs) : ∀ s a0, VL s a0 as = VL s a0 bs := by
  induction p with
  | nil => intro _ _; rfl
  | cons x _ ih => intro s a0; simp only [VL]; rw [ih, ih]
  | swap x y l =>
    intro s a0
    simp only [VL, Bool.not_not]
    rw [Int.add_right_comm a0 x y]; omega
  | trans _ _ h1 h2 => intro s a0; rw [h1, h2]

theorem NZ_perm {as bs : List Int} (p : as.Perm bs) : ∀ a0, NZ a0 as = NZ a0 bs := by
  induction p with
  | nil => intro _; rfl
  | cons x _ ih => intro a0; simp only [NZ]; rw [ih, ih]
  | swap x y l =>
    intro a0
    simp only [NZ]
    rw [Int.add_right_comm a0 x y]; omega
  | trans _ _ h1 h2 => intro a0; rw [h1, h2]

theorem VL_both : ∀ (as : List Int) s a0, VL s a0 as + VL (!s) a0 as = NZ a0 as
  | [], s, a0 => by
      simp only [VL, NZ, ind]
      cases s
      · simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
        split <;> split <;> split <;> omega
      · simp only [Bool.not_true, ite_true, Bool.false_eq_true, ite_false]
        split <;> split <;> split <;> omega
  | a :: as, s, a0 => by
      have p := VL_both as s a0
      have q := VL_both as (!s) (a0 + a)
      simp only [VL, NZ]; omega

/-- One inactive bit balances the signs exactly. -/
theorem VL_zero (s a0) (as : List Int) : VL s a0 (0 :: as) = NZ a0 as := by
  show VL s a0 as + VL (!s) (a0 + 0) as = _
  rw [Int.add_zero]; exact VL_both as s a0

theorem NZ_zeros : ∀ z a0 (as : List Int), NZ a0 (List.replicate z 0 ++ as) = 2^z * NZ a0 as
  | 0, a0, as => by rw [Nat.pow_zero, Nat.one_mul]; rfl
  | z+1, a0, as => by
      rw [List.replicate_succ]
      show NZ a0 (List.replicate z 0 ++ as) + NZ (a0 + 0) (List.replicate z 0 ++ as) = _
      rw [Int.add_zero, NZ_zeros z, Nat.pow_succ, Nat.mul_right_comm]; omega

/-- The nonzero coefficients. -/
def act (as : List Int) : List Int := as.filter (fun a => decide (a ≠ 0))

theorem act_cons (a) (as : List Int) : act (a :: as) = if a = 0 then act as else a :: act as := by
  unfold act
  by_cases h : a = 0
  · rw [ite_eq_left h, List.filter_cons_of_neg (by intro z; exact of_decide_eq_true z h)]
  · rw [ite_eq_right h, List.filter_cons_of_pos (p := fun a : Int => decide (a ≠ 0)) (decide_eq_true h)]

theorem act_ne {as : List Int} : ∀ a ∈ act as, a ≠ 0 := fun _ h =>
  of_decide_eq_true (List.mem_filter.1 h).2

theorem act_perm : ∀ as : List Int, ∃ z, z + (act as).length = as.length ∧
    as.Perm (List.replicate z 0 ++ act as)
  | [] => ⟨0, rfl, .nil⟩
  | a :: as => by
      obtain ⟨z, l, p⟩ := act_perm as
      rw [act_cons]
      by_cases h : a = 0
      · rw [ite_eq_left h]
        refine ⟨z+1, by rw [List.length_cons]; omega, ?_⟩
        rw [List.replicate_succ, h]; exact p.cons 0
      · rw [ite_eq_right h]
        refine ⟨z, by rw [List.length_cons, List.length_cons]; omega, ?_⟩
        exact (p.cons a).trans List.perm_middle.symm

/-! ### Making all coefficients positive -/
theorem flip_pos : ∀ as : List Int, (∀ a ∈ as, a ≠ 0) → ∃ bs : List Int, ∃ p : Bool, ∃ d : Int,
    bs.length = as.length ∧ (∀ b ∈ bs, 0 < b) ∧
    (∀ s a0, VL s a0 as = VL (s ^^ p) (a0 + d) bs) ∧ ∀ a0, NZ a0 as = NZ (a0 + d) bs
  | [], _ => ⟨[], false, 0, rfl, fun _ h => absurd h List.not_mem_nil,
      fun s a0 => by rw [Bool.xor_false, Int.add_zero], fun a0 => by rw [Int.add_zero]⟩
  | a :: as, h => by
      obtain ⟨bs, p, d, l, hb, hv, hn⟩ := flip_pos as (fun x hx => h x (.tail _ hx))
      have a0' := h a (.head _)
      by_cases ha : 0 < a
      · refine ⟨a :: bs, p, d, by rw [List.length_cons, List.length_cons, l], ?_, ?_, ?_⟩
        · intro b hb'
          rcases List.mem_cons.1 hb' with e | e
          · rw [e]; exact ha
          · exact hb b e
        · intro s a0
          simp only [VL]
          rw [hv, hv, Int.add_right_comm a0 a d]
          cases s <;> cases p <;> rfl
        · intro a0
          simp only [NZ]
          rw [hn, hn, Int.add_right_comm a0 a d]
      · refine ⟨-a :: bs, !p, d + a, by rw [List.length_cons, List.length_cons, l], ?_, ?_, ?_⟩
        · intro b hb'
          rcases List.mem_cons.1 hb' with e | e
          · rw [e]; omega
          · exact hb b e
        · intro s a0
          simp only [VL]
          have e1 : a0 + (d + a) = a0 + a + d := by omega
          have e2 : a0 + a + d + -a = a0 + d := by omega
          rw [hv, hv, e1, e2, Nat.add_comm]
          cases s <;> cases p <;> rfl
        · intro a0
          simp only [NZ]
          have e1 : a0 + (d + a) = a0 + a + d := by omega
          have e2 : a0 + a + d + -a = a0 + d := by omega
          rw [hn, hn, e1, e2, Nat.add_comm]

theorem pair_ind (x y : Int) (h : x < y) : 1 ≤ ind (-x) + ind y := by
  unfold ind; split <;> split <;> omega

theorem six_false (a w1 w2 w3 w4 w5 w6 : Int) (h1 : 0 < w1) (h2 : 0 < w2) (h3 : 0 < w3)
    (h4 : 0 < w4) (h5 : 0 < w5) (h6 : 0 < w6) : 22 ≤ VL false a [w1, w2, w3, w4, w5, w6] := by
  simp only [VL, Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true]
  have p0 := pair_ind (a + w1) (a + w1 + w2) (by omega)
  have p1 := pair_ind (a + w2) (a + w2 + w3) (by omega)
  have p2 := pair_ind (a + w3) (a + w1 + w3) (by omega)
  have p3 := pair_ind (a + w1 + w2 + w3) (a + w1 + w2 + w3 + w4) (by omega)
  have p4 := pair_ind (a + w4) (a + w1 + w4) (by omega)
  have p5 := pair_ind (a + w1 + w2 + w4) (a + w1 + w2 + w4 + w5) (by omega)
  have p6 := pair_ind (a + w1 + w3 + w4) (a + w1 + w3 + w4 + w5) (by omega)
  have p7 := pair_ind (a + w2 + w3 + w4) (a + w2 + w3 + w4 + w5) (by omega)
  have p8 := pair_ind (a + w5) (a + w1 + w5) (by omega)
  have p9 := pair_ind (a + w1 + w2 + w5) (a + w1 + w2 + w3 + w5) (by omega)
  have p10 := pair_ind (a + w1 + w3 + w5) (a + w1 + w3 + w5 + w6) (by omega)
  have p11 := pair_ind (a + w2 + w3 + w5) (a + w2 + w3 + w5 + w6) (by omega)
  have p12 := pair_ind (a + w1 + w4 + w5) (a + w1 + w4 + w5 + w6) (by omega)
  have p13 := pair_ind (a + w2 + w4 + w5) (a + w2 + w4 + w5 + w6) (by omega)
  have p14 := pair_ind (a + w3 + w4 + w5) (a + w3 + w4 + w5 + w6) (by omega)
  have p15 := pair_ind (a + w1 + w2 + w3 + w4 + w5) (a + w1 + w2 + w3 + w4 + w5 + w6) (by omega)
  have p16 := pair_ind (a + w6) (a + w1 + w6) (by omega)
  have p17 := pair_ind (a + w1 + w2 + w6) (a + w1 + w2 + w5 + w6) (by omega)
  have p18 := pair_ind (a + w1 + w3 + w6) (a + w1 + w2 + w3 + w6) (by omega)
  have p19 := pair_ind (a + w2 + w3 + w6) (a + w2 + w3 + w4 + w6) (by omega)
  have p20 := pair_ind (a + w1 + w4 + w6) (a + w1 + w3 + w4 + w6) (by omega)
  have p21 := pair_ind (a + w2 + w4 + w6) (a + w1 + w2 + w4 + w6) (by omega)
  omega

theorem six_true (a w1 w2 w3 w4 w5 w6 : Int) (h1 : 0 < w1) (h2 : 0 < w2) (h3 : 0 < w3)
    (h4 : 0 < w4) (h5 : 0 < w5) (h6 : 0 < w6) : 22 ≤ VL true a [w1, w2, w3, w4, w5, w6] := by
  simp only [VL, Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true]
  have p0 := pair_ind (a) (a + w1) (by omega)
  have p1 := pair_ind (a + w1 + w2) (a + w1 + w2 + w3) (by omega)
  have p2 := pair_ind (a + w1 + w3) (a + w1 + w3 + w5) (by omega)
  have p3 := pair_ind (a + w2 + w3) (a + w2 + w3 + w4) (by omega)
  have p4 := pair_ind (a + w1 + w4) (a + w1 + w3 + w4) (by omega)
  have p5 := pair_ind (a + w2 + w4) (a + w1 + w2 + w4) (by omega)
  have p6 := pair_ind (a + w3 + w4) (a + w3 + w4 + w5) (by omega)
  have p7 := pair_ind (a + w1 + w2 + w3 + w4) (a + w1 + w2 + w3 + w4 + w5) (by omega)
  have p8 := pair_ind (a + w1 + w5) (a + w1 + w4 + w5) (by omega)
  have p9 := pair_ind (a + w2 + w5) (a + w1 + w2 + w5) (by omega)
  have p10 := pair_ind (a + w3 + w5) (a + w2 + w3 + w5) (by omega)
  have p11 := pair_ind (a + w1 + w2 + w3 + w5) (a + w1 + w2 + w3 + w5 + w6) (by omega)
  have p12 := pair_ind (a + w4 + w5) (a + w2 + w4 + w5) (by omega)
  have p13 := pair_ind (a + w1 + w2 + w4 + w5) (a + w1 + w2 + w4 + w5 + w6) (by omega)
  have p14 := pair_ind (a + w1 + w3 + w4 + w5) (a + w1 + w3 + w4 + w5 + w6) (by omega)
  have p15 := pair_ind (a + w2 + w3 + w4 + w5) (a + w2 + w3 + w4 + w5 + w6) (by omega)
  have p16 := pair_ind (a + w1 + w6) (a + w1 + w2 + w6) (by omega)
  have p17 := pair_ind (a + w2 + w6) (a + w2 + w3 + w6) (by omega)
  have p18 := pair_ind (a + w3 + w6) (a + w1 + w3 + w6) (by omega)
  have p19 := pair_ind (a + w1 + w2 + w3 + w6) (a + w1 + w2 + w3 + w4 + w6) (by omega)
  have p20 := pair_ind (a + w4 + w6) (a + w1 + w4 + w6) (by omega)
  have p21 := pair_ind (a + w5 + w6) (a + w1 + w5 + w6) (by omega)
  omega

/-! ### At least 22 of 64 violators when six bits are active -/
theorem VL_six (s a0) (as : List Int) (h : ∀ a ∈ as, a ≠ 0) (l : as.length = 6) :
    22 ≤ VL s a0 as := by
  obtain ⟨bs, p, d, lb, hb, hv, _⟩ := flip_pos as h
  rw [hv]
  match bs, lb.trans l, hb with
  | [w1, w2, w3, w4, w5, w6], _, hb =>
    have m1 := hb w1 (by simp)
    have m2 := hb w2 (by simp)
    have m3 := hb w3 (by simp)
    have m4 := hb w4 (by simp)
    have m5 := hb w5 (by simp)
    have m6 := hb w6 (by simp)
    cases (s ^^ p)
    · exact six_false _ _ _ _ _ _ _ m1 m2 m3 m4 m5 m6
    · exact six_true _ _ _ _ _ _ _ m1 m2 m3 m4 m5 m6

theorem VL_active : ∀ j s a0 (as : List Int), (∀ a ∈ as, a ≠ 0) → as.length = j + 6 →
    22 * 2^j ≤ VL s a0 as
  | 0, s, a0, as, h, l => VL_six s a0 as h l
  | j+1, s, a0, a :: as, h, l => by
      have l' : as.length = j + 6 := Nat.succ.inj l
      have h' : ∀ x ∈ as, x ≠ 0 := fun x hx => h x (.tail _ hx)
      have p := VL_active j s a0 as h' l'
      have q := VL_active j (!s) (a0 + a) as h' l'
      simp only [VL]; rw [Nat.pow_succ]; omega

/-! ### Zeros of an affine form -/
/-- Two active bits of different absolute weight leave at most one zero in every four corners. -/
theorem NZ_unequal : ∀ (l : List Int) (a0 v w : Int), v ≠ 0 → w ≠ 0 → v ≠ w → v ≠ -w →
    3 * 2^l.length ≤ NZ a0 (v :: w :: l)
  | [], a0, v, w, hv, hw, ne, ne' => by
      simp only [NZ, List.length_nil]
      split <;> split <;> split <;> split <;> omega
  | x :: l, a0, v, w, hv, hw, ne, ne' => by
      have p := NZ_unequal l a0 v w hv hw ne ne'
      have q := NZ_unequal l (a0 + x) v w hv hw ne ne'
      have e : NZ a0 (v :: w :: x :: l) = NZ a0 (v :: w :: l) + NZ (a0 + x) (v :: w :: l) := by
        have pm : (v :: w :: x :: l).Perm (x :: v :: w :: l) :=
          (List.Perm.swap x w l |>.cons v).trans (List.Perm.swap x v (w :: l))
        rw [NZ_perm pm]; rfl
      rw [e, List.length_cons, Nat.pow_succ]; omega

/-- If the zero set is larger than a quarter, all weights agree up to sign. -/
theorem NZ_equal : ∀ (l : List Int) (a0 v : Int), (∀ b ∈ v :: l, b ≠ 0) →
    NZ a0 (v :: l) < 3 * 2^(l.length - 1) → ∀ b ∈ l, b = v ∨ b = -v := by
  intro l a0 v hp h b hb
  by_cases e : b = v ∨ b = -v
  · exact e
  · exfalso
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hb
    have pm : (v :: (s ++ b :: t)).Perm (v :: b :: (s ++ t)) := List.perm_middle.cons v
    rw [NZ_perm pm] at h
    have := NZ_unequal (s ++ t) a0 v b (hp v (.head _)) (hp b (.tail _ hb))
      (fun z => e (Or.inl z.symm)) (fun z => e (Or.inr (by omega)))
    have el : (s ++ b :: t).length - 1 = (s ++ t).length := by
      rw [List.length_append, List.length_append, List.length_cons]; omega
    rw [el] at h; omega

theorem NZ_const5 (t v : Int) (hv : v ≠ 0) : 22 ≤ NZ t [v, v, v, v, v] := by
  have e : NZ t [v, v, v, v, v] = NZ t [] + 5 * NZ (t+v) [] + 10 * NZ (t+v+v) []
      + 10 * NZ (t+v+v+v) [] + 5 * NZ (t+v+v+v+v) [] + NZ (t+v+v+v+v+v) [] := by
    simp only [NZ]; omega
  rw [e]
  simp only [NZ]
  split <;> split <;> split <;> split <;> split <;> split <;> omega

theorem NZ_const4 (t v : Int) (hv : v ≠ 0) (h : NZ t [v, v, v, v] ≤ 10) :
    t + v + v = 0 ∧ NZ t [v, v, v, v] = 10 := by
  have e : NZ t [v, v, v, v] = NZ t [] + 4 * NZ (t+v) [] + 6 * NZ (t+v+v) []
      + 4 * NZ (t+v+v+v) [] + NZ (t+v+v+v+v) [] := by
    simp only [NZ]; omega
  rw [e] at h ⊢
  simp only [NZ] at h ⊢
  revert h
  split <;> split <;> split <;> split <;> split <;> intro h <;> refine ⟨?_, ?_⟩ <;> omega

theorem NZ_const3 (t v : Int) (hv : v ≠ 0) (h : NZ t [v, v, v] ≤ 5) :
    (t + v = 0 ∨ t + v + v = 0) ∧ NZ t [v, v, v] = 5 := by
  have e : NZ t [v, v, v] = NZ t [] + 3 * NZ (t+v) [] + 3 * NZ (t+v+v) []
      + NZ (t+v+v+v) [] := by
    simp only [NZ]; omega
  rw [e] at h ⊢
  simp only [NZ] at h ⊢
  revert h
  split <;> split <;> split <;> split <;> intro h <;> refine ⟨?_, ?_⟩ <;> omega

theorem lt_of_mul_lt {a b c : Nat} (h : a * b < a * c) : b < c := by
  rcases Nat.lt_or_ge b c with l | l
  · exact l
  · exact absurd (Nat.mul_le_mul_left a l) (Nat.not_le_of_gt h)

theorem NZ_five (a0) (as : List Int) (h : ∀ a ∈ as, a ≠ 0) (l : as.length = 5) :
    22 ≤ NZ a0 as := by
  obtain ⟨bs, p, d, lb, hb, _, hn⟩ := flip_pos as h
  rw [hn]
  match bs, lb.trans l, hb with
  | [v, w2, w3, w4, w5], _, hb =>
    by_cases c : NZ (a0 + d) [v, w2, w3, w4, w5] < 3 * 2^([w2, w3, w4, w5].length - 1)
    · have e := NZ_equal _ _ v (fun b h => by have := hb b h; omega) c
      have hv := hb v (.head _)
      have ps : ∀ b ∈ [w2, w3, w4, w5], b = v := fun b h => by
        have := e b h; have := hb b (.tail _ h); omega
      have e2 := ps w2 (by simp)
      have e3 := ps w3 (by simp)
      have e4 := ps w4 (by simp)
      have e5 := ps w5 (by simp)
      rw [e2, e3, e4, e5]
      generalize a0 + d = t
      exact NZ_const5 t v (by omega)
    · have : 3 * 2^([w2, w3, w4, w5].length - 1) = 24 := rfl
      omega

theorem NZ_active : ∀ j a0 (as : List Int), (∀ a ∈ as, a ≠ 0) → as.length = j + 5 →
    22 * 2^j ≤ NZ a0 as
  | 0, a0, as, h, l => NZ_five a0 as h l
  | j+1, a0, a :: as, h, l => by
      have l' : as.length = j + 5 := Nat.succ.inj l
      have h' : ∀ x ∈ as, x ≠ 0 := fun x hx => h x (.tail _ hx)
      have p := NZ_active j a0 as h' l'
      have q := NZ_active j (a0 + a) as h' l'
      simp only [NZ]; rw [Nat.pow_succ]; omega

/-! ### Literals and the shape of a cheap split -/
/-- Indicator that bit `t` equals `s`. -/
def lit (n t : Nat) (s : Bool) (u : Cube n) : Int := if co n t u = s then 1 else 0

theorem lit_01 (n t s u) : lit n t s u = 0 ∨ lit n t s u = 1 := by
  unfold lit; split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem lit_not (n t s u) : lit n t (!s) u = 1 - lit n t s u := by
  unfold lit; cases co n t u <;> cases s <;> decide

/-- Weighted sum of selected bits. -/
def evs (n : Nat) : List (Nat × Int) → Cube n → Int
  | [], _ => 0
  | p :: ts, u => p.2 * lit n p.1 true u + evs n ts u

theorem evs_shift (n) (b : Bool) (u : Cube n) : ∀ ts : List (Nat × Int),
    evs (n+1) (ts.map (fun p => (p.1 + 1, p.2))) (b, u) = evs n ts u
  | [] => rfl
  | p :: ts => by
      show p.2 * lit n p.1 true u + evs (n+1) (ts.map _) (b, u) = _
      rw [evs_shift n b u ts]; rfl

/-- Read off the active bits of an affine form. -/
theorem af_evs : ∀ n (as : List Int) a0, as.length = n → ∃ ts : List (Nat × Int),
    ts.map Prod.snd = act as ∧ ts.Pairwise (fun p q => p.1 < q.1) ∧ (∀ p ∈ ts, p.1 < n) ∧
    ∀ u, af n as a0 u = a0 + evs n ts u
  | 0, [], a0, _ => ⟨[], rfl, .nil, fun _ h => absurd h List.not_mem_nil, fun _ => (Int.add_zero a0).symm⟩
  | n+1, a :: as, a0, l => by
      obtain ⟨ts, m, pw, lt, ev⟩ := af_evs n as a0 (Nat.succ.inj l)
      obtain ⟨ts', m', _, _, ev'⟩ := af_evs n as (a0 + a) (Nat.succ.inj l)
      have sh : ∀ v, af n as (a0 + a) v = af n as a0 v + a := by
        have : ∀ m (bs : List Int) (b0 d : Int) (v : Cube m), af m bs (b0 + d) v = af m bs b0 v + d := by
          intro m
          induction m with
          | zero => intro bs b0 d v; rfl
          | succ m ih =>
            intro bs b0 d v
            show af m bs.tail (b0 + d + _) v.2 = af m bs.tail (b0 + _) v.2 + d
            rw [ih, ih, ih]; omega
        exact this n as a0 a
      have m1 : (ts.map (fun p => (p.1 + 1, p.2))).map Prod.snd = act as := by
        rw [List.map_map, ← m]; rfl
      have pw1 : (ts.map (fun p => (p.1 + 1, p.2))).Pairwise (fun p q => p.1 < q.1) :=
        List.pairwise_map.2 (pw.imp (fun h => Nat.succ_lt_succ h))
      have lt1 : ∀ p ∈ ts.map (fun p => (p.1 + 1, p.2)), p.1 < n + 1 := by
        intro p hp
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
        exact Nat.succ_lt_succ (lt x hx)
      by_cases h : a = 0
      · refine ⟨ts.map (fun p => (p.1 + 1, p.2)), by rw [act_cons, ite_eq_left h]; exact m1, pw1, lt1, ?_⟩
        intro u
        match u with
        | (false, v) =>
          rw [evs_shift, ← ev]
          show af n as (a0 + 0) v = _
          rw [Int.add_zero]
        | (true, v) =>
          rw [evs_shift, ← ev]
          show af n as (a0 + a) v = _
          rw [h, Int.add_zero]
      · refine ⟨(0, a) :: ts.map (fun p => (p.1 + 1, p.2)), ?_, ?_, ?_, ?_⟩
        · rw [act_cons, ite_eq_right h, List.map_cons, m1]
        · refine List.pairwise_cons.2 ⟨fun p hp => ?_, pw1⟩
          obtain ⟨x, _, rfl⟩ := List.mem_map.1 hp
          exact Nat.succ_pos _
        · intro p hp
          rcases List.mem_cons.1 hp with e | e
          · rw [e]; exact Nat.succ_pos n
          · exact lt1 p e
        · intro u
          match u with
          | (false, v) =>
            show af n as (a0 + 0) v = a0 + (a * 0 + evs (n+1) (ts.map _) (false, v))
            rw [evs_shift, Int.add_zero, ev, Int.mul_zero, Int.zero_add]
          | (true, v) =>
            show af n as (a0 + a) v = a0 + (a * 1 + evs (n+1) (ts.map _) (true, v))
            rw [evs_shift, sh, ev, Int.mul_one]; omega

/-- All values are 0 or c. -/
def Flat (n : Nat) (c : Int) (A : Cube n → Int) : Prop := ∀ u, A u = 0 ∨ A u = c
/-- c times the sum of two literals on distinct bits. -/
def Exc2 (n : Nat) (c : Int) (A : Cube n → Int) : Prop :=
  ∃ t1 t2 s1 s2, t1 < n ∧ t2 < n ∧ t1 ≠ t2 ∧ ∀ u, A u = c * (lit n t1 s1 u + lit n t2 s2 u)
/-- c times (the sum of three literals on distinct bits, minus one). -/
def Exc3 (n : Nat) (c : Int) (A : Cube n → Int) : Prop :=
  ∃ t1 t2 t3 s1 s2 s3, t1 < n ∧ t2 < n ∧ t3 < n ∧ t1 ≠ t2 ∧ t1 ≠ t3 ∧ t2 ≠ t3 ∧
    ∀ u, A u = c * (lit n t1 s1 u + lit n t2 s2 u + lit n t3 s3 u - 1)

/-- One coefficient ±c is c times a literal, up to a shift by c when the literal is negated. -/
theorem lit_coef (n t) (c v : Int) (h : v = c ∨ v = -c) : ∃ s : Bool, ∃ e : Int,
    (∀ u, v * lit n t true u = c * lit n t s u - e) ∧ (e = 0 ∧ v = c ∨ e = c ∧ v = -c) := by
  rcases h with h | h
  · exact ⟨true, 0, fun u => by rw [h]; omega, Or.inl ⟨rfl, h⟩⟩
  · refine ⟨false, c, fun u => ?_, Or.inr ⟨rfl, h⟩⟩
    have := lit_not n t true u
    rw [show (!true) = false from rfl] at this
    rw [this, h, Int.mul_sub, Int.neg_mul]; omega

/-- Replace a coefficient ±c by c at the cost of a shift, and move it to the end. -/
theorem NZ_norm (t c v e : Int) (l : List Int) (h : e = 0 ∧ v = c ∨ e = c ∧ v = -c) :
    NZ t (v :: l) = NZ (t - e) (l ++ [c]) := by
  rw [NZ_perm (List.perm_append_singleton c l)]
  simp only [NZ]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [Int.sub_zero]
  · rw [Int.sub_add_cancel, ← Int.sub_eq_add_neg]; omega

theorem af_shift : ∀ m (bs : List Int) (b0 d : Int) (v : Cube m),
    af m bs (b0 + d) v = af m bs b0 v + d
  | 0, _, _, _, _ => rfl
  | m+1, bs, b0, d, v => by
      show af m bs.tail (b0 + d + _) v.2 = af m bs.tail (b0 + _) v.2 + d
      rw [af_shift m, af_shift m, af_shift m _ b0]; omega

/-- **Shape of a cheap split.** On at least five pivots, an affine split A, c - A with fewer than
11/8 of the parity count is flat, or is one of two exceptional forms with exactly 5/4. -/
theorem shape (j : Nat) (c : Int) (hc : c ≠ 0) (A : Cube (j+5) → Int) (H : Low (j+5) 2 A)
    (small : V (j+5) A + V (j+5) (fun u => c - A u) < 22 * 2^j) :
    Flat (j+5) c A ∨ ((Exc2 (j+5) c A ∨ Exc2 (j+5) c (fun u => c - A u) ∨ Exc3 (j+5) c A) ∧
      V (j+5) A + V (j+5) (fun u => c - A u) = 20 * 2^j ∧
      V (j+5) (fun u => - A u) + V (j+5) (fun u => - (c - A u))
        = V (j+5) A + V (j+5) (fun u => c - A u)) := by
  obtain ⟨as, a0, l, ha⟩ := low_af (j+5) A H
  have sum : V (j+5) A + V (j+5) (fun u => c - A u) = VL true (a0 - c) (c :: as) := by
    rw [v_congr _ _ _ ha, v_congr _ (fun u => c - A u) (fun u => - af (j+5) as (a0 - c) u) (fun u => by
      show c - A u = _
      rw [ha, Int.sub_eq_add_neg, Int.sub_eq_add_neg, af_shift]; omega),
      (v_af _ as a0 l).1, (v_af _ as (a0 - c) l).2]
    show _ = VL true (a0 - c) as + VL (!true) (a0 - c + c) as
    rw [Int.sub_add_cancel]; exact Nat.add_comm _ _
  have sum' : V (j+5) (fun u => - A u) + V (j+5) (fun u => - (c - A u)) = VL false (a0 - c) (c :: as) := by
    rw [v_congr _ (fun u => - A u) (fun u => - af (j+5) as a0 u) (fun u => by rw [ha]),
      v_congr _ (fun u => - (c - A u)) (af (j+5) as (a0 - c)) (fun u => by
      rw [ha, show a0 - c = a0 + -c from rfl, af_shift]; omega),
      (v_af _ as a0 l).2, (v_af _ as (a0 - c) l).1]
    show _ = VL false (a0 - c) as + VL (!false) (a0 - c + c) as
    rw [Int.sub_add_cancel]; exact Nat.add_comm _ _
  rw [sum] at small
  rw [sum, sum']
  obtain ⟨z, lz, pz⟩ := act_perm as
  obtain ⟨ts, tm, tp, tl, te⟩ := af_evs (j+5) as a0 l
  have hν := @act_ne as
  have hν' : ∀ a ∈ c :: act as, a ≠ 0 := fun a h => by
    rcases List.mem_cons.1 h with e | e
    · rw [e]; exact hc
    · exact hν a e
  rw [l] at lz
  match z, lz, pz with
  | 0, lz, pz =>
    exfalso
    have p : (c :: as).Perm (c :: act as) := pz.cons c
    rw [VL_perm p] at small
    have := VL_active j true (a0 - c) (c :: act as) hν' (by rw [List.length_cons]; omega)
    omega
  | z+1, lz, pz =>
    have p : (c :: as).Perm (0 :: (List.replicate z 0 ++ c :: act as)) := by
      refine (pz.cons c).trans ?_
      rw [List.replicate_succ]
      exact (List.Perm.swap 0 c _).trans ((List.perm_middle.symm).cons 0)
    rw [VL_perm p, VL_zero, NZ_zeros] at small
    rw [VL_perm p, VL_perm p, VL_zero, VL_zero, NZ_zeros]
    have eqv := NZ_equal (act as) (a0 - c) c hν'
    generalize act as = ν at *
    have pj : 0 < 2^j := Nat.two_pow_pos j
    match ν, ts, tm, tp, tl, te, lz with
    | [], [], _, _, _, te, lz =>
      left
      have ez : z = j + 4 := by simp only [List.length_nil] at lz; omega
      have N : NZ (a0 - c) [c] ≤ 1 := by
        rw [ez, Nat.pow_add] at small
        have : 2^j * 2^4 * NZ (a0 - c) [c] = 2^j * (16 * NZ (a0 - c) [c]) := Nat.mul_assoc _ _ _
        rw [this, Nat.mul_comm 22] at small
        have := lt_of_mul_lt small
        omega
      intro u
      rw [ha, te]
      show a0 + 0 = 0 ∨ a0 + 0 = c
      simp only [NZ] at N
      revert N
      split <;> split <;> intro N <;> omega
    | [v1], [(t1, w1)], tm, _, _, te, lz =>
      left
      obtain rfl : w1 = v1 := (List.cons.inj tm).1
      have ez : z = j + 3 := by simp only [List.length_cons, List.length_nil] at lz; omega
      have N : NZ (a0 - c) [c, w1] ≤ 2 := by
        rw [ez, Nat.pow_add] at small
        have : 2^j * 2^3 * NZ (a0 - c) [c, w1] = 2^j * (8 * NZ (a0 - c) [c, w1]) := Nat.mul_assoc _ _ _
        rw [this, Nat.mul_comm 22] at small
        have := lt_of_mul_lt small
        omega
      obtain ⟨s1, e1, h1, d1⟩ := lit_coef (j+5) t1 c w1 (eqv (by
        simp only [List.length_cons, List.length_nil]; omega) w1 (.head _))
      rw [NZ_perm (List.Perm.swap w1 c []), NZ_norm _ c w1 e1 [c] d1] at N
      have a : a0 = e1 := by
        simp only [List.cons_append, List.nil_append, NZ] at N
        revert N
        split <;> split <;> split <;> intro N <;> omega
      intro u
      rw [ha, te]
      show a0 + (w1 * lit (j+5) t1 true u + 0) = 0 ∨ a0 + (w1 * lit (j+5) t1 true u + 0) = c
      rw [h1, a]
      rcases lit_01 (j+5) t1 s1 u with h | h <;> rw [h]
      · left; omega
      · right; omega
    | [v1, v2], [(t1, w1), (t2, w2)], tm, tp, tl, te, lz =>
      right
      obtain rfl : w1 = v1 := (List.cons.inj tm).1
      obtain rfl : w2 = v2 := (List.cons.inj (List.cons.inj tm).2).1
      have ez : z = j + 2 := by simp only [List.length_cons, List.length_nil] at lz; omega
      rw [ez, Nat.pow_add, show 2^j * 2^2 * NZ (a0 - c) [c, w1, w2] =
        2^j * (4 * NZ (a0 - c) [c, w1, w2]) from Nat.mul_assoc _ _ _] at small ⊢
      have N : NZ (a0 - c) [c, w1, w2] ≤ 5 := by
        rw [Nat.mul_comm 22] at small
        have := lt_of_mul_lt small
        omega
      have eq2 := eqv (by simp only [List.length_cons, List.length_nil]; omega)
      obtain ⟨s1, e1, h1, d1⟩ := lit_coef (j+5) t1 c w1 (eq2 w1 (.head _))
      obtain ⟨s2, e2, h2, d2⟩ := lit_coef (j+5) t2 c w2 (eq2 w2 (.tail _ (.head _)))
      have r : NZ (a0 - c) [c, w1, w2] = NZ (a0 - c - e1 - e2) [c, c, c] := by
        rw [NZ_perm (List.perm_append_singleton c [w1, w2]).symm]
        show NZ _ (w1 :: [w2, c]) = _
        rw [NZ_norm _ c w1 e1 _ d1]
        show NZ _ (w2 :: [c, c]) = _
        rw [NZ_norm _ c w2 e2 _ d2]; rfl
      rw [r] at N ⊢
      obtain ⟨sh, cnt⟩ := NZ_const3 _ c hc N
      have lt1 := tl (t1, w1) (.head _)
      have lt2 := tl (t2, w2) (.tail _ (.head _))
      have ne : t1 ≠ t2 := Nat.ne_of_lt ((List.pairwise_cons.1 tp).1 (t2, w2) (.head _))
      have val : ∀ u, A u = a0 - e1 - e2 + c * (lit (j+5) t1 s1 u + lit (j+5) t2 s2 u) := by
        intro u
        rw [ha, te]
        show a0 + (w1 * lit (j+5) t1 true u + (w2 * lit (j+5) t2 true u + 0)) = _
        rw [h1, h2, Int.mul_add]; omega
      refine ⟨?_, by rw [cnt]; omega, rfl⟩
      rcases sh with sh | sh
      · refine Or.inl ⟨t1, t2, s1, s2, lt1, lt2, ne, fun u => ?_⟩
        rw [val]; omega
      · refine Or.inr (Or.inl ⟨t1, t2, !s1, !s2, lt1, lt2, ne, fun u => ?_⟩)
        show c - A u = _
        rw [val, lit_not, lit_not, Int.mul_add, Int.mul_add, Int.mul_sub, Int.mul_sub]; omega
    | [v1, v2, v3], [(t1, w1), (t2, w2), (t3, w3)], tm, tp, tl, te, lz =>
      right
      obtain rfl : w1 = v1 := (List.cons.inj tm).1
      obtain rfl : w2 = v2 := (List.cons.inj (List.cons.inj tm).2).1
      obtain rfl : w3 = v3 := (List.cons.inj (List.cons.inj (List.cons.inj tm).2).2).1
      have ez : z = j + 1 := by simp only [List.length_cons, List.length_nil] at lz; omega
      rw [ez, Nat.pow_add, show 2^j * 2^1 * NZ (a0 - c) [c, w1, w2, w3] =
        2^j * (2 * NZ (a0 - c) [c, w1, w2, w3]) from Nat.mul_assoc _ _ _] at small ⊢
      have N : NZ (a0 - c) [c, w1, w2, w3] ≤ 10 := by
        rw [Nat.mul_comm 22] at small
        have := lt_of_mul_lt small
        omega
      have eq2 := eqv (by simp only [List.length_cons, List.length_nil]; omega)
      obtain ⟨s1, e1, h1, d1⟩ := lit_coef (j+5) t1 c w1 (eq2 w1 (.head _))
      obtain ⟨s2, e2, h2, d2⟩ := lit_coef (j+5) t2 c w2 (eq2 w2 (.tail _ (.head _)))
      obtain ⟨s3, e3, h3, d3⟩ := lit_coef (j+5) t3 c w3 (eq2 w3 (.tail _ (.tail _ (.head _))))
      have r : NZ (a0 - c) [c, w1, w2, w3] = NZ (a0 - c - e1 - e2 - e3) [c, c, c, c] := by
        rw [NZ_perm (List.perm_append_singleton c [w1, w2, w3]).symm]
        show NZ _ (w1 :: [w2, w3, c]) = _
        rw [NZ_norm _ c w1 e1 _ d1]
        show NZ _ (w2 :: [w3, c, c]) = _
        rw [NZ_norm _ c w2 e2 _ d2]
        show NZ _ (w3 :: [c, c, c]) = _
        rw [NZ_norm _ c w3 e3 _ d3]; rfl
      rw [r] at N ⊢
      obtain ⟨sh, cnt⟩ := NZ_const4 _ c hc N
      have tp1 := List.pairwise_cons.1 tp
      have tp2 := List.pairwise_cons.1 tp1.2
      refine ⟨Or.inr (Or.inr ⟨t1, t2, t3, s1, s2, s3, tl (t1, w1) (.head _),
        tl (t2, w2) (.tail _ (.head _)), tl (t3, w3) (.tail _ (.tail _ (.head _))),
        Nat.ne_of_lt (tp1.1 (t2, w2) (.head _)), Nat.ne_of_lt (tp1.1 (t3, w3) (.tail _ (.head _))),
        Nat.ne_of_lt (tp2.1 (t3, w3) (.head _)), fun u => ?_⟩), by rw [cnt]; omega, rfl⟩
      rw [ha, te]
      show a0 + (w1 * lit (j+5) t1 true u + (w2 * lit (j+5) t2 true u + (w3 * lit (j+5) t3 true u + 0))) = _
      rw [h1, h2, h3, Int.mul_sub, Int.mul_add, Int.mul_add]; omega
    | v1 :: v2 :: v3 :: v4 :: ν, ts, _, _, _, _, lz =>
      exfalso
      have lν : (c :: v1 :: v2 :: v3 :: v4 :: ν).length = ν.length + 5 := rfl
      have b := NZ_active ν.length (a0 - c) _ hν' lν
      have ez : z + ν.length = j := by simp only [List.length_cons] at lz; omega
      have m := Nat.mul_le_mul_left (2^z) b
      have : 2^z * (22 * 2^ν.length) = 22 * 2^j := by
        rw [← ez, Nat.pow_add, Nat.mul_left_comm]
      omega
end I2
