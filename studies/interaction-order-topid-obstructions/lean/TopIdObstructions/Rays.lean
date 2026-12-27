import TopIdObstructions.Explicit
/-
Consequences of the classification below the cap C_k: the circuit property in every ambient
dimension, one ray per token, small non-faces, and categorical alphabets.
-/
namespace I2
section Rays
variable {ι : Type}

/-- The cap: 5·2^(k-2) for k = 2, 3 and 11·2^(k-3) for k ≥ 4. -/
def cap (k : Nat) : Nat := if k < 4 then 5 * 2^(k-2) else 11 * 2^(k-3)

/-- The list of allowed arrays: parity always, the two weighted arrays only for k ≥ 4. -/
def Listed (k : Nat) (L : Arr ι) : Prop := Row1 k L ∨ (4 ≤ k ∧ (Row2 k L ∨ Row3 k L))

theorem classify (k : Nat) (hk : 2 ≤ k) (L : Arr ι) (G : Good L) (ne : L ≠ []) (A : Ann k L)
    (small : pos L < cap k) : Listed k L := by
  by_cases h : k < 4
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    unfold cap at small
    rw [ite_eq_left h, Nat.add_sub_cancel] at small
    obtain ⟨q, c, hc, f, co⟩ := gap j L G ne A small
    exact Or.inl ⟨q, c, hc, fun u => Or.inr ⟨hc, f u⟩, co⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
    unfold cap at small
    rw [ite_eq_right h, show j + 4 - 3 = j + 1 by omega] at small
    rcases second_gap j L G ne A small with r | r
    · exact Or.inl r.1
    · exact Or.inr ⟨by omega, r.1⟩

theorem listed_ann {k} {L : Arr ι} (R : Listed k L) : Ann k L := by
  rcases R with r | ⟨_, r | r⟩
  · exact row1_ann r
  · exact row2_ann r
  · exact row3_ann r

/-- Every listed array has a pivot form whose function is determined by its zero set. -/
theorem listed_rigid {k} {L : Arr ι} (R : Listed k L) :
    ∃ n r q g, n - k = r ∧ Form n q L g ∧ Rigid n r g := by
  rcases R with ⟨q, c, hc, F⟩ | ⟨_, ⟨q, c, hc, t1, t2, t3, s1, s2, s3, l1, l2, l3, n1, n2, n3, F⟩ |
    ⟨q, c, hc, t1, t2, t3, t4, s1, s2, s3, s4, l1, l2, l3, l4, n1, n2, n3, n4, n5, n6, F⟩⟩
  · exact ⟨k+1, 1, q, _, by omega, F, rigid_const _ c hc⟩
  · refine ⟨k+2, 2, q, _, by omega, F, ?_⟩
    have r := rigid3 (k+2) c hc (t1, s1) (t2, s2) (t3, s3) (by simp [n1, n2, n3]) (by simp [l1, l2, l3])
    have e : (fun u => c * (sumlit (k+2) [(t1, s1), (t2, s2), (t3, s3)] u - 1))
        = fun u => c * (lit (k+2) t1 s1 u + lit (k+2) t2 s2 u + lit (k+2) t3 s3 u - 1) := by
      funext u; simp only [sumlit, Int.add_zero, Int.add_assoc]
    rwa [e] at r
  · refine ⟨k+2, 2, q, _, by omega, F, ?_⟩
    have r := rigid4 (k+2) c hc (t1, s1) (t2, s2) (t3, s3) (t4, s4) (by simp [n1, n2, n3, n4, n5, n6])
      (by simp [l1, l2, l3, l4])
    have e : (fun u => c * (sumlit (k+2) [(t1, s1), (t2, s2), (t3, s3), (t4, s4)] u - 2))
        = fun u => c * (lit (k+2) t1 s1 u + lit (k+2) t2 s2 u + lit (k+2) t3 s3 u + lit (k+2) t4 s4 u - 2) := by
      funext u; simp only [sumlit, Int.add_zero, Int.add_assoc]
    rwa [e] at r

/-! ### Weight functions on a finite universe of distinct points -/
def Apt (P : List (ι → Bool)) : Prop := P.Pairwise (fun x y => ∃ i, x i ≠ y i)

/-- The array of a weight function on the universe P. -/
def arrOn (P : List (ι → Bool)) (μ : (ι → Bool) → Int) : Arr ι := supp (P.map (fun x => (μ x, x)))

theorem mem_arrOn {P : List (ι → Bool)} {μ} {a : Int × (ι → Bool)} :
    a ∈ arrOn P μ ↔ a.2 ∈ P ∧ a.1 = μ a.2 ∧ a.1 ≠ 0 := by
  unfold arrOn
  rw [mem_supp]
  constructor
  · rintro ⟨h, z⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
    exact ⟨hx, rfl, z⟩
  · rintro ⟨h, e, z⟩
    exact ⟨List.mem_map.2 ⟨a.2, h, by rw [← e]⟩, z⟩

theorem arrOn_good {P : List (ι → Bool)} (H : Apt P) (μ) : Good (arrOn P μ) := by
  have h : (P.map (fun x => ((μ x, x) : Int × (ι → Bool)))).Pairwise (fun a b => ∃ i, a.2 i ≠ b.2 i) :=
    List.pairwise_map.2 H
  exact ⟨fun _ h => (mem_arrOn.1 h).2.2, h.filter _⟩

theorem dot_arrOn (P : List (ι → Bool)) (μ f) : dot (arrOn P μ) f = (P.map (fun x => μ x * f x)).sum := by
  unfold arrOn
  rw [dot_supp]; unfold dot; rw [List.map_map]; rfl

theorem sum_lin {α : Type} (a b : Int) (f g : α → Int) : ∀ P : List α,
    (P.map (fun x => a * f x + b * g x)).sum = a * (P.map f).sum + b * (P.map g).sum
  | [] => by simp
  | x :: P => by
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, sum_lin a b f g P,
        Int.mul_add, Int.mul_add]; omega

theorem arrOn_lin {k} {P : List (ι → Bool)} {μ ν} (a b : Int) (A : Ann k (arrOn P μ)) (B : Ann k (arrOn P ν)) :
    Ann k (arrOn P (fun x => a * μ x + b * ν x)) := by
  rw [ann_iff_dot] at A B ⊢
  intro S hS
  have p := A S hS
  have q := B S hS
  rw [dot_arrOn] at p q ⊢
  have e : (fun x => (a * μ x + b * ν x) * mon S x) = fun x => a * (μ x * mon S x) + b * (ν x * mon S x) := by
    funext x; rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc]
  rw [e, sum_lin, p, q]; simp

/-- **Circuit property in every ambient dimension.** Below the cap, any order-k array supported inside
the support of M is a multiple of M. -/
theorem support_circuit (k : Nat) (hk : 2 ≤ k) (P : List (ι → Bool)) (H : Apt P) (M ν : (ι → Bool) → Int)
    (AM : Ann k (arrOn P M)) (ne : arrOn P M ≠ []) (small : pos (arrOn P M) < cap k)
    (Aν : Ann k (arrOn P ν)) (sub : ∀ x ∈ P, ν x ≠ 0 → M x ≠ 0) :
    ∃ c β : Int, c ≠ 0 ∧ ∀ x ∈ P, c * ν x = β * M x := by
  obtain ⟨n, r, q, g, hr, F, R⟩ := listed_rigid (classify k hk _ (arrOn_good H M) ne AM small)
  have low := tw_low n k q _ Aν
  rw [hr] at low
  have cell : ∀ u, ∀ a ∈ fib n q u (arrOn P ν), (M a.2, a.2) ∈ fib n q u (arrOn P M) := by
    intro u a ha
    have m := mem_fib n q u _ a ha
    have mm := mem_arrOn.1 m.1
    have nz : M a.2 ≠ 0 := sub a.2 mm.1 (by rw [← mm.2.1]; exact mm.2.2)
    have own : (M a.2, a.2) ∈ arrOn P M := mem_arrOn.2 ⟨mm.1, rfl, nz⟩
    obtain ⟨v, hv⟩ := mem_own_fib n q _ _ own
    have mv := mem_fib n q v _ _ hv
    have e : v = u := cube_ext n v u (fun t ht => (mv.2 t ht).symm.trans (m.2 t ht))
    rw [← e]; exact hv
  obtain ⟨c, β, hc, prop⟩ := R _ low (fun u hu => by
    rcases F.1 u with ⟨_, e⟩ | ⟨z, _⟩
    · have en : fib n q u (arrOn P ν) = [] := nil_of _ (fun a ha => by
        have := cell u a ha
        rw [e] at this
        exact List.not_mem_nil this)
      unfold tw
      rw [en]; exact Int.mul_zero _
    · exact absurd hu z)
  refine ⟨c, β, hc, fun x hx => ?_⟩
  by_cases z : M x = 0
  · by_cases w : ν x = 0
    · rw [z, w, Int.mul_zero, Int.mul_zero]
    · exact absurd z (sub x hx w)
  · obtain ⟨u, hu⟩ := mem_own_fib n q _ _ (mem_arrOn.2 ⟨hx, rfl, z⟩ : (M x, x) ∈ arrOn P M)
    rcases F.1 u with ⟨_, e⟩ | ⟨_, y, e⟩
    · rw [e] at hu; exact absurd hu List.not_mem_nil
    · rw [e] at hu
      have e1 : (M x, x) = (chi n u * g u, y) := by
        rcases List.mem_cons.1 hu with h | h
        · exact h
        · exact absurd h List.not_mem_nil
      have hy : x = y := congrArg Prod.snd e1
      have hM : M x = chi n u * g u := congrArg Prod.fst e1
      have only : ∀ a ∈ fib n q u (arrOn P ν), a.2 = x := by
        intro a ha
        have := cell u a ha
        rw [e] at this
        rcases List.mem_cons.1 this with h | h
        · exact (congrArg Prod.snd h).trans hy.symm
        · exact absurd h List.not_mem_nil
      have sν : sm (fib n q u (arrOn P ν)) = ν x := by
        have Gf := good_fib n q u _ (arrOn_good H ν)
        have mf := mem_fib n q u (arrOn P ν)
        match h : fib n q u (arrOn P ν) with
        | [] =>
          by_cases w : ν x = 0
          · rw [w]; rfl
          · exfalso
            obtain ⟨v, hv⟩ := mem_own_fib n q _ _ (mem_arrOn.2 ⟨hx, rfl, w⟩ : (ν x, x) ∈ arrOn P ν)
            have mv := mem_fib n q v _ _ hv
            have mu := mem_fib n q u (arrOn P M) (M x, x) (by rw [e]; exact hu)
            have ev : v = u := cube_ext n v u (fun t ht => (mv.2 t ht).symm.trans (mu.2 t ht))
            rw [ev, h] at hv
            exact List.not_mem_nil hv
        | [a] =>
          have ha : a ∈ fib n q u (arrOn P ν) := by rw [h]; exact .head _
          have m := (mem_arrOn.1 (mf a ha).1).2.1
          rw [only a ha] at m
          rw [sm_cons, m]; exact Int.add_zero _
        | a :: b :: K =>
          exfalso
          rw [h] at Gf only
          obtain ⟨i, hi⟩ := (List.pairwise_cons.1 Gf.2).1 b (.head _)
          exact hi (by rw [only a (.head _), only b (.tail _ (.head _))])
      have p := prop u
      unfold tw at p
      rw [sν] at p
      rw [hM]
      rcases chi_sq n u with s | s <;> rw [s] at p ⊢
      · rw [Int.one_mul] at p ⊢; exact p
      · rw [Int.neg_mul, Int.one_mul, Int.mul_neg] at p
        rw [Int.neg_mul, Int.one_mul, Int.mul_neg]; omega

/-- Sign pattern required of a token with win set w: nonnegative on wins, nonpositive elsewhere. -/
def Compat (P : List (ι → Bool)) (w : (ι → Bool) → Bool) (μ : (ι → Bool) → Int) : Prop :=
  ∀ x ∈ P, (w x = true → 0 ≤ μ x) ∧ (w x = false → μ x ≤ 0)

theorem pos_le_wins {P : List (ι → Bool)} {w μ} (C : Compat P w μ) : pos (arrOn P μ) ≤ (P.filter w).length := by
  unfold arrOn
  rw [(pos_supp _).1]
  induction P with
  | nil => exact Nat.le_refl 0
  | cons x P ih =>
    have h := ih (fun y hy => C y (.tail _ hy))
    have c := C x (.head _)
    rw [List.map_cons, pos_cons]
    cases e : w x
    · rw [List.filter_cons_of_neg (by rw [e]; decide), ite_eq_right (by have := c.2 e; show ¬ 0 < μ x; omega), Nat.zero_add]
      exact h
    · rw [List.filter_cons_of_pos e, List.length_cons]
      split <;> omega

/-- **Theorem 3, one ray per token.** If a token wins fewer than C_k observations, any two nonzero
sign-compatible arrays of order k are positive multiples of each other. -/
theorem single_ray (k : Nat) (hk : 2 ≤ k) (P : List (ι → Bool)) (H : Apt P) (w : (ι → Bool) → Bool)
    (small : (P.filter w).length < cap k) (μ ν : (ι → Bool) → Int) (Cμ : Compat P w μ) (Cν : Compat P w ν)
    (Aμ : Ann k (arrOn P μ)) (Aν : Ann k (arrOn P ν)) (nμ : ∃ x ∈ P, μ x ≠ 0) (nν : ∃ x ∈ P, ν x ≠ 0) :
    ∃ a b : Int, 0 < a ∧ 0 < b ∧ ∀ x ∈ P, a * μ x = b * ν x := by
  let M : (ι → Bool) → Int := fun x => 1 * μ x + 1 * ν x
  have hM : ∀ x, M x = μ x + ν x := fun x => by show 1 * μ x + 1 * ν x = _; omega
  have AM : Ann k (arrOn P M) := arrOn_lin 1 1 Aμ Aν
  have same : ∀ x ∈ P, (0 ≤ μ x ∧ 0 ≤ ν x) ∨ (μ x ≤ 0 ∧ ν x ≤ 0) := by
    intro x hx
    cases e : w x
    · exact Or.inr ⟨(Cμ x hx).2 e, (Cν x hx).2 e⟩
    · exact Or.inl ⟨(Cμ x hx).1 e, (Cν x hx).1 e⟩
  have CM : Compat P w M := fun x hx => by
    rw [hM]
    have a := Cμ x hx
    have b := Cν x hx
    exact ⟨fun e => by have := a.1 e; have := b.1 e; omega, fun e => by have := a.2 e; have := b.2 e; omega⟩
  have sm : pos (arrOn P M) < cap k := Nat.lt_of_le_of_lt (pos_le_wins CM) small
  obtain ⟨x0, hx0, z0⟩ := nμ
  obtain ⟨y0, hy0, w0⟩ := nν
  have neM : arrOn P M ≠ [] := fun e => by
    have : (M x0, x0) ∈ arrOn P M := mem_arrOn.2 ⟨hx0, rfl, by
      show M x0 ≠ 0
      rw [hM]; rcases same x0 hx0 with h | h <;> omega⟩
    rw [e] at this; exact List.not_mem_nil this
  obtain ⟨c1, b1, h1, e1⟩ := support_circuit k hk P H M μ AM neM sm Aμ (fun x hx h => by
    rw [hM]; rcases same x hx with h | h <;> omega)
  obtain ⟨c2, b2, h2, e2⟩ := support_circuit k hk P H M ν AM neM sm Aν (fun x hx h => by
    rw [hM]; rcases same x hx with h | h <;> omega)
  -- the factors c·β are positive because no cancellation occurs in M
  have fac : ∀ c b m M : Int, c ≠ 0 → m ≠ 0 → c * m = b * M → (0 < m ∧ 0 < M ∨ m < 0 ∧ M < 0) → 0 < c * b := by
    intro c b m M hc hm e s
    have p : 0 < (c * b) * (m * M) := by
      have r : (c * b) * (m * M) = (c * m) * (b * M) := by
        rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm b m M]
      rw [r, ← e]
      exact mul_self_pos (fun z => by
        rcases Int.mul_eq_zero.1 z with z | z
        · exact hc z
        · exact hm z)
    have q : 0 < m * M := by
      rcases s with s | s
      · exact Int.mul_pos s.1 s.2
      · exact Int.mul_pos_of_neg_of_neg s.1 s.2
    exact Int.pos_of_mul_pos_left p q
  have f1 := fac c1 b1 _ _ h1 z0 (e1 x0 hx0) (by
    rw [hM]; rcases same x0 hx0 with h | h
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩)
  have f2 := fac c2 b2 _ _ h2 w0 (e2 y0 hy0) (by
    rw [hM]; rcases same y0 hy0 with h | h
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩)
  refine ⟨(c1 * c1) * (c2 * b2), (c2 * c2) * (c1 * b1), Int.mul_pos (mul_self_pos h1) f2,
    Int.mul_pos (mul_self_pos h2) f1, fun x hx => ?_⟩
  have p := e1 x hx
  have q := e2 x hx
  have l : (c1 * c1) * (c2 * b2) * μ x = (c1 * c2 * b2) * (c1 * μ x) := by
    simp only [Int.mul_comm, Int.mul_left_comm]
  have r : (c2 * c2) * (c1 * b1) * ν x = (c1 * c2 * b1) * (c2 * ν x) := by
    simp only [Int.mul_comm, Int.mul_left_comm]
  rw [l, r, p, q]
  simp only [Int.mul_assoc, Int.mul_left_comm]

/-! ### Corollary 2: small non-faces -/
/-- Pairwise different members of a list are no more numerous than the list. -/
theorem sub_length {α : Type} : ∀ (L D : List α), L.Pairwise (fun a b => a ≠ b) → (∀ a ∈ L, a ∈ D) →
    L.length ≤ D.length
  | [], _, _, _ => Nat.zero_le _
  | a :: L, D, pw, h => by
      obtain ⟨s, t, rfl⟩ := List.append_of_mem (h a (.head _))
      have p := List.pairwise_cons.1 pw
      have := sub_length L (s ++ t) p.2 (fun b hb => by
        rcases List.mem_append.1 (h b (.tail _ hb)) with m | m
        · exact List.mem_append.2 (Or.inl m)
        · rcases List.mem_cons.1 m with e | m
          · exact absurd e.symm (p.1 b hb)
          · exact List.mem_append.2 (Or.inr m))
      rw [List.length_append] at this
      rw [List.length_append, List.length_cons, List.length_cons]; omega

theorem points_apart {L : Arr ι} (G : Good L) (p : Int × (ι → Bool) → Bool) :
    ((L.filter p).map Prod.snd).Pairwise (fun a b => a ≠ b) :=
  List.pairwise_map.2 ((G.2.filter _).imp (fun ⟨i, h⟩ e => h (congrFun e i)))

/-- All positive atoms lie in Y. -/
def PosIn (Y : List (ι → Bool)) (L : Arr ι) : Prop := ∀ a ∈ L, 0 < a.1 → a.2 ∈ Y

theorem pos_le_of_in {Y : List (ι → Bool)} {L : Arr ι} (G : Good L) (h : PosIn Y L) : pos L ≤ Y.length := by
  have := sub_length ((L.filter (fun a => decide (0 < a.1))).map Prod.snd) Y (points_apart G _) (fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    have m := List.mem_filter.1 ha
    exact h a m.1 (of_decide_eq_true m.2))
  rwa [List.length_map] at this

theorem cap_ge (k : Nat) (hk : 2 ≤ k) : 2^k ≤ cap k ∧ cap k < 2 * 2^k := by
  unfold cap
  by_cases h : k < 4
  · rw [ite_eq_left h]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have := Nat.two_pow_pos j
    rw [Nat.add_sub_cancel, Nat.pow_add]; refine ⟨?_, ?_⟩ <;> omega
  · rw [ite_eq_right h]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    have := Nat.two_pow_pos j
    rw [Nat.add_sub_cancel, Nat.pow_add]; refine ⟨?_, ?_⟩ <;> omega

theorem neg_arr {k} {L : Arr ι} (G : Good L) (A : Ann k L) :
    Good (L.map (fun a => (-a.1, a.2))) ∧ Ann k (L.map (fun a => (-a.1, a.2))) ∧
    pos (L.map (fun a => (-a.1, a.2))) = negs L := by
  refine ⟨⟨fun a ha => ?_, List.pairwise_map.2 (G.2.imp (fun h => h))⟩, ?_, ?_⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    have := G.1 b hb
    show -b.1 ≠ 0; omega
  · rw [ann_iff_dot] at A ⊢
    intro S hS
    have e : ∀ L : Arr ι, dot (L.map (fun a => (-a.1, a.2))) (mon S) = - dot L (mon S) := by
      intro L
      induction L with
      | nil => rfl
      | cons a L ih => rw [List.map_cons, dot_cons, dot_cons, ih]; show -a.1 * mon S a.2 + _ = _; rw [Int.neg_mul]; omega
    rw [e, A S hS]; rfl
  · clear G A
    induction L with
    | nil => rfl
    | cons a L ih =>
      rw [List.map_cons, pos_cons, negs_cons, ih]
      show (if 0 < -a.1 then 1 else 0) + _ = _
      by_cases h : a.1 < 0
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem pos_negs_length {L : Arr ι} (G : Good L) : pos L + negs L = L.length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have h := G.1 a (.head _)
    have := ih ⟨fun x hx => G.1 x (.tail _ hx), (List.pairwise_cons.1 G.2).2⟩
    rw [pos_cons, negs_cons, List.length_cons]
    split <;> split <;> omega

/-- **Corollary 2, dual form.** Let |Y| < C_k. Some nonzero order-k array has all its positive points
in Y if and only if Y contains the positive points of a listed array. In that case the array also has a
point outside Y, so by weak duality no order-k function vanishes on Y and is positive elsewhere. -/
theorem small_nonface (k : Nat) (hk : 2 ≤ k) (Y : List (ι → Bool)) (small : Y.length < cap k) :
    ((∃ L : Arr ι, Good L ∧ L ≠ [] ∧ Ann k L ∧ PosIn Y L) ↔
      ∃ L : Arr ι, Good L ∧ L ≠ [] ∧ Listed k L ∧ PosIn Y L) ∧
    ∀ L : Arr ι, Good L → L ≠ [] → Ann k L → PosIn Y L → ¬ ∀ a ∈ L, a.2 ∈ Y := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨L, G, ne, A, h⟩
    exact ⟨L, G, ne, classify k hk L G ne A (Nat.lt_of_le_of_lt (pos_le_of_in G h) small), h⟩
  · rintro ⟨L, G, ne, R, h⟩
    exact ⟨L, G, ne, listed_ann R, h⟩
  · intro L G ne A _ all
    have a := one_sided k L G ne A
    have N := neg_arr G A
    have b := one_sided k _ N.1 (fun e => ne (List.map_eq_nil_iff.1 e)) N.2.1
    rw [N.2.2] at b
    have l := pos_negs_length G
    have m := sub_length (L.map Prod.snd) Y (List.pairwise_map.2 (G.2.imp (fun ⟨i, h⟩ e => h (congrFun e i))))
      (fun x hx => by obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; exact all a ha)
    rw [List.length_map] at m
    have := (cap_ge k hk).2
    omega

/-! ### Scores as polynomials, and weak duality -/
/-- A polynomial: a list of coefficients with the coordinates of their monomials. -/
abbrev Poly (ι : Type) := List (Int × List ι)
def ev (p : Poly ι) (x : ι → Bool) : Int := (p.map (fun m => m.1 * mon m.2 x)).sum
/-- Interaction order at most k: every monomial uses at most k coordinates. -/
def Order (k : Nat) (p : Poly ι) : Prop := ∀ m ∈ p, m.2.length ≤ k

theorem dot_add (L : Arr ι) (f g) : dot L (fun x => f x + g x) = dot L f + dot L g := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [dot_cons, dot_cons, dot_cons, ih, Int.mul_add]; omega

theorem dot_scale (L : Arr ι) (c : Int) (f) : dot L (fun x => c * f x) = c * dot L f := by
  induction L with
  | nil => exact (Int.mul_zero c).symm
  | cons a L ih => rw [dot_cons, dot_cons, ih, Int.mul_add, Int.mul_left_comm]

theorem dot_poly {k} {L : Arr ι} (A : Ann k L) : ∀ p : Poly ι, Order k p → dot L (ev p) = 0
  | [], _ => by
      show dot L (fun _ => 0) = 0
      have := dot_scale L 0 (fun _ => 0)
      simpa using this
  | m :: p, h => by
      have e : ev (m :: p) = fun x => m.1 * mon m.2 x + ev p x := by
        funext x; unfold ev; rw [List.map_cons, List.sum_cons]
      rw [e, dot_add, dot_scale, (ann_iff_dot k L).1 A m.2 (h m (.head _)), dot_poly A p (fun a ha => h a (.tail _ ha))]
      simp

/-- Easy direction of the face criterion: a supporting order-k function excludes the listed arrays. -/
theorem face_no_array {k} {Y : List (ι → Bool)} {L : Arr ι} (p : Poly ι) (hp : Order k p)
    (on : ∀ x ∈ Y, ev p x = 0) (off : ∀ x, x ∉ Y → 0 < ev p x) (G : Good L) (A : Ann k L) (h : PosIn Y L) :
    ∀ a ∈ L, ¬ a.2 ∉ Y := by
  have z := dot_poly A p hp
  have nn : ∀ a ∈ L, a.1 * ev p a.2 ≤ 0 := by
    intro a ha
    by_cases s : 0 < a.1
    · rw [on _ (h a ha s), Int.mul_zero]; exact Int.le_refl 0
    · have ap : ¬ ev p a.2 < 0 := fun lt => by
        have n1 : a.2 ∉ Y := fun m => by have := on _ m; omega
        have := off _ n1; omega
      exact Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
  have all : ∀ M : Arr ι, (∀ a ∈ M, a.1 * ev p a.2 ≤ 0) → dot M (ev p) ≤ 0 ∧ (dot M (ev p) = 0 → ∀ a ∈ M, a.1 * ev p a.2 = 0) := by
    intro M
    induction M with
    | nil => intro _; exact ⟨Int.le_refl 0, fun _ a ha => absurd ha List.not_mem_nil⟩
    | cons b M ih =>
      intro hM
      have i := ih (fun a ha => hM a (.tail _ ha))
      have hb := hM b (.head _)
      rw [dot_cons]
      refine ⟨by omega, fun e a ha => ?_⟩
      rcases List.mem_cons.1 ha with r | r
      · rw [r]; omega
      · exact i.2 (by omega) a r
  intro a ha out
  have e := (all L nn).2 z a ha
  rcases Int.mul_eq_zero.1 e with e | e
  · exact G.1 a ha e
  · have := off _ out; omega
end Rays

/-! ### Categorical coordinates -/
section Categorical
variable {F A : Type} [DecidableEq A]

/-- Encode a point of a product of alphabets by its level indicators. -/
def enc (x : F → A) : F × A → Bool := fun c => decide (x c.1 = c.2)

/-- Signed array on a categorical product. -/
abbrev CArr (F A : Type) := List (Int × (F → A))

/-- Order k on a categorical product: every cylinder fixing at most k factors has total weight zero.
These cylinder indicators span the functions of at most k factors. -/
def CAnn (k : Nat) (L : CArr F A) : Prop :=
  ∀ S : List (F × A), S.length ≤ k → ((L.filter (fun a => S.all (fun c => decide (a.2 c.1 = c.2)))).map Prod.fst).sum = 0

def encArr (L : CArr F A) : Arr (F × A) := L.map (fun a => (a.1, enc a.2))

theorem mon_enc : ∀ (S : List (F × A)) (x : F → A),
    mon S (enc x) = if S.all (fun c => decide (x c.1 = c.2)) then 1 else 0
  | [], _ => rfl
  | c :: S, x => by
      show (if decide (x c.1 = c.2) = true then 1 else 0) * mon S (enc x) = _
      rw [mon_enc S x, List.all_cons]
      cases decide (x c.1 = c.2) <;> cases S.all (fun c => decide (x c.1 = c.2)) <;> rfl

theorem dot_enc (S : List (F × A)) : ∀ L : CArr F A, dot (encArr L) (mon S)
    = ((L.filter (fun a => S.all (fun c => decide (a.2 c.1 = c.2)))).map Prod.fst).sum
  | [] => rfl
  | a :: L => by
      show dot ((a.1, enc a.2) :: encArr L) (mon S) = _
      rw [dot_cons, dot_enc S L, mon_enc]
      cases e : S.all (fun c => decide (a.2 c.1 = c.2))
      · rw [List.filter_cons_of_neg (by rw [e]; decide)]
        show a.1 * 0 + _ = _
        rw [Int.mul_zero, Int.zero_add]
      · rw [List.filter_cons_of_pos (p := fun a : Int × (F → A) => S.all (fun c => decide (a.2 c.1 = c.2))) e,
          List.map_cons, List.sum_cons]
        show a.1 * 1 + _ = _
        rw [Int.mul_one]

theorem cann_iff (k) (L : CArr F A) : CAnn k L ↔ Ann k (encArr L) := by
  rw [ann_iff_dot]
  exact ⟨fun h S hS => by rw [dot_enc]; exact h S hS, fun h S hS => by rw [← dot_enc]; exact h S hS⟩

def CGood (L : CArr F A) : Prop := (∀ a ∈ L, a.1 ≠ 0) ∧ L.Pairwise (fun a b => ∃ i, a.2 i ≠ b.2 i)
def cpos (L : CArr F A) : Nat := (L.filter (fun a => decide (0 < a.1))).length

theorem enc_good {L : CArr F A} (G : CGood L) : Good (encArr L) := by
  refine ⟨fun a ha => ?_, List.pairwise_map.2 (G.2.imp ?_)⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact G.1 b hb
  · rintro a b ⟨i, h⟩
    refine ⟨(i, a.2 i), ?_⟩
    show decide (a.2 i = a.2 i) ≠ decide (b.2 i = a.2 i)
    rw [decide_eq_true rfl, decide_eq_false (fun e => h e.symm)]; decide

theorem enc_pos : ∀ L : CArr F A, pos (encArr L) = cpos L
  | [] => rfl
  | a :: L => by
      show pos ((a.1, enc a.2) :: encArr L) = _
      rw [pos_cons, enc_pos L]
      unfold cpos
      by_cases h : 0 < a.1
      · rw [ite_eq_left h, List.filter_cons_of_pos (p := fun a : Int × (F → A) => decide (0 < a.1)) (decide_eq_true h),
          List.length_cons]; omega
      · rw [ite_eq_right h, List.filter_cons_of_neg (by intro z; exact h (of_decide_eq_true z))]; omega

/-- **Categorical form of Theorem 1.** The classification holds for arrays on any product of
alphabets, applied to the level indicators. -/
theorem categorical (k : Nat) (hk : 2 ≤ k) (L : CArr F A) (G : CGood L) (ne : L ≠ []) (O : CAnn k L)
    (small : cpos L < cap k) : Listed k (encArr L) :=
  classify k hk _ (enc_good G) (fun e => ne (List.map_eq_nil_iff.1 e)) ((cann_iff k L).1 O) (by rw [enc_pos]; exact small)

/-- Below the cap a factor never takes three different levels on the support. -/
theorem two_levels (k : Nat) (hk : 2 ≤ k) (L : CArr F A) (G : CGood L) (O : CAnn k L) (small : cpos L < cap k)
    (i : F) {a b c} (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L) :
    a.2 i = b.2 i ∨ a.2 i = c.2 i ∨ b.2 i = c.2 i := by
  by_cases e1 : a.2 i = b.2 i
  · exact Or.inl e1
  by_cases e2 : a.2 i = c.2 i
  · exact Or.inr (Or.inl e2)
  by_cases e3 : b.2 i = c.2 i
  · exact Or.inr (Or.inr e3)
  exfalso
  have E := enc_good G
  have An := (cann_iff k L).1 O
  have nz : ∀ x ∈ L, side (i, x.2 i) true (encArr L) ≠ [] := fun x hx e => by
    have m : ((x.1, enc x.2) : Int × (F × A → Bool)) ∈ side (i, x.2 i) true (encArr L) :=
      mem_side.2 ⟨List.mem_map.2 ⟨x, hx, rfl⟩, decide_eq_true rfl⟩
    rw [e] at m; exact List.not_mem_nil m
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have low : ∀ x ∈ L, 2^j ≤ pos (side (i, x.2 i) true (encArr L)) := fun x hx =>
    one_sided j _ (good_side _ _ E) (nz x hx) (An.2 _ true)
  have disj : ∀ M : Arr (F × A), (∀ m ∈ M, ∃ x : F → A, m.2 = enc x) →
      pos (side (i, a.2 i) true M) + pos (side (i, b.2 i) true M) + pos (side (i, c.2 i) true M) ≤ pos M := by
    intro M
    induction M with
    | nil => intro _; exact Nat.le_refl 0
    | cons m M ih =>
      intro hM
      have h := ih (fun x hx => hM x (.tail _ hx))
      obtain ⟨x, hx⟩ := hM m (.head _)
      have val : ∀ l, m.2 (i, l) = true ↔ x i = l := fun l => by
        rw [hx]; exact ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩
      rw [side_cons, side_cons, side_cons, pos_cons]
      by_cases p : m.2 (i, a.2 i) = true
      · have xa := (val _).1 p
        rw [ite_eq_left p, ite_eq_right (fun q => e1 (xa.symm.trans ((val _).1 q))),
          ite_eq_right (fun q => e2 (xa.symm.trans ((val _).1 q))), pos_cons]; omega
      · rw [ite_eq_right p]
        by_cases p2 : m.2 (i, b.2 i) = true
        · have xb := (val _).1 p2
          rw [ite_eq_left p2, ite_eq_right (fun q => e3 (xb.symm.trans ((val _).1 q))), pos_cons]; omega
        · rw [ite_eq_right p2]
          by_cases p3 : m.2 (i, c.2 i) = true
          · rw [ite_eq_left p3, pos_cons]; omega
          · rw [ite_eq_right p3]; omega
  have t := disj (encArr L) (fun m hm => by obtain ⟨x, _, rfl⟩ := List.mem_map.1 hm; exact ⟨x.2, rfl⟩)
  have la := low a ha
  have lb := low b hb
  have lc := low c hc
  rw [enc_pos] at t
  have cp : cap (j+1) < 3 * 2^j := by
    unfold cap
    by_cases h : j + 1 < 4
    · rw [ite_eq_left h]
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have := Nat.two_pow_pos i
      rw [show i + 1 + 1 - 2 = i by omega, Nat.pow_succ]; omega
    · rw [ite_eq_right h]
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
      have := Nat.two_pow_pos i
      rw [show i + 2 + 1 - 3 = i by omega, Nat.pow_add]; omega
  omega
end Categorical
end I2
