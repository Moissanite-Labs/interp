import TopIdObstructions.Circuits
/-
Arrays given by a function on the whole cube. They realise the three circuits, the endpoint
11·2^(k-3) for every k ≥ 4, and the small-order counterexamples to uniqueness.
-/
namespace I2

/-- A cube corner as a point with coordinates in Nat, false beyond n. -/
def pt (n : Nat) (u : Cube n) : Nat → Bool := fun t => co n t u

def allc : (n : Nat) → List (Cube n)
  | 0 => [()]
  | n+1 => (allc n).map (fun u => (false, u)) ++ (allc n).map (fun u => (true, u))

theorem mem_allc : ∀ n (u : Cube n), u ∈ allc n
  | 0, () => .head _
  | n+1, (false, u) => List.mem_append.2 (Or.inl (List.mem_map.2 ⟨u, mem_allc n u, rfl⟩))
  | n+1, (true, u) => List.mem_append.2 (Or.inr (List.mem_map.2 ⟨u, mem_allc n u, rfl⟩))

theorem allc_length : ∀ n, (allc n).length = 2^n
  | 0 => rfl
  | n+1 => by
      show ((allc n).map _ ++ (allc n).map _).length = _
      rw [List.length_append, List.length_map, List.length_map, allc_length n, Nat.pow_succ]; omega

theorem allc_apart : ∀ n, (allc n).Pairwise (fun u v => ∃ t, t < n ∧ co n t u ≠ co n t v)
  | 0 => List.pairwise_singleton _ _
  | n+1 => by
      have h := allc_apart n
      refine List.pairwise_append.2 ⟨List.pairwise_map.2 (h.imp ?_), List.pairwise_map.2 (h.imp ?_), ?_⟩
      · rintro u v ⟨t, ht, e⟩; exact ⟨t+1, Nat.succ_lt_succ ht, e⟩
      · rintro u v ⟨t, ht, e⟩; exact ⟨t+1, Nat.succ_lt_succ ht, e⟩
      · intro a ha b hb
        obtain ⟨u, _, rfl⟩ := List.mem_map.1 ha
        obtain ⟨v, _, rfl⟩ := List.mem_map.1 hb
        exact ⟨0, Nat.succ_pos n, by show false ≠ true; decide⟩

/-- Discard zero weights. -/
def supp {ι : Type} (L : Arr ι) : Arr ι := L.filter (fun a => decide (a.1 ≠ 0))

theorem supp_cons {ι : Type} (a) (L : Arr ι) : supp (a :: L) = if a.1 = 0 then supp L else a :: supp L := by
  unfold supp
  by_cases h : a.1 = 0
  · rw [ite_eq_left h, List.filter_cons_of_neg (by intro z; exact of_decide_eq_true z h)]
  · rw [ite_eq_right h, List.filter_cons_of_pos (p := fun a : Int × (ι → Bool) => decide (a.1 ≠ 0)) (decide_eq_true h)]

theorem mem_supp {ι : Type} {L : Arr ι} {a} : a ∈ supp L ↔ a ∈ L ∧ a.1 ≠ 0 := by
  unfold supp; rw [List.mem_filter]
  exact ⟨fun h => ⟨h.1, of_decide_eq_true h.2⟩, fun h => ⟨h.1, decide_eq_true h.2⟩⟩

theorem dot_supp {ι : Type} (f) : ∀ L : Arr ι, dot (supp L) f = dot L f
  | [] => rfl
  | a :: L => by
      rw [supp_cons, dot_cons, ← dot_supp f L]
      by_cases h : a.1 = 0
      · rw [ite_eq_left h, h, Int.zero_mul, Int.zero_add]
      · rw [ite_eq_right h, dot_cons]

theorem pos_supp {ι : Type} : ∀ L : Arr ι, pos (supp L) = pos L ∧ negs (supp L) = negs L
  | [] => ⟨rfl, rfl⟩
  | a :: L => by
      have h := pos_supp L
      rw [supp_cons, pos_cons, negs_cons]
      by_cases z : a.1 = 0
      · rw [ite_eq_left z, h.1, h.2, ite_eq_right (by omega), ite_eq_right (by omega)]
        exact ⟨(Nat.zero_add _).symm, (Nat.zero_add _).symm⟩
      · rw [ite_eq_right z, pos_cons, negs_cons, h.1, h.2]; exact ⟨rfl, rfl⟩

theorem ann_supp {ι : Type} (k) (L : Arr ι) : Ann k (supp L) ↔ Ann k L := by
  rw [ann_iff_dot, ann_iff_dot]
  exact ⟨fun h S hS => by rw [← dot_supp]; exact h S hS, fun h S hS => by rw [dot_supp]; exact h S hS⟩

/-- The array χ·g on the n-cube, zero entries removed. -/
def cubeArr (n : Nat) (g : Cube n → Int) : Arr Nat :=
  supp ((allc n).map (fun u => (chi n u * g u, pt n u)))

theorem cube_dot : ∀ n (h : Cube n → Int) (F : (Nat → Bool) → Int) (e : Cube n → Nat → Bool),
    dot ((allc n).map (fun u => (chi n u * h u, e u))) F = alt n (fun u => h u * F (e u))
  | 0, h, F, e => by
      show 1 * h () * F (e ()) + 0 = h () * F (e ())
      rw [Int.one_mul, Int.add_zero]
  | n+1, h, F, e => by
      show dot (((allc n).map _ ++ (allc n).map _).map _) F = _
      rw [List.map_append, List.map_map, List.map_map, dot_append]
      have a := cube_dot n (fun u => h (false, u)) F (fun u => e (false, u))
      have b := cube_dot n (fun u => - h (true, u)) F (fun u => e (true, u))
      have e1 : (fun u => (chi (n+1) (u : Cube (n+1)) * h u, e u)) ∘ (fun u => (true, u))
          = fun u => (chi n u * - h (true, u), e (true, u)) := by
        funext u
        show (- chi n u * h (true, u), _) = _
        rw [Int.neg_mul, Int.mul_neg]
      rw [e1, b]
      show dot ((allc n).map (fun u => (chi n u * h (false, u), e (false, u)))) F + _ = _
      rw [a, alt_congr n (fun u => - h (true, u) * F (e (true, u))) (fun u => - (h (true, u) * F (e (true, u))))
        (fun u => Int.neg_mul _ _), alt_neg]
      rfl

theorem cube_mon (n r) (g : Cube n → Int) (H : Low n r g) : ∀ S : List Nat,
    Low n (r + S.length) (fun u => g u * mon S (pt n u))
  | [] => low_congr n r _ _ (fun u => (Int.mul_one _).symm) H
  | i :: S => by
      refine low_congr n _ _ _ (fun u => ?_) (low_aff_mul n _ (lit n i true) _ (low_lit n i true) (cube_mon n r g H S))
      show (if co n i u = true then 1 else 0) * (g u * mon S (pt n u))
        = g u * ((if co n i u = true then 1 else 0) * mon S (pt n u))
      rw [Int.mul_left_comm]

theorem cubeArr_ann (n r k) (g : Cube n → Int) (H : Low n r g) (hr : r + k ≤ n) : Ann k (cubeArr n g) := by
  unfold cubeArr
  rw [ann_supp, ann_iff_dot]
  intro S hS
  rw [cube_dot]
  have L := cube_mon n r g H S
  obtain ⟨i, hi⟩ : ∃ i, n = r + S.length + i := ⟨n - (r + S.length), by omega⟩
  have := low_up L i
  rw [← hi] at this
  exact alt_low n _ this

theorem cubeArr_good (n) (g : Cube n → Int) : Good (cubeArr n g) := by
  refine ⟨fun a h => (mem_supp.1 h).2, ?_⟩
  unfold cubeArr supp
  exact (List.pairwise_map.2 ((allc_apart n).imp (fun ⟨t, _, h⟩ => ⟨t, h⟩))).filter _

theorem mem_cubeArr (n) (g : Cube n → Int) (u) (h : g u ≠ 0) : (chi n u * g u, pt n u) ∈ cubeArr n g := by
  refine mem_supp.2 ⟨List.mem_map.2 ⟨u, mem_allc n u, rfl⟩, ?_⟩
  show chi n u * g u ≠ 0
  rcases chi_sq n u with s | s <;> rw [s] <;> omega

theorem count_map : ∀ n (h : Cube n → Int) (e : Cube n → Nat → Bool),
    pos ((allc n).map (fun u => (h u, e u))) = tot n (fun u => ind (h u)) ∧
    negs ((allc n).map (fun u => (h u, e u))) = tot n (fun u => ind (- h u))
  | 0, h, e => by
      show pos [(h (), e ())] = ind (h ()) ∧ negs [(h (), e ())] = ind (- h ())
      rw [pos_cons, negs_cons]
      constructor
      · rfl
      · show (if h () < 0 then 1 else 0) + 0 = if 0 < - h () then 1 else 0
        split <;> split <;> omega
  | n+1, h, e => by
      have a := count_map n (fun u => h (false, u)) (fun u => e (false, u))
      have b := count_map n (fun u => h (true, u)) (fun u => e (true, u))
      have pa : ∀ L M : Arr Nat, pos (L ++ M) = pos L + pos M := pos_append
      have na : ∀ L M : Arr Nat, negs (L ++ M) = negs L + negs M := by
        intro L M; unfold negs; rw [List.filter_append, List.length_append]
      show pos (((allc n).map _ ++ (allc n).map _).map _) = _ ∧ negs (((allc n).map _ ++ (allc n).map _).map _) = _
      rw [List.map_append, List.map_map, List.map_map, pa, na]
      exact ⟨congr (congrArg _ a.1) b.1, congr (congrArg _ a.2) b.2⟩

theorem cubeArr_counts (n) (g : Cube n → Int) :
    pos (cubeArr n g) = V n g ∧ negs (cubeArr n g) = V n (fun u => - g u) := by
  unfold cubeArr
  rw [(pos_supp _).1, (pos_supp _).2, (count_map n (fun u => chi n u * g u) (pt n)).1,
    (count_map n (fun u => chi n u * g u) (pt n)).2, v_tot, v_tot]
  refine ⟨rfl, ?_⟩
  congr 1; funext u; rw [Int.mul_neg]

/-! ### Exact sizes for forms x1 + ... + xa - t with inactive bits -/
/-- Coefficients: a ones followed by z zeros. -/
def layer (a z : Nat) (t : Int) : Cube (a+z) → Int := af (a+z) (List.replicate a 1 ++ List.replicate z 0) (-t)

theorem layer_low (a z t) : Low (a+z) 2 (layer a z t) := by
  unfold layer
  generalize List.replicate a (1 : Int) ++ List.replicate z 0 = as
  generalize -t = b
  generalize a + z = n
  induction n generalizing as b with
  | zero => exact trivial
  | succ n ih =>
    refine ⟨ih as.tail (b + 0), ?_⟩
    refine low_congr n 1 _ _ (fun u => ?_) (low_fun_const n (as.headD 0))
    show as.headD 0 = af n as.tail (b + as.headD 0) u - af n as.tail (b + 0) u
    rw [af_shift, af_shift]; omega

theorem layer_counts (a z : Nat) (t : Int) :
    V (a+(z+1)) (layer a (z+1) t) = 2^z * NZ (-t) (List.replicate a 1) ∧
    V (a+(z+1)) (fun u => - layer a (z+1) t u) = 2^z * NZ (-t) (List.replicate a 1) := by
  have l : (List.replicate a (1 : Int) ++ List.replicate (z+1) 0).length = a + (z+1) := by
    rw [List.length_append, List.length_replicate, List.length_replicate]
  have p : (List.replicate a (1 : Int) ++ List.replicate (z+1) 0).Perm
      (0 :: (List.replicate z 0 ++ List.replicate a 1)) := by
    rw [List.replicate_succ]
    exact List.perm_middle.trans (List.perm_append_comm.cons 0)
  have h := v_af _ _ (-t) l
  unfold layer
  rw [h.1, h.2, VL_perm p, VL_perm p, VL_zero, VL_zero, NZ_zeros]
  exact ⟨rfl, rfl⟩

/-- **Sharpness of the second gap.** For every k = j+4 the array χ(x)(x1 + ... + x5 - 2) on k+2 bits has
order k and exactly 11·2^(k-3) positive and as many negative atoms. -/
theorem endpoint (j : Nat) :
    Good (cubeArr (5+(j+1)) (layer 5 (j+1) 2)) ∧ Ann (j+4) (cubeArr (5+(j+1)) (layer 5 (j+1) 2)) ∧
    pos (cubeArr (5+(j+1)) (layer 5 (j+1) 2)) = 11 * 2^(j+1) ∧
    negs (cubeArr (5+(j+1)) (layer 5 (j+1) 2)) = 11 * 2^(j+1) := by
  have c := cubeArr_counts _ (layer 5 (j+1) 2)
  have e : NZ (-2) (List.replicate 5 1) = 22 := by decide
  have m := layer_counts 5 j 2
  rw [e] at m
  refine ⟨cubeArr_good _ _, cubeArr_ann _ 2 _ _ (layer_low 5 (j+1) 2) (by omega), ?_, ?_⟩
  · rw [c.1, m.1, Nat.pow_succ]; omega
  · rw [c.2, m.2, Nat.pow_succ]; omega

/-- The three listed arrays exist at every order, with the sizes named in the classification. -/
theorem circuits_exist (j : Nat) :
    (Ann (j+4) (cubeArr (j+5) (fun _ => 1)) ∧ pos (cubeArr (j+5) (fun _ => 1)) = 2^(j+4)) ∧
    (Ann (j+4) (cubeArr (3+(j+2+1)) (layer 3 (j+2+1) 1)) ∧ pos (cubeArr (3+(j+2+1)) (layer 3 (j+2+1) 1)) = 5 * 2^(j+2)) ∧
    (Ann (j+4) (cubeArr (4+(j+1+1)) (layer 4 (j+1+1) 2)) ∧ pos (cubeArr (4+(j+1+1)) (layer 4 (j+1+1) 2)) = 5 * 2^(j+2)) := by
  have e1 : NZ (-1) (List.replicate 3 1) = 5 := by decide
  have e2 : NZ (-2) (List.replicate 4 1) = 10 := by decide
  refine ⟨⟨cubeArr_ann _ 1 _ _ (low_fun_const _ 1) (by omega), ?_⟩,
    ⟨cubeArr_ann _ 2 _ _ (layer_low _ _ _) (by omega), ?_⟩, ⟨cubeArr_ann _ 2 _ _ (layer_low _ _ _) (by omega), ?_⟩⟩
  · rw [(cubeArr_counts _ _).1]
    have a := v_units j 1 4 (fun _ => 1) rfl (low_fun_const _ 1) (cz _) (by decide)
    have b := v_units j 1 4 (fun _ => - 1) rfl (low_fun_const _ (-1)) (cz _) (by decide)
    have t := V_both_le (j+5) (fun _ => 1)
    rw [Nat.pow_add] at t ⊢
    omega
  · rw [(cubeArr_counts _ _).1, (layer_counts 3 (j+2) 1).1, e1, Nat.mul_comm]
  · rw [(cubeArr_counts _ _).1, (layer_counts 4 (j+1) 2).1, e2, Nat.pow_succ 2 (j+1)]; omega

/-! ### Two rays with the same positive corners -/
/-- Weights |x| - t on all n bits. -/
def full (n : Nat) (t : Int) : Cube n → Int := layer n 0 t

theorem af_ones_mod : ∀ n (u : Cube n), ∃ h : Nat, (∀ t, af n (List.replicate n 1) (-t) u = h - t) ∧
    chi n u = (if h % 2 = 0 then 1 else -1)
  | 0, _ => ⟨0, fun t => (Int.zero_sub t).symm, rfl⟩
  | n+1, (false, u) => by
      obtain ⟨h, e, c⟩ := af_ones_mod n u
      refine ⟨h, fun t => ?_, c⟩
      show af n (List.replicate n 1) (-t + 0) u = _
      rw [Int.add_zero]; exact e t
  | n+1, (true, u) => by
      obtain ⟨h, e, c⟩ := af_ones_mod n u
      refine ⟨h+1, fun t => ?_, ?_⟩
      · show af n (List.replicate n 1) (-t + 1) u = _
        rw [af_shift, e]; omega
      · show - chi n u = _
        rw [c]; split <;> split <;> omega

theorem full_eq (n t u) : full n t u = af n (List.replicate n 1) (-t) u := by
  unfold full layer
  rw [show List.replicate 0 (0 : Int) = [] from rfl, List.append_nil]; rfl

/-- χ(x)(|x| - 2) and χ(x)(|x| - 3) are positive at the same corners, in every dimension. -/
theorem shared_positive (n) (u : Cube n) :
    0 < chi n u * full n 2 u ↔ 0 < chi n u * full n 3 u := by
  obtain ⟨h, e, c⟩ := af_ones_mod n u
  rw [full_eq, full_eq, e, e, c]
  split
  · rw [Int.one_mul, Int.one_mul]; constructor <;> intro h <;> omega
  · rw [Int.neg_mul, Int.neg_mul, Int.one_mul, Int.one_mul]; constructor <;> intro h <;> omega

/-- **Non-uniqueness at the caps.** On k+2 bits both arrays have order k and they are not
proportional. For k = 2, 3, 4 they share 5, 10 and 22 positive corners. -/
theorem shared_rays (k : Nat) :
    Ann k (cubeArr (k+2) (full (k+2) 2)) ∧ Ann k (cubeArr (k+2) (full (k+2) 3)) ∧
    (∃ u, full (k+2) 2 u = 0 ∧ full (k+2) 3 u ≠ 0) := by
  refine ⟨cubeArr_ann _ 2 _ _ (layer_low (k+2) 0 2) (by omega),
    cubeArr_ann _ 2 _ _ (layer_low (k+2) 0 3) (by omega), (true, true, cz k), ?_⟩
  have z : ∀ n b, af n (List.replicate n 1) b (cz n) = b := by
    intro n
    induction n with
    | zero => intro b; rfl
    | succ n ih =>
      intro b
      show af n (List.replicate n 1) (b + 0) (cz n) = b
      rw [ih, Int.add_zero]
  rw [full_eq, full_eq]
  constructor
  · show af k (List.replicate k 1) (-2 + 1 + 1) (cz k) = 0
    rw [z]; decide
  · show af k (List.replicate k 1) (-3 + 1 + 1) (cz k) ≠ 0
    rw [z]; decide

theorem shared_sizes :
    (pos (cubeArr 4 (full 4 2)) = 5 ∧ pos (cubeArr 4 (full 4 3)) = 5) ∧
    (pos (cubeArr 5 (full 5 2)) = 10 ∧ pos (cubeArr 5 (full 5 3)) = 10) ∧
    (pos (cubeArr 6 (full 6 2)) = 22 ∧ pos (cubeArr 6 (full 6 3)) = 22) := by
  have h : ∀ n t, pos (cubeArr n (full n t)) = VL false (-t) (List.replicate n 1) := by
    intro n t
    rw [(cubeArr_counts _ _).1, v_congr n _ _ (full_eq n t),
      (v_af n (List.replicate n 1) (-t) List.length_replicate).1]
  rw [h, h, h, h, h, h]
  decide

/-! ### Order one: uniqueness already fails with two positive atoms -/
def one_a : Arr Nat := [(2, bits 0), (1, bits 7), (-1, bits 1), (-1, bits 2), (-1, bits 4)]
def one_b : Arr Nat := [(1, bits 0), (1, bits 7), (-1, bits 1), (-1, bits 6)]

theorem order_one_break :
    Ann 1 one_a ∧ Ann 1 one_b ∧ pos one_a = 2 ∧ pos one_b = 2 ∧
    (∀ x, (∃ w, 0 < w ∧ (w, x) ∈ one_a) ↔ (∃ w, 0 < w ∧ (w, x) ∈ one_b)) ∧
    (∃ a ∈ one_a, a.1 ≠ 0 ∧ ∀ b ∈ one_b, ∃ i, a.2 i ≠ b.2 i) := by
  have hi : ∀ n, n < 8 → ∀ i, 3 ≤ i → bits n i = false := fun n hn i h =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) h : 2^3 ≤ 2^i))
  have small : ∀ L : Arr Nat, (∀ a ∈ L, ∃ n, n < 8 ∧ a.2 = bits n) → sm L = 0 →
      (∀ i, i < 3 → ∀ b, sm (side i b L) = 0) → Ann 1 L := by
    intro L hL z s
    refine ⟨z, fun i b => ?_⟩
    by_cases h : i < 3
    · exact s i h b
    · have e := side_all (fun a ha => by
        obtain ⟨n, hn, e⟩ := hL a ha
        rw [e]; exact hi n hn i (by omega))
      cases b
      · show sm _ = 0; rw [e.1]; exact z
      · show sm _ = 0; rw [e.2]; rfl
  refine ⟨small one_a ?_ (by decide) (by decide), small one_b ?_ (by decide) (by decide), by decide, by decide, ?_, ?_⟩
  · intro a ha
    simp only [one_a, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨7, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩
    · exact ⟨4, by decide, rfl⟩
  · intro a ha
    simp only [one_b, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨7, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨6, by decide, rfl⟩
  · intro x
    simp only [one_a, one_b, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    constructor
    · rintro ⟨w, hw, h | h | h | h | h⟩
      · exact ⟨1, by decide, Or.inl ⟨rfl, h.2⟩⟩
      · exact ⟨1, by decide, Or.inr (Or.inl ⟨rfl, h.2⟩)⟩
      all_goals exact absurd hw (by rw [h.1]; decide)
    · rintro ⟨w, hw, h | h | h | h⟩
      · exact ⟨2, by decide, Or.inl ⟨rfl, h.2⟩⟩
      · exact ⟨1, by decide, Or.inr (Or.inl ⟨rfl, h.2⟩)⟩
      all_goals exact absurd hw (by rw [h.1]; decide)
  · refine ⟨(-1, bits 2), by simp [one_a], by decide, ?_⟩
    intro b hb
    simp only [one_b, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩

end I2
