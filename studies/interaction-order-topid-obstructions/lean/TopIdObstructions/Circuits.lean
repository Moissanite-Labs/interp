import TopIdObstructions.SecondGap
/-
Converse of the classification, exact sizes, one-dimensional null spaces (the circuit property) for
the three listed arrays and for the endpoint x1 + ... + x5 - 2, and the small-order counterexamples.
-/
namespace I2

/-! ### Pairing an array with a function -/
section Pairing
variable {ι : Type}

/-- Σ weight · f(point). -/
def dot (L : Arr ι) (f : (ι → Bool) → Int) : Int := (L.map (fun a => a.1 * f a.2)).sum

/-- The monomial ∏_{i∈S} x_i. -/
def mon : List ι → (ι → Bool) → Int
  | [], _ => 1
  | i :: S, x => (if x i then 1 else 0) * mon S x

theorem dot_cons (a) (L : Arr ι) (f) : dot (a :: L) f = a.1 * f a.2 + dot L f := by
  unfold dot; rw [List.map_cons, List.sum_cons]

theorem dot_append (L M : Arr ι) (f) : dot (L ++ M) f = dot L f + dot M f := by
  unfold dot; rw [List.map_append, List.sum_append]

theorem dot_congr (L : Arr ι) (f g) (h : ∀ a ∈ L, f a.2 = g a.2) : dot L f = dot L g := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [dot_cons, dot_cons, h a (.head _), ih (fun x hx => h x (.tail _ hx))]

theorem dot_split (i : ι) (f) : ∀ L : Arr ι, dot L f = dot (side i true L) f + dot (side i false L) f
  | [] => rfl
  | a :: L => by
      have h := dot_split i f L
      rw [side_cons, side_cons, dot_cons]
      cases e : a.2 i
      · rw [ite_eq_right (show ¬(false = true) by decide), ite_eq_left (show false = false from rfl), dot_cons]; omega
      · rw [ite_eq_left (show true = true from rfl), ite_eq_right (show ¬(true = false) by decide), dot_cons]; omega

theorem dot_side (i : ι) (f) : ∀ L : Arr ι, dot (side i true L) f = dot L (fun x => (if x i then 1 else 0) * f x)
  | [] => rfl
  | a :: L => by
      have h := dot_side i f L
      rw [side_cons, dot_cons]
      cases e : a.2 i
      · rw [ite_eq_right (show ¬(false = true) by decide), h]
        show _ = a.1 * (0 * f a.2) + _
        rw [Int.zero_mul, Int.mul_zero, Int.zero_add]
      · rw [ite_eq_left (show true = true from rfl), dot_cons, h]
        show _ = a.1 * (1 * f a.2) + _
        rw [Int.one_mul]

/-- `ones` computes monomial moments. -/
theorem sm_ones : ∀ (S : List ι) (L : Arr ι), sm (ones S L) = dot L (mon S)
  | [], L => by
      show sm L = _
      induction L with
      | nil => rfl
      | cons a L ih => rw [sm_cons, dot_cons, ih]; show _ = a.1 * 1 + _; rw [Int.mul_one]
  | i :: S, L => by
      show sm (ones S (side i true L)) = _
      rw [sm_ones S, dot_side]; rfl

/-- `Ann k` says exactly that every monomial of degree at most k has moment zero. -/
theorem ann_iff_dot (k) (L : Arr ι) : Ann k L ↔ ∀ S : List ι, S.length ≤ k → dot L (mon S) = 0 := by
  rw [ann_iff_monomials]
  exact ⟨fun h S hS => by rw [← sm_ones]; exact h S hS, fun h S hS => by rw [sm_ones]; exact h S hS⟩

theorem dot_alt : ∀ n (q : Nat → ι) (L : Arr ι) (f),
    dot L f = alt n (fun u => chi n u * dot (fib n q u L) f)
  | 0, _, L, f => by show _ = 1 * dot L f; rw [Int.one_mul]
  | n+1, q, L, f => by
      show _ = alt n (fun u => chi n u * dot (fib n (nx q) u (side (q 0) false L)) f)
        - alt n (fun u => - chi n u * dot (fib n (nx q) u (side (q 0) true L)) f)
      rw [alt_congr n (fun u => - chi n u * dot (fib n (nx q) u (side (q 0) true L)) f)
        (fun u => - (chi n u * dot (fib n (nx q) u (side (q 0) true L)) f)) (fun u => Int.neg_mul _ _),
        alt_neg, ← dot_alt n, ← dot_alt n, dot_split (q 0) f L]
      omega
end Pairing

/-! ### Converse: every listed form has order k -/
section Converse
variable {ι : Type}

theorem form_mon {n r} {q : Nat → ι} {L : Arr ι} {g : Cube n → Int} (F : Form n q L g) (H : Low n r g) :
    ∀ S : List ι, ∃ h : Cube n → Int, Low n (r + S.length) h ∧ (∀ u, g u = 0 → h u = 0) ∧
      ∀ u, ∀ a ∈ fib n q u L, g u * mon S a.2 = h u
  | [] => ⟨g, H, fun _ h => h, fun _ _ _ => Int.mul_one _⟩
  | i :: S => by
      obtain ⟨h, Hh, h0, hv⟩ := form_mon F H S
      obtain ⟨b, Hb, vb⟩ : ∃ b : Cube n → Int, Low n 2 b ∧
          ∀ u, ∀ a ∈ fib n q u L, (if a.2 i then 1 else 0 : Int) = b u := by
        rcases F.2 i with ⟨s, e⟩ | ⟨t, ht, s, e⟩
        · refine ⟨fun _ => if s then 1 else 0, low_mono n 1 _ (low_fun_const n _), fun u a ha => ?_⟩
          rw [e a (mem_fib _ _ _ _ _ ha).1]
        · refine ⟨lit n t s, low_lit n t s, fun u a ha => ?_⟩
          have m := mem_fib _ _ _ _ _ ha
          have e' := e a m.1
          rw [m.2 t ht] at e'
          unfold lit
          by_cases c : co n t u = s
          · rw [ite_eq_left c, ite_eq_left (e'.2 c)]
          · rw [ite_eq_right c, ite_eq_right (fun z => c (e'.1 z))]
      refine ⟨fun u => b u * h u, low_aff_mul n _ b h Hb Hh, fun u z => by show b u * h u = 0; rw [h0 u z, Int.mul_zero], ?_⟩
      intro u a ha
      show g u * (_ * mon S a.2) = b u * h u
      rw [vb u a ha, ← hv u a ha, Int.mul_left_comm]

/-- An array of the listed form with a polynomial of degree less than r has order k when r + k ≤ n. -/
theorem form_ann {n r k} {q : Nat → ι} {L : Arr ι} {g : Cube n → Int} (F : Form n q L g) (H : Low n r g)
    (hr : r + k ≤ n) : Ann k L := by
  rw [ann_iff_dot]
  intro S hS
  obtain ⟨h, Hh, h0, hv⟩ := form_mon F H S
  rw [dot_alt n q L, alt_congr n _ h (fun u => ?_)]
  · obtain ⟨i, hi⟩ : ∃ i, n = r + S.length + i := ⟨n - (r + S.length), by omega⟩
    have := low_up Hh i
    rw [← hi] at this
    exact alt_low n h this
  · rcases F.1 u with ⟨z, e⟩ | ⟨_, x, e⟩
    · rw [e, h0 u z]; exact Int.mul_zero _
    · have m : (chi n u * g u, x) ∈ fib n q u L := by rw [e]; exact .head _
      rw [← hv u _ m, e]
      show chi n u * (chi n u * g u * mon S x + 0) = _
      rcases chi_sq n u with s | s <;> rw [s] <;> simp only [Int.one_mul, Int.add_zero, Int.neg_mul, Int.neg_neg]

theorem row1_ann {k} {L : Arr ι} (R : Row1 k L) : Ann k L := by
  obtain ⟨q, c, _, F⟩ := R
  exact form_ann F (low_fun_const _ c) (by omega)

theorem low_scale {n r} (c : Int) {f : Cube n → Int} (H : Low n r f) : Low n r (fun u => c * f u) :=
  low_one_mul n r (fun _ => c) f (low_fun_const n c) H

theorem low_plus {n r} {f g : Cube n → Int} (F : Low n r f) (G : Low n r g) : Low n r (fun u => f u + g u) :=
  low_congr n r _ _ (fun u => by omega) (low_lin n r 1 1 f g F G)

theorem low_minus {n r} (a : Int) {f : Cube n → Int} (F : Low n (r+1) f) : Low n (r+1) (fun u => f u - a) :=
  low_sub F (by have := low_up (low_fun_const n a) r; rwa [Nat.add_comm] at this)

theorem row2_ann {k} {L : Arr ι} (R : Row2 k L) : Ann k L := by
  obtain ⟨q, c, _, t1, t2, t3, s1, s2, s3, _, _, _, _, _, _, F⟩ := R
  exact form_ann (r := 2) F (low_scale c (low_minus 1 (low_plus (low_plus (low_lit _ t1 s1) (low_lit _ t2 s2))
    (low_lit _ t3 s3)))) (by omega)

theorem row3_ann {k} {L : Arr ι} (R : Row3 k L) : Ann k L := by
  obtain ⟨q, c, _, t1, t2, t3, t4, s1, s2, s3, s4, _, _, _, _, _, _, _, _, _, _, F⟩ := R
  exact form_ann (r := 2) F (low_scale c (low_minus 2 (low_plus (low_plus (low_plus (low_lit _ t1 s1)
    (low_lit _ t2 s2)) (low_lit _ t3 s3)) (low_lit _ t4 s4)))) (by omega)
end Converse

/-! ### One-dimensional null spaces -/
theorem slope : ∀ n (f : Cube n → Int), Low n 2 f → ∀ t b b' w w',
    f (upd n t b w) - f (upd n t b' w) = f (upd n t b w') - f (upd n t b' w')
  | 0, _, _, _, _, _, _, _ => rfl
  | n+1, f, F, t, b, b', (a, v), (a', v') => by
      have K := low_const n _ F.2
      have k : ∀ (a b : Bool) (v w : Cube n), f (a, v) - f (b, v) = f (a, w) - f (b, w) := by
        intro a b v w
        have h : f (true, v) - f (false, v) = f (true, w) - f (false, w) := K v w
        cases a <;> cases b <;> omega
      match t with
      | 0 => exact k b b' v v'
      | t+1 =>
        have F' : Low n 2 (fun v => f (a, v)) := by
          cases a
          · exact F.1
          · exact low_true n 1 f F
        have i := slope n _ F' t b b' v v'
        have e := k a a' (upd n t b v') (upd n t b' v')
        show f (a, upd n t b v) - f (a, upd n t b' v) = f (a', upd n t b v') - f (a', upd n t b' v')
        have i' : f (a, upd n t b v) - f (a, upd n t b' v) = f (a, upd n t b v') - f (a, upd n t b' v') := i
        omega

theorem upd_self (n t) (u : Cube n) : upd n t (co n t u) u = u := by
  refine cube_ext n _ _ (fun t' ht => ?_)
  by_cases e : t' = t
  · subst e; exact co_upd_same n t' _ u ht
  · exact co_upd_ne n t t' _ u e

/-- Slope of f along the literal (t, s). -/
def sl (n : Nat) (f : Cube n → Int) (p : Nat × Bool) : Int :=
  f (upd n p.1 p.2 (cz n)) - f (upd n p.1 (!p.2) (cz n))

theorem step_one (n) (f : Cube n → Int) (F : Low n 2 f) (p : Nat × Bool) (x : Bool) (w) :
    f (upd n p.1 (if x then p.2 else !p.2) w) = f w + ((if x then 1 else 0) - lit n p.1 p.2 w) * sl n f p := by
  have h := slope n f F p.1 p.2 (!p.2) w (cz n)
  have h' : sl n f p = f (upd n p.1 p.2 w) - f (upd n p.1 (!p.2) w) := h.symm
  rw [h']
  have e := upd_self n p.1 w
  unfold lit
  by_cases c : co n p.1 w = p.2
  · rw [ite_eq_left c]
    rw [c] at e
    cases x
    · simp only [Bool.false_eq_true, ite_false]; rw [e]; omega
    · simp only [ite_true]; rw [e]; omega
  · rw [ite_eq_right c]
    have c' : co n p.1 w = !p.2 := by revert c; cases co n p.1 w <;> cases p.2 <;> decide
    rw [c'] at e
    cases x
    · simp only [Bool.false_eq_true, ite_false]; rw [e]; omega
    · simp only [ite_true]; rw [e]; omega

/-- Set the listed literals to prescribed truth values. -/
def setT (n : Nat) : List (Nat × Bool) → List Bool → Cube n → Cube n
  | p :: T, x :: xs, v => upd n p.1 (if x then p.2 else !p.2) (setT n T xs v)
  | _, _, v => v

/-- Sum of the listed literals. -/
def sumlit (n : Nat) : List (Nat × Bool) → Cube n → Int
  | [], _ => 0
  | p :: T, u => lit n p.1 p.2 u + sumlit n T u

def dev (n : Nat) (f : Cube n → Int) : List (Nat × Bool) → List Bool → Cube n → Int
  | p :: T, x :: xs, v => ((if x then 1 else 0) - lit n p.1 p.2 v) * sl n f p + dev n f T xs v
  | _, _, _ => 0

def cnt1 : List Bool → Int
  | [] => 0
  | x :: xs => (if x then 1 else 0) + cnt1 xs

theorem lit_setT (n) (p : Nat × Bool) (v) : ∀ (T : List (Nat × Bool)) xs, (∀ r ∈ T, p.1 ≠ r.1) →
    lit n p.1 p.2 (setT n T xs v) = lit n p.1 p.2 v
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | r :: T, x :: xs, h => by
      show lit n p.1 p.2 (upd n r.1 _ _) = _
      rw [lit_upd_ne _ _ _ _ _ _ (h r (.head _)), lit_setT n p v T xs (fun a ha => h a (.tail _ ha))]

theorem f_setT (n) (f : Cube n → Int) (F : Low n 2 f) (v) : ∀ (T : List (Nat × Bool)) xs,
    T.Pairwise (fun p r => p.1 ≠ r.1) → f (setT n T xs v) = f v + dev n f T xs v
  | [], [], _ => (Int.add_zero _).symm
  | [], _ :: _, _ => (Int.add_zero _).symm
  | _ :: _, [], _ => (Int.add_zero _).symm
  | p :: T, x :: xs, pw => by
      have h := List.pairwise_cons.1 pw
      show f (upd n p.1 _ (setT n T xs v)) = f v + (_ * sl n f p + dev n f T xs v)
      rw [step_one n f F, f_setT n f F v T xs h.2, lit_setT n p v T xs h.1]; omega

theorem sum_upd (n t b w) : ∀ T : List (Nat × Bool), (∀ r ∈ T, t ≠ r.1) →
    sumlit n T (upd n t b w) = sumlit n T w
  | [], _ => rfl
  | r :: T, h => by
      show lit n r.1 r.2 _ + sumlit n T _ = _
      rw [lit_upd_ne _ _ _ _ _ _ (h r (.head _)).symm, sum_upd n t b w T (fun a ha => h a (.tail _ ha))]; rfl

theorem sum_setT (n v) : ∀ (T : List (Nat × Bool)) xs, T.Pairwise (fun p r => p.1 ≠ r.1) →
    (∀ p ∈ T, p.1 < n) → xs.length = T.length → sumlit n T (setT n T xs v) = cnt1 xs
  | [], [], _, _, _ => rfl
  | p :: T, x :: xs, pw, lt, l => by
      have h := List.pairwise_cons.1 pw
      show lit n p.1 p.2 (upd n p.1 _ _) + sumlit n T (upd n p.1 _ _) = (if x then 1 else 0) + cnt1 xs
      rw [sum_upd n p.1 _ _ T h.1, sum_setT n v T xs h.2 (fun a ha => lt a (.tail _ ha)) (Nat.succ.inj l)]
      cases x
      · show lit n p.1 p.2 (upd n p.1 (!p.2) _) + _ = 0 + _
        rw [lit_upd_not _ _ _ _ (lt p (.head _))]
      · show lit n p.1 p.2 (upd n p.1 p.2 _) + _ = 1 + _
        rw [lit_upd_same _ _ _ _ (lt p (.head _))]

/-- g is determined up to a factor by its zero set among polynomials of degree less than r. -/
def Rigid (n r : Nat) (g : Cube n → Int) : Prop :=
  ∀ f, Low n r f → (∀ u, g u = 0 → f u = 0) → ∃ c β : Int, c ≠ 0 ∧ ∀ u, c * f u = β * g u

theorem rigid_const (n) (c : Int) (hc : c ≠ 0) : Rigid n 1 (fun _ => c) := fun f F _ =>
  ⟨c, f (cz n), hc, fun u => by rw [low_const n f F u (cz n), Int.mul_comm]⟩

theorem layer_eqs (n) (f : Cube n → Int) (F : Low n 2 f) (T : List (Nat × Bool)) (τ : Int)
    (pw : T.Pairwise (fun p r => p.1 ≠ r.1)) (lt : ∀ p ∈ T, p.1 < n) (z : ∀ u, sumlit n T u = τ → f u = 0)
    (v) (xs) (l : xs.length = T.length) (c : cnt1 xs = τ) : f v + dev n f T xs v = 0 := by
  rw [← f_setT n f F v T xs pw]
  exact z _ (by rw [sum_setT n v T xs pw lt l, c])

theorem rigid3 (n) (c : Int) (hc : c ≠ 0) (p1 p2 p3 : Nat × Bool) (pw : [p1, p2, p3].Pairwise (fun p r => p.1 ≠ r.1))
    (lt : ∀ p ∈ [p1, p2, p3], p.1 < n) : Rigid n 2 (fun u => c * (sumlit n [p1, p2, p3] u - 1)) := by
  intro f F z
  have E := layer_eqs n f F _ 1 pw lt (fun u h => z u (by
    show c * (sumlit n _ u - 1) = 0
    rw [h]; exact Int.mul_zero c))
  have A := fun v => E v [true, false, false] rfl rfl
  have B := fun v => E v [false, true, false] rfl rfl
  have C := fun v => E v [false, false, true] rfl rfl
  simp only [dev, Bool.false_eq_true, ite_true, ite_false, Int.sub_mul, Int.one_mul, Int.zero_mul] at A B C
  have a := A (cz n); have b := B (cz n); have d := C (cz n)
  have e2 : sl n f p2 = sl n f p1 := by omega
  have e3 : sl n f p3 = sl n f p1 := by omega
  refine ⟨c, sl n f p1, hc, fun u => ?_⟩
  have := A u
  rw [e2, e3] at this
  show c * f u = sl n f p1 * (c * (sumlit n [p1, p2, p3] u - 1))
  rw [Int.mul_left_comm]
  congr 1
  rw [Int.mul_comm (sl n f p1)]
  simp only [sumlit, Int.sub_mul, Int.add_mul, Int.zero_mul]
  omega

theorem rigid4 (n) (c : Int) (hc : c ≠ 0) (p1 p2 p3 p4 : Nat × Bool)
    (pw : [p1, p2, p3, p4].Pairwise (fun p r => p.1 ≠ r.1)) (lt : ∀ p ∈ [p1, p2, p3, p4], p.1 < n) :
    Rigid n 2 (fun u => c * (sumlit n [p1, p2, p3, p4] u - 2)) := by
  intro f F z
  have E := layer_eqs n f F _ 2 pw lt (fun u h => z u (by
    show c * (sumlit n _ u - 2) = 0
    rw [h]; exact Int.mul_zero c))
  have A := fun v => E v [true, true, false, false] rfl rfl
  have B := fun v => E v [false, true, true, false] rfl rfl
  have C := fun v => E v [true, false, true, false] rfl rfl
  have D := fun v => E v [true, false, false, true] rfl rfl
  simp only [dev, Bool.false_eq_true, ite_true, ite_false, Int.sub_mul, Int.one_mul, Int.zero_mul] at A B C D
  have a := A (cz n); have b := B (cz n); have d := C (cz n); have e := D (cz n)
  have e2 : sl n f p2 = sl n f p1 := by omega
  have e3 : sl n f p3 = sl n f p1 := by omega
  have e4 : sl n f p4 = sl n f p1 := by omega
  refine ⟨c, sl n f p1, hc, fun u => ?_⟩
  have := A u
  rw [e2, e3, e4] at this
  show c * f u = sl n f p1 * (c * (sumlit n [p1, p2, p3, p4] u - 2))
  rw [Int.mul_left_comm]
  congr 1
  rw [Int.mul_comm (sl n f p1)]
  simp only [sumlit, Int.sub_mul, Int.add_mul, Int.zero_mul]
  omega

theorem rigid5 (n) (c : Int) (hc : c ≠ 0) (p1 p2 p3 p4 p5 : Nat × Bool)
    (pw : [p1, p2, p3, p4, p5].Pairwise (fun p r => p.1 ≠ r.1)) (lt : ∀ p ∈ [p1, p2, p3, p4, p5], p.1 < n) :
    Rigid n 2 (fun u => c * (sumlit n [p1, p2, p3, p4, p5] u - 2)) := by
  intro f F z
  have E := layer_eqs n f F _ 2 pw lt (fun u h => z u (by
    show c * (sumlit n _ u - 2) = 0
    rw [h]; exact Int.mul_zero c))
  have A := fun v => E v [true, true, false, false, false] rfl rfl
  have B := fun v => E v [false, true, true, false, false] rfl rfl
  have C := fun v => E v [true, false, true, false, false] rfl rfl
  have D := fun v => E v [true, false, false, true, false] rfl rfl
  have G := fun v => E v [true, false, false, false, true] rfl rfl
  simp only [dev, Bool.false_eq_true, ite_true, ite_false, Int.sub_mul, Int.one_mul, Int.zero_mul] at A B C D G
  have a := A (cz n); have b := B (cz n); have d := C (cz n); have e := D (cz n); have g := G (cz n)
  have e2 : sl n f p2 = sl n f p1 := by omega
  have e3 : sl n f p3 = sl n f p1 := by omega
  have e4 : sl n f p4 = sl n f p1 := by omega
  have e5 : sl n f p5 = sl n f p1 := by omega
  refine ⟨c, sl n f p1, hc, fun u => ?_⟩
  have := A u
  rw [e2, e3, e4, e5] at this
  show c * f u = sl n f p1 * (c * (sumlit n [p1, p2, p3, p4, p5] u - 2))
  rw [Int.mul_left_comm]
  congr 1
  rw [Int.mul_comm (sl n f p1)]
  simp only [sumlit, Int.sub_mul, Int.add_mul, Int.zero_mul]
  omega

end I2
