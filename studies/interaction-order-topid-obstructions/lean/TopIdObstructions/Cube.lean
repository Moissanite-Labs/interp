/-
Functions on the Boolean cube and the violator lemma. Imports nothing beyond `Init`.

`Low m r f` : f on the m-cube is a polynomial of degree less than r.
`V m f`     : number of corners x with χ(x)·f(x) > 0, where χ is the parity sign.
`violators` : if r ≤ m, Low m r f and f ≠ 0, then 2^m ≤ 2^r * V m f.
-/
namespace I2

@[reducible] def Cube : Nat → Type
  | 0 => Unit
  | n+1 => Bool × Cube n
def Low : (m r : Nat) → (Cube m → Int) → Prop
  | _, 0, f => ∀ x, f x = 0
  | 0, _+1, _ => True
  | m+1, r+1, f => Low m (r+1) (fun x => f (false, x)) ∧
                   Low m r (fun x => f (true, x) - f (false, x))
def V : (m : Nat) → (Cube m → Int) → Nat
  | 0, f => if 0 < f () then 1 else 0
  | m+1, f => V m (fun x => f (false, x)) + V m (fun x => - f (true, x))
def alt : (m : Nat) → (Cube m → Int) → Int
  | 0, f => f ()
  | m+1, f => alt m (fun x => f (false, x)) - alt m (fun x => f (true, x))

theorem low_zero : ∀ m (f : Cube m → Int), Low m 0 f ↔ ∀ x, f x = 0
  | 0, _ => Iff.rfl
  | _+1, _ => Iff.rfl

theorem low_congr : ∀ m r (f g : Cube m → Int), (∀ x, f x = g x) → Low m r f → Low m r g
  | 0, 0, _, _, h, H => fun x => by rw [← h x]; exact H x
  | _+1, 0, _, _, h, H => fun x => by rw [← h x]; exact H x
  | 0, _+1, _, _, _, _ => trivial
  | m+1, r+1, f, g, h, H =>
    ⟨low_congr m (r+1) _ _ (fun x => h (false, x)) H.1,
     low_congr m r _ _ (fun x => by have a := h (true, x); have b := h (false, x); omega) H.2⟩
theorem low_lin : ∀ m r (a b : Int) (f g : Cube m → Int), Low m r f → Low m r g →
    Low m r (fun x => a * f x + b * g x)
  | 0, 0, a, b, f, g, F, G => fun x => by
      show a * f x + b * g x = 0
      rw [F x, G x]; simp
  | _+1, 0, a, b, f, g, F, G => fun x => by
      show a * f x + b * g x = 0
      rw [F x, G x]; simp
  | 0, _+1, _, _, _, _, _, _ => trivial
  | m+1, r+1, a, b, f, g, F, G =>
    ⟨low_lin m (r+1) a b _ _ F.1 G.1,
     low_congr m r _ _ (fun x => by simp only [Int.mul_sub]; omega) (low_lin m r a b _ _ F.2 G.2)⟩
theorem low_mono : ∀ m r (f : Cube m → Int), Low m r f → Low m (r+1) f
  | 0, _, _, _ => trivial
  | m+1, 0, f, H => ⟨low_mono m 0 _ ((low_zero m _).2 (fun x => H (false, x))),
      (low_zero m _).2 (fun x => by
        have a : f (true, x) = 0 := H (true, x)
        have b : f (false, x) = 0 := H (false, x)
        omega)⟩
  | m+1, r+1, _, H => ⟨low_mono m (r+1) _ H.1, low_mono m r _ H.2⟩
theorem low_true (m r) (f : Cube (m+1) → Int) (H : Low (m+1) (r+1) f) :
    Low m (r+1) (fun x => f (true, x)) :=
  low_congr m (r+1) _ _ (fun x => by omega) (low_lin m (r+1) 1 1 _ _ H.1 (low_mono m r _ H.2))
theorem low_neg (m r) (f : Cube m → Int) (H : Low m r f) : Low m r (fun x => - f x) :=
  low_congr m r _ _ (fun x => by omega) (low_lin m r (-1) 0 _ _ H H)

theorem alt_congr : ∀ m (f g : Cube m → Int), (∀ x, f x = g x) → alt m f = alt m g
  | 0, _, _, h => h ()
  | m+1, f, g, h => by
      simp only [alt]
      rw [alt_congr m _ _ (fun x => h (false, x)), alt_congr m _ _ (fun x => h (true, x))]
theorem alt_sub : ∀ m (f g : Cube m → Int), alt m (fun x => f x - g x) = alt m f - alt m g
  | 0, _, _ => rfl
  | m+1, f, g => by
      simp only [alt]
      rw [alt_sub m (fun x => f (false, x)) (fun x => g (false, x)),
          alt_sub m (fun x => f (true, x)) (fun x => g (true, x))]; omega
theorem alt_neg (m) (f : Cube m → Int) : alt m (fun x => - f x) = - alt m f := by
  have h := alt_sub m (fun x => f x - f x) f
  have h0 := alt_sub m f f
  have e := alt_congr m (fun x => - f x) (fun x => (f x - f x) - f x) (fun x => by omega)
  omega
theorem alt_low : ∀ m (f : Cube m → Int), Low m m f → alt m f = 0
  | 0, _, H => H ()
  | m+1, f, H => by
      have h := alt_low m _ H.2
      rw [alt_sub m (fun x => f (true, x)) (fun x => f (false, x))] at h
      simp only [alt]; omega
theorem v_zero : ∀ m (f : Cube m → Int), V m f = 0 →
    alt m f ≤ 0 ∧ (alt m f = 0 → ∀ x, f x = 0)
  | 0, f, h => by
      have h' : ¬ 0 < f () := by
        intro p; simp only [V, ite_eq_left p] at h; exact absurd h (by decide)
      refine ⟨by simp only [alt]; omega, fun e x => ?_⟩
      cases x; exact e
  | m+1, f, h => by
      simp only [V] at h
      have a := v_zero m _ (show V m (fun x => f (false, x)) = 0 by omega)
      have b := v_zero m _ (show V m (fun x => - f (true, x)) = 0 by omega)
      rw [alt_neg m (fun x => f (true, x))] at b
      refine ⟨by simp only [alt]; omega, fun e x => ?_⟩
      simp only [alt] at e
      match x with
      | (false, y) => exact a.2 (by omega) y
      | (true, y) => have t : - f (true, y) = 0 := b.2 (by omega) y; omega

theorem v_congr : ∀ m (f g : Cube m → Int), (∀ x, f x = g x) → V m f = V m g
  | 0, f, g, h => by have e : f () = g () := h (); simp only [V, e]
  | m+1, f, g, h => by
      simp only [V]
      rw [v_congr m _ _ (fun x => h (false, x)),
          v_congr m _ _ (fun x => congrArg Neg.neg (h (true, x)))]

/-- Contrapositive form avoids choice: too few violators forces f = 0. -/
theorem violators : ∀ m r (f : Cube m → Int), r ≤ m → Low m r f →
    2^r * V m f < 2^m → ∀ x, f x = 0
  | 0, 0, _, _, H, _ => H
  | _+1, 0, _, _, H, _ => H
  | m+1, r+1, f, hr, H, hv => by
      have hv' := hv
      simp only [V, Nat.pow_succ, Nat.mul_add] at hv
      by_cases hm : r = m
      · subst hm
        have hz : V (r+1) f = 0 := by
          by_cases z : V (r+1) f = 0
          · exact z
          · have := Nat.mul_le_mul_left (2^(r+1)) (Nat.one_le_iff_ne_zero.mpr z); omega
        exact (v_zero (r+1) f hz).2 (alt_low (r+1) f H)
      · have hr' : r+1 ≤ m := by omega
        have key : (∀ y, f (false, y) = 0) ∨ (∀ y, f (true, y) = 0) := by
          by_cases c : 2^(r+1) * V m (fun x => f (false, x)) < 2^m
          · exact Or.inl (violators m (r+1) _ hr' H.1 c)
          · right
            have c2 : 2^(r+1) * V m (fun x => - f (true, x)) < 2^m := by
              simp only [Nat.pow_succ] at c ⊢; omega
            intro y
            have t : - f (true, y) = 0 := violators m (r+1) _ hr' (low_neg m (r+1) _ (low_true m r f H)) c2 y
            omega
        cases key with
        | inl k0 =>
          have L : Low m r (fun x => - f (true, x)) :=
            low_neg m r _ (low_congr m r _ _ (fun x => by have a := k0 x; omega) H.2)
          have c : 2^r * V m (fun x => - f (true, x)) < 2^m := by
            simp only [Nat.mul_right_comm _ 2] at hv; omega
          have z := violators m r _ (by omega) L c
          intro x
          match x with
          | (false, y) => exact k0 y
          | (true, y) => have t : - f (true, y) = 0 := z y; omega
        | inr k1 =>
          have L : Low m r (fun x => f (false, x)) :=
            low_congr m r _ _ (fun x => by have a := k1 x; omega) (low_neg m r _ H.2)
          have c : 2^r * V m (fun x => f (false, x)) < 2^m := by
            simp only [Nat.mul_right_comm _ 2] at hv; omega
          have z := violators m r _ (by omega) L c
          intro x
          match x with
          | (false, y) => exact z y
          | (true, y) => exact k1 y

/-! ## Function-side lemmas on the cube -/
def cz : (m : Nat) → Cube m
  | 0 => ()
  | m+1 => (false, cz m)

theorem low_const : ∀ m (f : Cube m → Int), Low m 1 f → ∀ x y, f x = f y
  | 0, _, _, (), () => rfl
  | m+1, f, H, x, y => by
      have a := low_const m _ H.1
      have b := (low_zero m _).1 H.2
      have key : ∀ z : Cube (m+1), f z = f (false, cz m) := by
        intro z
        match z with
        | (false, u) => exact a u (cz m)
        | (true, u) =>
          have h1 : f (true, u) - f (false, u) = 0 := b u
          have h2 : f (false, u) = f (false, cz m) := a u (cz m)
          omega
      rw [key x, key y]

theorem low_one_mul (m r) (d g : Cube m → Int) (D : Low m 1 d) (G : Low m r g) :
    Low m r (fun x => d x * g x) :=
  low_congr m r _ _ (fun x => by
      show d (cz m) * g x + 0 * g x = d x * g x
      rw [low_const m d D x (cz m), Int.zero_mul, Int.add_zero])
    (low_lin m r (d (cz m)) 0 g g G G)

theorem low_two_mul : ∀ m (f g : Cube m → Int), Low m 2 f → Low m 2 g →
    Low m 3 (fun x => f x * g x)
  | 0, _, _, _, _ => trivial
  | m+1, f, g, F, G => by
      refine ⟨low_two_mul m _ _ F.1 G.1, ?_⟩
      have g1 : Low m 2 (fun x => g (true, x)) := low_true m 1 g G
      have p := low_one_mul m 2 _ _ F.2 g1
      have q := low_one_mul m 2 _ _ G.2 F.1
      refine low_congr m 2 _ _ (fun x => ?_) (low_lin m 2 1 1 _ _ p q)
      show 1 * ((f (true,x) - f (false,x)) * g (true,x))
          + 1 * ((g (true,x) - g (false,x)) * f (false,x))
          = f (true,x) * g (true,x) - f (false,x) * g (false,x)
      rw [Int.one_mul, Int.one_mul, Int.sub_mul, Int.sub_mul,
        Int.mul_comm (g (true,x)) (f (false,x)), Int.mul_comm (g (false,x)) (f (false,x))]
      omega

/-- t-th coordinate of a cube point (false when out of range). -/
def co : (n : Nat) → Nat → Cube n → Bool
  | 0, _, _ => false
  | _+1, 0, u => u.1
  | n+1, t+1, u => co n t u.2

/-- A Boolean-valued affine function is constant or a literal. -/
theorem literal : ∀ n (f : Cube n → Int) (c : Int), c ≠ 0 → Low n 2 f →
    (∀ u, f u = 0 ∨ f u = c) →
    (∀ u, f u = 0) ∨ (∀ u, f u = c) ∨
      ∃ t, t < n ∧ ∃ s : Bool, ∀ u, (co n t u = s → f u = c) ∧ (co n t u ≠ s → f u = 0)
  | 0, f, c, _, _, h => by
      rcases h () with a | a
      · exact Or.inl (fun u => by cases u; exact a)
      · exact Or.inr (Or.inl (fun u => by cases u; exact a))
  | n+1, f, c, hc, H, h => by
      have K := low_const n _ H.2
      have k : ∀ u, f (true, u) - f (false, u) = f (true, cz n) - f (false, cz n) :=
        fun u => K u (cz n)
      by_cases d0 : f (true, cz n) - f (false, cz n) = 0
      · have e : ∀ u, f (true, u) = f (false, u) := fun u => by have := k u; omega
        rcases literal n _ c hc H.1 (fun u => h (false, u)) with a | a | ⟨t, ht, s, a⟩
        · refine Or.inl (fun u => ?_)
          match u with
          | (false, v) => exact a v
          | (true, v) => rw [e v]; exact a v
        · refine Or.inr (Or.inl (fun u => ?_))
          match u with
          | (false, v) => exact a v
          | (true, v) => rw [e v]; exact a v
        · refine Or.inr (Or.inr ⟨t+1, by omega, s, fun u => ?_⟩)
          match u with
          | (false, v) => exact a v
          | (true, v) => rw [e v]; exact a v
      · by_cases dc : f (true, cz n) - f (false, cz n) = c
        · refine Or.inr (Or.inr ⟨0, by omega, true, fun u => ?_⟩)
          match u with
          | (false, v) =>
            refine ⟨fun z => Bool.noConfusion z, fun _ => ?_⟩
            have a := k v; have b1 := h (false, v); have b2 := h (true, v); omega
          | (true, v) =>
            refine ⟨fun _ => ?_, fun z => absurd rfl z⟩
            have a := k v; have b1 := h (false, v); have b2 := h (true, v); omega
        · refine Or.inr (Or.inr ⟨0, by omega, false, fun u => ?_⟩)
          match u with
          | (false, v) =>
            refine ⟨fun _ => ?_, fun z => absurd rfl z⟩
            have a := k v; have b1 := h (false, v); have b2 := h (true, v); omega
          | (true, v) =>
            refine ⟨fun z => Bool.noConfusion z, fun _ => ?_⟩
            have a := k v; have b1 := h (false, v); have b2 := h (true, v); omega

end I2
