import TopIdObstructions.Affine
/-
Two exceptional splits must agree.

A negative fibre pays one extra positive atom exactly where the split A is neither 0 nor c. Two
different events of this kind cover at least 3/8 of the negative fibres. The proof exhibits
polynomials of low degree supported on the part of one event outside the other.
-/
namespace I2

/-! ### Products and literals as polynomials -/
theorem low_fun_const : ∀ n (a : Int), Low n 1 (fun _ => a)
  | 0, _ => trivial
  | n+1, a => ⟨low_fun_const n a, (low_zero n _).2 (fun _ => Int.sub_self a)⟩

theorem low_up {n r} {f : Cube n → Int} (h : Low n r f) : ∀ i, Low n (r + i) f
  | 0 => h
  | i+1 => low_mono n (r+i) f (low_up h i)

theorem low_aff_mul : ∀ n r (f g : Cube n → Int), Low n 2 f → Low n r g →
    Low n (r+1) (fun u => f u * g u)
  | n, 0, f, g, _, G => low_mono n 0 _ ((low_zero n _).2 (fun u => by
      rw [(low_zero n g).1 G u, Int.mul_zero]))
  | 0, _+1, _, _, _, _ => trivial
  | n+1, r+1, f, g, F, G => by
      refine ⟨low_aff_mul n (r+1) _ _ F.1 G.1, ?_⟩
      have p := low_one_mul n (r+1) _ _ F.2 (low_true n r g G)
      have q := low_aff_mul n r _ _ F.1 G.2
      refine low_congr n (r+1) _ _ (fun u => ?_) (low_lin n (r+1) 1 1 _ _ p q)
      show 1 * ((f (true,u) - f (false,u)) * g (true,u))
          + 1 * (f (false,u) * (g (true,u) - g (false,u)))
          = f (true,u) * g (true,u) - f (false,u) * g (false,u)
      rw [Int.one_mul, Int.one_mul, Int.sub_mul, Int.mul_sub]; omega

theorem low_lit : ∀ n t s, Low n 2 (lit n t s)
  | 0, _, _ => trivial
  | n+1, 0, s => by
      refine ⟨low_mono n 1 _ (low_fun_const n (if false = s then 1 else 0)), ?_⟩
      exact low_fun_const n ((if true = s then 1 else 0) - (if false = s then 1 else 0))
  | n+1, t+1, s => by
      refine ⟨low_lit n t s, low_mono n 0 _ ((low_zero n _).2 (fun u => ?_))⟩
      show lit n t s u - lit n t s u = 0
      exact Int.sub_self _

theorem low_sub {n r} {f g : Cube n → Int} (F : Low n r f) (G : Low n r g) :
    Low n r (fun u => f u - g u) :=
  low_congr n r _ _ (fun u => by omega) (low_lin n r 1 (-1) f g F G)

theorem low_one_sub {n r} {f : Cube n → Int} (a : Int) (F : Low n (r+1) f) :
    Low n (r+1) (fun u => a - f u) :=
  low_sub (by have := low_up (low_fun_const n a) r; rwa [Nat.add_comm] at this) F

/-! ### Changing one bit -/
def upd : (n t : Nat) → Bool → Cube n → Cube n
  | 0, _, _, u => u
  | _+1, 0, b, u => (b, u.2)
  | n+1, t+1, b, u => (u.1, upd n t b u.2)

theorem co_upd_same : ∀ n t b (u : Cube n), t < n → co n t (upd n t b u) = b
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _+1, 0, _, _, _ => rfl
  | n+1, t+1, b, u, h => co_upd_same n t b u.2 (Nat.lt_of_succ_lt_succ h)

theorem co_upd_ne : ∀ n t t' b (u : Cube n), t' ≠ t → co n t' (upd n t b u) = co n t' u
  | 0, _, _, _, _, _ => rfl
  | _+1, 0, 0, _, _, h => absurd rfl h
  | _+1, 0, _+1, _, _, _ => rfl
  | _+1, _+1, 0, _, _, _ => rfl
  | n+1, t+1, t'+1, b, u, h => co_upd_ne n t t' b u.2 (fun e => h (congrArg Nat.succ e))

/-- Bits determine the point. -/
theorem cube_ext : ∀ n (u v : Cube n), (∀ t, t < n → co n t u = co n t v) → u = v
  | 0, (), (), _ => rfl
  | n+1, (a, u), (b, v), h => by
      have e0 : a = b := h 0 (Nat.succ_pos n)
      have e1 : u = v := cube_ext n u v (fun t ht => h (t+1) (Nat.succ_lt_succ ht))
      rw [e0, e1]

/-- Complement of all bits. -/
def cp : (n : Nat) → Cube n → Cube n
  | 0, u => u
  | n+1, u => (!u.1, cp n u.2)

theorem co_cp : ∀ n t (u : Cube n), t < n → co n t (cp n u) = !co n t u
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _+1, 0, _, _ => rfl
  | n+1, t+1, u, h => co_cp n t u.2 (Nat.lt_of_succ_lt_succ h)

theorem lit_cp (n t s u) (h : t < n) : lit n t s (cp n u) = 1 - lit n t s u := by
  unfold lit; rw [co_cp n t u h]; cases co n t u <;> cases s <;> decide

theorem lit_upd_same (n t s u) (h : t < n) : lit n t s (upd n t s u) = 1 :=
  ite_eq_left (co_upd_same n t s u h)
theorem lit_upd_not (n t s u) (h : t < n) : lit n t s (upd n t (!s) u) = 0 := by
  unfold lit; rw [co_upd_same n t _ u h]; cases s <;> decide
theorem lit_upd_ne (n t t' s b u) (h : t' ≠ t) : lit n t' s (upd n t b u) = lit n t' s u := by
  unfold lit; rw [co_upd_ne n t t' b u h]

/-- Parallelogram law for affine functions. -/
theorem para : ∀ n (f : Cube n → Int), Low n 2 f → ∀ t1 t2, t1 ≠ t2 → ∀ b1 b2 u,
    f u + f (upd n t1 b1 (upd n t2 b2 u)) = f (upd n t1 b1 u) + f (upd n t2 b2 u)
  | 0, _, _, _, _, _, _, _, _ => rfl
  | n+1, f, F, t1, t2, ne, b1, b2, u => by
      have K := low_const n _ F.2
      have k : ∀ (a b : Bool) (v w : Cube n), f (a, v) - f (b, v) = f (a, w) - f (b, w) := by
        intro a b v w
        have h : f (true, v) - f (false, v) = f (true, w) - f (false, w) := K v w
        cases a <;> cases b <;> omega
      match t1, t2, ne with
      | 0, 0, ne => exact absurd rfl ne
      | 0, t2+1, _ =>
        have := k u.1 b1 u.2 (upd n t2 b2 u.2)
        show f (u.1, u.2) + f (b1, upd n t2 b2 u.2) = f (b1, u.2) + f (u.1, upd n t2 b2 u.2)
        omega
      | t1+1, 0, _ =>
        have := k u.1 b2 u.2 (upd n t1 b1 u.2)
        show f (u.1, u.2) + f (b2, upd n t1 b1 u.2) = f (u.1, upd n t1 b1 u.2) + f (b2, u.2)
        omega
      | t1+1, t2+1, ne =>
        have F' : Low n 2 (fun v => f (u.1, v)) := by
          cases u.1
          · exact F.1
          · exact low_true n 1 f F
        exact para n _ F' t1 t2 (fun e => ne (congrArg Nat.succ e)) b1 b2 u.2

/-! ### Totals over the cube -/
def tot : (n : Nat) → (Cube n → Nat) → Nat
  | 0, F => F ()
  | n+1, F => tot n (fun u => F (false, u)) + tot n (fun u => F (true, u))

theorem tot_le : ∀ n (F G : Cube n → Nat), (∀ u, F u ≤ G u) → tot n F ≤ tot n G
  | 0, _, _, h => h ()
  | n+1, _, _, h => Nat.add_le_add (tot_le n _ _ (fun u => h (false, u)))
      (tot_le n _ _ (fun u => h (true, u)))

theorem tot_add : ∀ n (F G : Cube n → Nat), tot n (fun u => F u + G u) = tot n F + tot n G
  | 0, _, _ => rfl
  | n+1, F, G => by
      simp only [tot]
      rw [tot_add n (fun u => F (false, u)) (fun u => G (false, u)),
        tot_add n (fun u => F (true, u)) (fun u => G (true, u))]; omega

theorem v_tot : ∀ n (f : Cube n → Int), V n f = tot n (fun u => ind (chi n u * f u))
  | 0, f => by simp only [V, tot, chi, Int.one_mul]; rfl
  | n+1, f => by
      simp only [V, tot]
      rw [v_tot n, v_tot n]
      have e : (fun u => ind (chi n u * - f (true, u))) = fun u => ind (chi (n+1) (true, u) * f (true, u)) := by
        funext u
        show _ = ind (- chi n u * f (true, u))
        rw [Int.neg_mul, Int.mul_neg]
      rw [e]; rfl

theorem pos_tot {ι : Type} : ∀ n (q : Nat → ι) (L : Arr ι), pos L = tot n (fun u => pos (fib n q u L))
  | 0, _, _ => rfl
  | n+1, q, L => by
      simp only [tot]
      rw [pos_split (q 0) L, pos_tot n (nx q) (side (q 0) true L), pos_tot n (nx q) (side (q 0) false L)]
      exact Nat.add_comm _ _

/-- `v_pow` in the units used below: on j+5 pivots a nonzero f of degree < r has 2^(j+5-r) violators. -/
theorem v_units (j r i : Nat) (f : Cube (j+5) → Int) (hr : r + i = 5) (H : Low (j+5) r f) (u) (h : f u ≠ 0) :
    2^i * 2^j ≤ V (j+5) f := by
  have p := v_pow (j+5) r f (by omega) H u h
  have e : 2^(j+5) = 2^r * (2^i * 2^j) := by
    rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  rw [e] at p
  exact Nat.le_of_mul_le_mul_left p (Nat.two_pow_pos r)

/-! ### Exceptional splits -/
def Exc (n : Nat) (c : Int) (A : Cube n → Int) : Prop :=
  Exc2 n c A ∨ Exc2 n c (fun u => c - A u) ∨ Exc3 n c A

/-- The extra-cost polynomial of a split. -/
def cost (c a : Int) : Int := c * (a * (c - a))

theorem cost_comp (c a : Int) : cost c (c - a) = cost c a := by
  unfold cost; rw [show c - (c - a) = a by omega, Int.mul_comm (c - a) a]

theorem cost_zero (c a : Int) (hc : c ≠ 0) : cost c a = 0 ↔ a = 0 ∨ a = c := by
  unfold cost
  constructor
  · intro h
    rcases Int.mul_eq_zero.1 h with h | h
    · exact absurd h hc
    · rcases Int.mul_eq_zero.1 h with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
  · rintro (h | h)
    · rw [h, Int.zero_mul, Int.mul_zero]
    · rw [h, Int.sub_self, Int.mul_zero, Int.mul_zero]

theorem low_cost {n} {c} {A : Cube n → Int} (H : Low n 2 A) : Low n 3 (fun u => cost c (A u)) :=
  low_one_mul n 3 (fun _ => c) _ (low_fun_const n c) (low_aff_mul n 2 _ _ H (low_one_sub c H))

/-- Fibre inequality: one positive atom in each positive fibre, one more where the split is mixed. -/
def Cost (n : Nat) (c : Int) (P : Cube n → Nat) (A : Cube n → Int) : Prop :=
  ∀ u, ind (chi n u * c) + ind (chi n u * cost c (A u)) ≤ P u

theorem ind_zero : ind 0 = 0 := rfl

/-- Two events: the part of the second outside the first has fewer than 2·2^j violators. -/
theorem outside (j : Nat) (c : Int) (hc : c ≠ 0) (P : Cube (j+5) → Nat) (A A' g h : Cube (j+5) → Int)
    (HA : Low (j+5) 2 A) (C : Cost (j+5) c P A) (C' : Cost (j+5) c P A')
    (small : tot (j+5) P < 22 * 2^j) (w) (hw : cost c (A w) ≠ 0)
    (bd : ∀ u, ind (chi (j+5) u * g u) + ind (chi (j+5) u * h u) ≤ ind (chi (j+5) u * cost c (A' u)))
    (off : ∀ u, cost c (A u) ≠ 0 → g u = 0 ∧ h u = 0) : V (j+5) g + V (j+5) h < 2 * 2^j := by
  have a := v_units j 1 4 (fun _ => c) rfl (low_fun_const _ c) w hc
  have b := v_units j 3 2 _ rfl (low_cost (c := c) HA) w hw
  have t : tot (j+5) (fun u => (ind (chi (j+5) u * c) + ind (chi (j+5) u * cost c (A u)))
      + (ind (chi (j+5) u * g u) + ind (chi (j+5) u * h u))) ≤ tot (j+5) P := by
    apply tot_le
    intro u
    have p := C u
    have p' := C' u
    have r := bd u
    by_cases z : cost c (A u) = 0
    · rw [z, Int.mul_zero, ind_zero] at p ⊢; omega
    · rw [(off u z).1, (off u z).2, Int.mul_zero, ind_zero]; omega
  rw [tot_add, tot_add, tot_add, ← v_tot, ← v_tot (j+5) (fun u => cost c (A u)), ← v_tot, ← v_tot] at t
  omega

theorem chi_mul_pos (n) (u : Cube n) (x y : Int) (h : 0 < chi n u * x → 0 < chi n u * y) :
    ind (chi n u * x) ≤ ind (chi n u * y) := by
  unfold ind
  by_cases p : 0 < chi n u * x
  · rw [ite_eq_left p, ite_eq_left (h p)]; exact Nat.le_refl 1
  · rw [ite_eq_right p]; exact Nat.zero_le _

theorem pos_of_mul (e x s : Int) (hs : 0 < s) (h : 0 < e * (x * s)) : 0 < e * x := by
  rw [← Int.mul_assoc] at h
  exact Int.pos_of_mul_pos_left h hs

theorem mul_self_pos {c : Int} (hc : c ≠ 0) : 0 < c * c := by
  rcases Int.lt_or_gt_of_ne hc with h | h
  · exact Int.mul_pos_of_neg_of_neg h h
  · exact Int.mul_pos h h

/-- Scaling by a nonnegative factor never creates a violator. -/
theorem ind_scale (n) (u : Cube n) (x s : Int) (hs : 0 ≤ s) :
    ind (chi n u * (x * s)) ≤ ind (chi n u * x) := by
  by_cases z : s = 0
  · rw [z, Int.mul_zero, Int.mul_zero]; exact Nat.zero_le _
  · exact chi_mul_pos n u _ _ (pos_of_mul _ _ _ (by omega))

/-- Against a two-literal event nothing can lie outside it. -/
theorem inside_two (j : Nat) (c : Int) (hc : c ≠ 0) (P : Cube (j+5) → Nat) (A A' : Cube (j+5) → Int)
    (HA : Low (j+5) 2 A) (HA' : Low (j+5) 2 A') (C : Cost (j+5) c P A) (C' : Cost (j+5) c P A')
    (small : tot (j+5) P < 22 * 2^j) {t1 t2 s1 s2} (l1 : t1 < j+5) (l2 : t2 < j+5) (ne : t1 ≠ t2)
    (e : ∀ u, A u = c * (lit (j+5) t1 s1 u + lit (j+5) t2 s2 u)) (u) (h : cost c (A' u) ≠ 0) :
    cost c (A u) ≠ 0 := by
  intro z
  have hw : cost c (A (upd _ t1 s1 (upd _ t2 s2 u))) ≠ 0 := by
    rw [e, lit_upd_same _ _ _ _ l1, lit_upd_ne _ t1 t2 _ _ _ (fun h => ne h.symm), lit_upd_same _ _ _ _ l2]
    intro w
    rcases (cost_zero c _ hc).1 w with w | w <;> omega
  have cc := mul_self_pos hc
  have val : ∀ v, 0 ≤ c * (2 * c - A v) ∧ (cost c (A v) = 0 → 0 < c * (2 * c - A v)) ∧
      (cost c (A v) ≠ 0 → c * (2 * c - A v) = 0) := by
    intro v
    rw [cost_zero c _ hc, e]
    rcases lit_01 (j+5) t1 s1 v with a | a <;> rcases lit_01 (j+5) t2 s2 v with b | b <;> rw [a, b]
    · have : c * (2 * c - c * (0 + 0)) = 2 * (c * c) := by
        rw [show 2 * c - c * (0 + 0) = 2 * c by omega, Int.mul_left_comm]
      rw [this]; exact ⟨by omega, fun _ => by omega, fun h => absurd ((cost_zero c _ hc).2 (Or.inl (by omega))) h⟩
    · have : c * (2 * c - c * (0 + 1)) = c * c := by rw [show 2 * c - c * (0 + 1) = c by omega]
      rw [this]; exact ⟨by omega, fun _ => by omega, fun h => absurd ((cost_zero c _ hc).2 (Or.inr (by omega))) h⟩
    · have : c * (2 * c - c * (1 + 0)) = c * c := by rw [show 2 * c - c * (1 + 0) = c by omega]
      rw [this]; exact ⟨by omega, fun _ => by omega, fun h => absurd ((cost_zero c _ hc).2 (Or.inr (by omega))) h⟩
    · have : c * (2 * c - c * (1 + 1)) = 0 := by rw [show 2 * c - c * (1 + 1) = 0 by omega, Int.mul_zero]
      rw [this]; refine ⟨by omega, fun h => ?_, fun _ => rfl⟩
      rcases h with h | h <;> omega
  have Lg : Low (j+5) 4 (fun v => cost c (A' v) * (c * (2 * c - A v))) :=
    low_congr _ _ _ _ (fun v => Int.mul_comm _ _)
      (low_aff_mul _ 3 _ _ (low_one_mul _ 2 (fun _ => c) _ (low_fun_const _ c) (low_one_sub (2 * c) HA))
        (low_cost HA'))
  have b := outside j c hc P A A' (fun v => cost c (A' v) * (c * (2 * c - A v))) (fun _ => 0) HA C C' small _ hw (fun v => by
      rw [Int.mul_zero, ind_zero]; exact ind_scale _ v _ _ (val v).1)
    (fun v hv => ⟨by rw [(val v).2.2 hv, Int.mul_zero], rfl⟩)
  have a := v_units j 4 1 _ rfl Lg u (by
    intro w
    rcases Int.mul_eq_zero.1 w with w | w
    · exact h w
    · have := (val u).2.1 z; omega)
  omega

theorem lit_prod_nonneg (n t1 t2 s1 s2 u) :
    0 ≤ lit n t1 s1 u * lit n t2 s2 u ∧ lit n t1 s1 u * lit n t2 s2 u + lit n t1 (!s1) u * lit n t2 (!s2) u ≤ 1 := by
  rw [lit_not, lit_not]
  rcases lit_01 n t1 s1 u with a | a <;> rcases lit_01 n t2 s2 u with b | b <;> rw [a, b] <;> decide

/-- Values of a three-literal split. -/
theorem cost_three (n) (c : Int) (hc : c ≠ 0) (t1 t2 t3 s1 s2 s3 u) :
    cost c (c * (lit n t1 s1 u + lit n t2 s2 u + lit n t3 s3 u - 1)) ≠ 0 ↔
      lit n t1 s1 u = lit n t2 s2 u ∧ lit n t1 s1 u = lit n t3 s3 u := by
  rw [ne_eq, cost_zero c _ hc]
  rcases lit_01 n t1 s1 u with x | x <;> rcases lit_01 n t2 s2 u with y | y <;>
    rcases lit_01 n t3 s3 u with z | z <;> rw [x, y, z] <;>
    constructor <;> intro h <;>
    first
    | exact ⟨rfl, rfl⟩
    | exact absurd h.1 (by decide)
    | exact absurd h.2 (by decide)
    | (intro w; omega)
    | (exfalso; apply h; omega)

theorem cost_three_cp (n) (c : Int) {A : Cube n → Int} {t1 t2 t3 s1 s2 s3} (l1 : t1 < n) (l2 : t2 < n)
    (l3 : t3 < n) (e : ∀ u, A u = c * (lit n t1 s1 u + lit n t2 s2 u + lit n t3 s3 u - 1)) (u) :
    A (cp n u) = c - A u := by
  rw [e, e, lit_cp n _ _ _ l1, lit_cp n _ _ _ l2, lit_cp n _ _ _ l3]
  rw [show 1 - lit n t1 s1 u + (1 - lit n t2 s2 u) + (1 - lit n t3 s3 u) - 1
    = 1 - (lit n t1 s1 u + lit n t2 s2 u + lit n t3 s3 u - 1) by omega, Int.mul_sub, Int.mul_one]

/-- One pair of literals of a three-literal event never separates two such events. -/
theorem inside_pair (j : Nat) (c : Int) (hc : c ≠ 0) (P : Cube (j+5) → Nat) (A A' : Cube (j+5) → Int)
    (HA : Low (j+5) 2 A) (HA' : Low (j+5) 2 A') (C : Cost (j+5) c P A) (C' : Cost (j+5) c P A')
    (small : tot (j+5) P < 22 * 2^j) (w) (hw : cost c (A w) ≠ 0) (t1 t2 s1 s2) (l1 : t1 < j+5) (l2 : t2 < j+5)
    (off : ∀ u, cost c (A u) ≠ 0 → lit (j+5) t1 s1 u = lit (j+5) t2 s2 u)
    (sym : ∀ u, A' (cp _ u) = c - A' u) (u) (h : cost c (A' u) ≠ 0) :
    lit (j+5) t1 s1 u = lit (j+5) t2 s2 u := by
  by_cases eq : lit (j+5) t1 s1 u = lit (j+5) t2 s2 u
  · exact eq
  exfalso
  have L : ∀ a b, Low (j+5) 5 (fun v => cost c (A' v) * (lit (j+5) t1 a v * lit (j+5) t2 b v)) := by
    intro a b
    refine low_congr _ _ _ _ (fun v => ?_)
      (low_aff_mul _ 4 _ _ (low_lit _ t1 a) (low_aff_mul _ 3 _ _ (low_lit _ t2 b) (low_cost (c := c) HA')))
    rw [Int.mul_comm (cost c (A' v)), Int.mul_assoc]
  have b := outside j c hc P A A'
    (fun v => cost c (A' v) * (lit (j+5) t1 s1 v * lit (j+5) t2 (!s2) v))
    (fun v => cost c (A' v) * (lit (j+5) t1 (!s1) v * lit (j+5) t2 s2 v)) HA C C' small w hw (fun v => by
      rw [lit_not, lit_not]
      rcases lit_01 (j+5) t1 s1 v with x | x <;> rcases lit_01 (j+5) t2 s2 v with y | y <;> rw [x, y] <;>
        simp [ind_zero])
    (fun v hv => by
      rw [lit_not, lit_not, off v hv]
      rcases lit_01 (j+5) t2 s2 v with y | y <;> rw [y] <;> simp)
  have hcp : cost c (A' (cp _ u)) ≠ 0 := by rw [sym, cost_comp]; exact h
  have nz : ∀ a b v, cost c (A' v) ≠ 0 → lit (j+5) t1 a v = 1 → lit (j+5) t2 b v = 1 →
      cost c (A' v) * (lit (j+5) t1 a v * lit (j+5) t2 b v) ≠ 0 := by
    intro a b v h x y; rw [x, y, Int.mul_one, Int.mul_one]; exact h
  have ps := Nat.two_pow_pos j
  rcases lit_01 (j+5) t1 s1 u with x | x <;> rcases lit_01 (j+5) t2 s2 u with y | y
  · exact eq (x.trans y.symm)
  · have p := v_units j 5 0 _ rfl (L (!s1) s2) u (nz _ _ u h (by rw [lit_not, x]; rfl) y)
    have q := v_units j 5 0 _ rfl (L s1 (!s2)) (cp _ u)
      (nz _ _ _ hcp (by rw [lit_cp _ _ _ _ l1, x]; rfl) (by rw [lit_not, lit_cp _ _ _ _ l2, y]; rfl))
    omega
  · have p := v_units j 5 0 _ rfl (L s1 (!s2)) u (nz _ _ u h x (by rw [lit_not, y]; rfl))
    have q := v_units j 5 0 _ rfl (L (!s1) s2) (cp _ u)
      (nz _ _ _ hcp (by rw [lit_not, lit_cp _ _ _ _ l1, x]; rfl) (by rw [lit_cp _ _ _ _ l2, y]; rfl))
    omega
  · exact eq (x.trans y.symm)

theorem exc_low {n c A} (h : Exc3 n c A) : ∀ u, A (cp n u) = c - A u := by
  obtain ⟨t1, t2, t3, s1, s2, s3, l1, l2, l3, _, _, _, e⟩ := h
  exact cost_three_cp n c l1 l2 l3 e

/-- A three-literal event contains a point and its complement. -/
theorem exc3_point {n c A} (hc : c ≠ 0) (h : Exc3 n c A) : ∃ u, cost c (A u) ≠ 0 := by
  obtain ⟨t1, t2, t3, s1, s2, s3, l1, l2, l3, n1, n2, n3, e⟩ := h
  refine ⟨upd n t1 s1 (upd n t2 s2 (upd n t3 s3 (cz n))), ?_⟩
  rw [e, cost_three n c hc, lit_upd_same _ _ _ _ l1, lit_upd_ne _ _ _ _ _ _ n1.symm, lit_upd_same _ _ _ _ l2,
    lit_upd_ne _ _ _ _ _ _ n2.symm, lit_upd_ne _ _ _ _ _ _ n3.symm, lit_upd_same _ _ _ _ l3]
  exact ⟨rfl, rfl⟩

theorem exc2_point {n c A} (hc : c ≠ 0) (h : Exc2 n c A) : ∃ u, cost c (A u) ≠ 0 := by
  obtain ⟨t1, t2, s1, s2, l1, l2, n1, e⟩ := h
  refine ⟨upd n t1 s1 (upd n t2 s2 (cz n)), ?_⟩
  rw [e, lit_upd_same _ _ _ _ l1, lit_upd_ne _ _ _ _ _ _ n1.symm, lit_upd_same _ _ _ _ l2, ne_eq, cost_zero c _ hc]
  omega

theorem cost_two (n) (c : Int) (hc : c ≠ 0) (t1 t2 s1 s2 u) :
    cost c (c * (lit n t1 s1 u + lit n t2 s2 u)) ≠ 0 ↔ lit n t1 s1 u = 1 ∧ lit n t2 s2 u = 1 := by
  rw [ne_eq, cost_zero c _ hc]
  rcases lit_01 n t1 s1 u with x | x <;> rcases lit_01 n t2 s2 u with y | y <;> rw [x, y] <;>
    constructor <;> intro h <;>
    first
    | exact ⟨rfl, rfl⟩
    | exact absurd h.1 (by decide)
    | exact absurd h.2 (by decide)
    | (intro w; omega)
    | (exfalso; apply h; omega)

/-! ### Equal events come from equal splits -/
theorem lit_one {n t s u} : lit n t s u = 1 ↔ co n t u = s := by
  unfold lit
  constructor
  · intro h
    by_cases e : co n t u = s
    · exact e
    · rw [ite_eq_right e] at h; exact absurd h (by decide)
  · intro h; exact ite_eq_left h

theorem same_two (n) (c : Int) (hc : c ≠ 0) {t1 t2 s1 s2 r1 r2 b1 b2} (l1 : t1 < n) (l2 : t2 < n)
    (ne : t1 ≠ t2) (ne' : r1 ≠ r2)
    (ev : ∀ u, cost c (c * (lit n t1 s1 u + lit n t2 s2 u)) ≠ 0 ↔ cost c (c * (lit n r1 b1 u + lit n r2 b2 u)) ≠ 0)
    (u) : lit n r1 b1 u + lit n r2 b2 u = lit n t1 s1 u + lit n t2 s2 u := by
  have ev' : ∀ u, (lit n t1 s1 u = 1 ∧ lit n t2 s2 u = 1) ↔ (lit n r1 b1 u = 1 ∧ lit n r2 b2 u = 1) :=
    fun u => by rw [← cost_two n c hc, ← cost_two n c hc]; exact ev u
  obtain ⟨p, hp⟩ : ∃ p, p = upd n t1 s1 (upd n t2 s2 (cz n)) := ⟨_, rfl⟩
  have p1 : co n t1 p = s1 := by rw [hp]; exact co_upd_same _ _ _ _ l1
  have p2 : co n t2 p = s2 := by rw [hp, co_upd_ne _ _ _ _ _ ne.symm]; exact co_upd_same _ _ _ _ l2
  have q := (ev' p).1 ⟨lit_one.2 p1, lit_one.2 p2⟩
  have k1 : r1 = t1 ∨ r2 = t1 := by
    by_cases a : r1 = t1
    · exact Or.inl a
    by_cases b : r2 = t1
    · exact Or.inr b
    exfalso
    have := (ev' (upd n t1 (!s1) p)).2 (by rw [lit_upd_ne _ _ _ _ _ _ a, lit_upd_ne _ _ _ _ _ _ b]; exact q)
    rw [lit_upd_not _ _ _ _ l1] at this
    exact absurd this.1 (by decide)
  have k2 : r1 = t2 ∨ r2 = t2 := by
    by_cases a : r1 = t2
    · exact Or.inl a
    by_cases b : r2 = t2
    · exact Or.inr b
    exfalso
    have := (ev' (upd n t2 (!s2) p)).2 (by rw [lit_upd_ne _ _ _ _ _ _ a, lit_upd_ne _ _ _ _ _ _ b]; exact q)
    rw [lit_upd_not _ _ _ _ l2] at this
    exact absurd this.2 (by decide)
  have q1 := lit_one.1 q.1
  have q2 := lit_one.1 q.2
  rcases k1 with a | a
  · have b : r2 = t2 := by omega
    subst a b
    rw [← q1, ← q2, p1, p2]
  · have b : r1 = t2 := by omega
    subst a b
    rw [← q1, ← q2, p1, p2]; exact Int.add_comm _ _

theorem pick3 {t1 t2 t3 r1 r2 r3 : Nat} {x y z : Int} (g1 : r1 = t1 ∨ r1 = t2 ∨ r1 = t3)
    (g2 : r2 = t1 ∨ r2 = t2 ∨ r2 = t3) (g3 : r3 = t1 ∨ r3 = t2 ∨ r3 = t3) (n1 : t1 ≠ t2) (n2 : t1 ≠ t3)
    (n3 : t2 ≠ t3) (m1 : r1 ≠ r2) (m2 : r1 ≠ r3) (m3 : r2 ≠ r3) :
    (if r1 = t1 then x else if r1 = t2 then y else z) + (if r2 = t1 then x else if r2 = t2 then y else z)
      + (if r3 = t1 then x else if r3 = t2 then y else z) = x + y + z := by
  repeat' split
  all_goals omega

theorem same_three (n) (c : Int) (hc : c ≠ 0) {t1 t2 t3 s1 s2 s3 r1 r2 r3 b1 b2 b3} (l1 : t1 < n)
    (l2 : t2 < n) (l3 : t3 < n) (n1 : t1 ≠ t2) (n2 : t1 ≠ t3) (n3 : t2 ≠ t3) (m1 : r1 ≠ r2) (m2 : r1 ≠ r3)
    (m3 : r2 ≠ r3)
    (ev : ∀ u, cost c (c * (lit n t1 s1 u + lit n t2 s2 u + lit n t3 s3 u - 1)) ≠ 0 ↔
      cost c (c * (lit n r1 b1 u + lit n r2 b2 u + lit n r3 b3 u - 1)) ≠ 0) :
    (∀ u, lit n r1 b1 u + lit n r2 b2 u + lit n r3 b3 u = lit n t1 s1 u + lit n t2 s2 u + lit n t3 s3 u) ∨
    (∀ u, lit n r1 b1 u + lit n r2 b2 u + lit n r3 b3 u = 3 - (lit n t1 s1 u + lit n t2 s2 u + lit n t3 s3 u)) := by
  have ev' : ∀ u, (lit n t1 s1 u = lit n t2 s2 u ∧ lit n t1 s1 u = lit n t3 s3 u) ↔
      (lit n r1 b1 u = lit n r2 b2 u ∧ lit n r1 b1 u = lit n r3 b3 u) :=
    fun u => by rw [← cost_three n c hc, ← cost_three n c hc]; exact ev u
  obtain ⟨p, hp⟩ : ∃ p, p = upd n t1 s1 (upd n t2 s2 (upd n t3 s3 (cz n))) := ⟨_, rfl⟩
  have p1 : co n t1 p = s1 := by rw [hp]; exact co_upd_same _ _ _ _ l1
  have p2 : co n t2 p = s2 := by rw [hp, co_upd_ne _ _ _ _ _ n1.symm]; exact co_upd_same _ _ _ _ l2
  have p3 : co n t3 p = s3 := by
    rw [hp, co_upd_ne _ _ _ _ _ n2.symm, co_upd_ne _ _ _ _ _ n3.symm]; exact co_upd_same _ _ _ _ l3
  have o1 := lit_one.2 p1
  have o2 := lit_one.2 p2
  have o3 := lit_one.2 p3
  have q := (ev' p).1 ⟨o1.trans o2.symm, o1.trans o3.symm⟩
  have hit : ∀ t s, ¬ (lit n t1 s1 (upd n t s p) = lit n t2 s2 (upd n t s p) ∧
      lit n t1 s1 (upd n t s p) = lit n t3 s3 (upd n t s p)) → r1 = t ∨ r2 = t ∨ r3 = t := by
    intro t s out
    by_cases a : r1 = t
    · exact Or.inl a
    by_cases b : r2 = t
    · exact Or.inr (Or.inl b)
    by_cases d : r3 = t
    · exact Or.inr (Or.inr d)
    exact absurd ((ev' (upd n t s p)).2 (by
      rw [lit_upd_ne _ _ _ _ _ _ a, lit_upd_ne _ _ _ _ _ _ b, lit_upd_ne _ _ _ _ _ _ d]; exact q)) out
  have k1 := hit t1 (!s1) (by
    rw [lit_upd_not _ _ _ _ l1, lit_upd_ne _ _ _ _ _ _ n1.symm, o2]; exact fun h => absurd h.1 (by decide))
  have k2 := hit t2 (!s2) (by
    rw [lit_upd_not _ _ _ _ l2, lit_upd_ne _ _ _ _ _ _ n1, o1]; exact fun h => absurd h.1 (by decide))
  have k3 := hit t3 (!s3) (by
    rw [lit_upd_not _ _ _ _ l3, lit_upd_ne _ _ _ _ _ _ n2, o1]; exact fun h => absurd h.2 (by decide))
  -- every literal of the second event is, up to one common sign, a literal of the first
  have conv : ∀ r b, (r = t1 ∨ r = t2 ∨ r = t3) → ∀ e : Bool, co n r p = (b ^^ e) →
      ∀ u, lit n r b u = (if r = t1 then (if e then 1 - lit n t1 s1 u else lit n t1 s1 u)
        else if r = t2 then (if e then 1 - lit n t2 s2 u else lit n t2 s2 u)
        else (if e then 1 - lit n t3 s3 u else lit n t3 s3 u)) := by
    intro r b hr e hb u
    have fin : ∀ t s, co n t p = s → r = t → lit n r b u = (if e then 1 - lit n t s u else lit n t s u) := by
      intro t s ps rt
      subst rt
      rw [ps] at hb
      cases e
      · rw [Bool.xor_false] at hb; rw [hb]; rfl
      · rw [Bool.xor_true] at hb; rw [hb, lit_not]
        show _ = 1 - (1 - _)
        omega
    by_cases a : r = t1
    · rw [ite_eq_left a]; exact fin t1 s1 p1 a
    · rw [ite_eq_right a]
      by_cases a' : r = t2
      · rw [ite_eq_left a']; exact fin t2 s2 p2 a'
      · rw [ite_eq_right a']; exact fin t3 s3 p3 (by omega)
  have g1 : r1 = t1 ∨ r1 = t2 ∨ r1 = t3 := by omega
  have g2 : r2 = t1 ∨ r2 = t2 ∨ r2 = t3 := by omega
  have g3 : r3 = t1 ∨ r3 = t2 ∨ r3 = t3 := by omega
  have sgn : ∀ r b, lit n r b p = 1 ∨ lit n r b p = 0 → ∃ e : Bool, co n r p = (b ^^ e) ∧
      (e = true ↔ lit n r b p = 0) := by
    intro r b _
    refine ⟨b ^^ co n r p, ?_, ?_⟩
    · cases b <;> cases co n r p <;> rfl
    · unfold lit; cases b <;> cases co n r p <;> decide
  obtain ⟨e1, x1, y1⟩ := sgn r1 b1 (lit_01 n r1 b1 p).symm
  obtain ⟨e2, x2, y2⟩ := sgn r2 b2 (lit_01 n r2 b2 p).symm
  obtain ⟨e3, x3, y3⟩ := sgn r3 b3 (lit_01 n r3 b3 p).symm
  have e12 : e2 = e1 := by
    rw [← q.1] at y2
    cases e1 <;> cases e2
    · rfl
    · exact absurd (y1.2 (y2.1 rfl)) (by decide)
    · exact absurd (y2.2 (y1.1 rfl)) (by decide)
    · rfl
  have e13 : e3 = e1 := by
    rw [← q.2] at y3
    cases e1 <;> cases e3
    · rfl
    · exact absurd (y1.2 (y3.1 rfl)) (by decide)
    · exact absurd (y3.2 (y1.1 rfl)) (by decide)
    · rfl
  rw [e12] at x2
  rw [e13] at x3
  have c1 := conv r1 b1 g1 e1 x1
  have c2 := conv r2 b2 g2 e1 x2
  have c3 := conv r3 b3 g3 e1 x3
  cases e1
  · left
    intro u
    rw [c1, c2, c3]
    simp only [Bool.false_eq_true, ite_false]
    rw [pick3 g1 g2 g3 n1 n2 n3 m1 m2 m3]
  · right
    intro u
    rw [c1, c2, c3]
    simp only [ite_true]
    rw [pick3 g1 g2 g3 n1 n2 n3 m1 m2 m3]; omega

/-- **Coincidence of exceptional splits.** Below 11/8 of the parity count, any two exceptional
splits are equal or complementary. -/
theorem agree (j : Nat) (c : Int) (hc : c ≠ 0) (P : Cube (j+5) → Nat) (A A' : Cube (j+5) → Int)
    (HA : Low (j+5) 2 A) (HA' : Low (j+5) 2 A') (C : Cost (j+5) c P A) (C' : Cost (j+5) c P A')
    (small : tot (j+5) P < 22 * 2^j) (E : Exc (j+5) c A) (E' : Exc (j+5) c A') :
    (∀ u, A' u = A u) ∨ (∀ u, A' u = c - A u) := by
  have norm : ∀ A : Cube (j+5) → Int, Low (j+5) 2 A → Cost (j+5) c P A → Exc (j+5) c A →
      ∃ B : Cube (j+5) → Int, Low (j+5) 2 B ∧ Cost (j+5) c P B ∧ (Exc2 (j+5) c B ∨ Exc3 (j+5) c B) ∧
        ((∀ u, A u = B u) ∨ ∀ u, A u = c - B u) := by
    intro A HA C E
    rcases E with E | E | E
    · exact ⟨A, HA, C, Or.inl E, Or.inl fun _ => rfl⟩
    · exact ⟨fun u => c - A u, low_one_sub c HA, fun u => by rw [cost_comp]; exact C u, Or.inl E,
        Or.inr fun u => by show A u = c - (c - A u); omega⟩
    · exact ⟨A, HA, C, Or.inr E, Or.inl fun _ => rfl⟩
  have core : ∀ B B' : Cube (j+5) → Int, Low (j+5) 2 B → Low (j+5) 2 B' → Cost (j+5) c P B →
      Cost (j+5) c P B' → (Exc2 (j+5) c B ∨ Exc3 (j+5) c B) → (Exc2 (j+5) c B' ∨ Exc3 (j+5) c B') →
      (∀ u, B' u = B u) ∨ (∀ u, B' u = c - B u) := by
    have mixed : ∀ B B' : Cube (j+5) → Int, Low (j+5) 2 B → Low (j+5) 2 B' → Cost (j+5) c P B →
        Cost (j+5) c P B' → Exc2 (j+5) c B → Exc3 (j+5) c B' → False := by
      intro B B' H H' K K' ⟨t1, t2, s1, s2, l1, l2, ne, e⟩ F
      obtain ⟨u, hu⟩ := exc3_point hc F
      have i := inside_two j c hc P B B' H H' K K' small l1 l2 ne e
      have a := i u hu
      have b := i (cp _ u) (by rw [exc_low F, cost_comp]; exact hu)
      rw [e, cost_two _ c hc] at a b
      rw [lit_cp _ _ _ _ l1, a.1] at b
      exact absurd b.1 (by decide)
    intro B B' H H' K K' F F'
    rcases F with F | F <;> rcases F' with F' | F'
    · obtain ⟨t1, t2, s1, s2, l1, l2, ne, e⟩ := F
      obtain ⟨r1, r2, b1, b2, l1', l2', ne', e'⟩ := F'
      left
      intro u
      rw [e, e', same_two (j+5) c hc l1 l2 ne ne' (fun u => ?_)]
      rw [← e, ← e']
      exact ⟨inside_two j c hc P B' B H' H K' K small l1' l2' ne' e' u,
        inside_two j c hc P B B' H H' K K' small l1 l2 ne e u⟩
    · exact (mixed B B' H H' K K' F F').elim
    · exact (mixed B' B H' H K' K F' F).elim
    · obtain ⟨w, hw⟩ := exc3_point hc F
      obtain ⟨w', hw'⟩ := exc3_point hc F'
      have sy := exc_low F
      have sy' := exc_low F'
      obtain ⟨t1, t2, t3, s1, s2, s3, l1, l2, l3, n1, n2, n3, e⟩ := F
      obtain ⟨r1, r2, r3, b1, b2, b3, l1', l2', l3', m1, m2, m3, e'⟩ := F'
      have on : ∀ u, cost c (B u) ≠ 0 → _ := fun u h => (cost_three _ c hc t1 t2 t3 s1 s2 s3 u).1 (by rwa [← e])
      have on' : ∀ u, cost c (B' u) ≠ 0 → _ := fun u h => (cost_three _ c hc r1 r2 r3 b1 b2 b3 u).1 (by rwa [← e'])
      have sm := same_three (j+5) c hc l1 l2 l3 n1 n2 n3 m1 m2 m3 (fun u => by
        rw [← e, ← e']
        constructor
        · intro h
          rw [e', cost_three _ c hc]
          exact ⟨inside_pair j c hc P B' B H' H K' K small w' hw' r1 r2 b1 b2 l1' l2' (fun u h => (on' u h).1) sy u h,
            inside_pair j c hc P B' B H' H K' K small w' hw' r1 r3 b1 b3 l1' l3' (fun u h => (on' u h).2) sy u h⟩
        · intro h
          rw [e, cost_three _ c hc]
          exact ⟨inside_pair j c hc P B B' H H' K K' small w hw t1 t2 s1 s2 l1 l2 (fun u h => (on u h).1) sy' u h,
            inside_pair j c hc P B B' H H' K K' small w hw t1 t3 s1 s3 l1 l3 (fun u h => (on u h).2) sy' u h⟩)
      rcases sm with sm | sm
      · left; intro u; rw [e, e', sm]
      · right; intro u; rw [e, e', sm]
        rw [show 3 - (lit (j+5) t1 s1 u + lit (j+5) t2 s2 u + lit (j+5) t3 s3 u) - 1
          = 1 - (lit (j+5) t1 s1 u + lit (j+5) t2 s2 u + lit (j+5) t3 s3 u - 1) by omega, Int.mul_sub,
          Int.mul_one]
  obtain ⟨B, H, K, F, r⟩ := norm A HA C E
  obtain ⟨B', H', K', F', r'⟩ := norm A' HA' C' E'
  rcases core B B' H H' K K' F F' with g | g <;> rcases r with r | r <;> rcases r' with r' | r'
  · left; intro u; rw [r, r', g]
  · right; intro u; rw [r, r', g]
  · right; intro u; rw [r, r', g]; omega
  · left; intro u; rw [r, r', g]
  · right; intro u; rw [r, r', g]
  · left; intro u; rw [r, r', g]; omega
  · left; intro u; rw [r, r', g]
  · right; intro u; rw [r, r', g]

end I2
