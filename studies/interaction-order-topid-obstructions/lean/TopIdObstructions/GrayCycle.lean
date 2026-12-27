import TopIdObstructions.TwoLabel
import TopIdObstructions.Repair
/-
Theorem 4, second half. A certificate on the m-cube has at most 2^(m-k) active tokens. The reflected
Gray cycle uses exactly 2^(m-k) tokens, no order-k scores fit it, and deleting any one corner makes it
fit. Here m = k+r and points are pairs (g, w) with g on the Gray cycle of the r-cube and w in the k-cube.
-/
namespace I2

/-! ### The token bound -/
section Token
variable {ι : Type}

theorem wins_total (lab : (ι → Bool) → Nat) (N : Nat) : ∀ P : List (ι → Bool),
    sumN N (fun i => ((P.filter (wins lab i)).length : Int)) ≤ P.length
  | [] => by
      have : ∀ n, sumN n (fun _ => ((0 : Nat) : Int)) = 0 := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => show sumN n _ + ((0 : Nat) : Int) = 0; rw [ih]; rfl
      exact Int.le_of_eq (this N)
  | x :: P => by
      have h := wins_total lab N P
      have e : sumN N (fun i => (((x :: P).filter (wins lab i)).length : Int))
          = sumN N (fun i => 1 * ((P.filter (wins lab i)).length : Int) + 1 * (if i = lab x then 1 else 0)) := by
        refine sumN_congr N (fun i _ => ?_)
        by_cases c : i = lab x
        · rw [ite_eq_left c, List.filter_cons_of_pos (p := wins lab i) (decide_eq_true c.symm), List.length_cons]; omega
        · rw [ite_eq_right c, List.filter_cons_of_neg (p := wins lab i) (by intro z; exact c (of_decide_eq_true z).symm)]; omega
      rw [e, sumN_lin, sumN_delta, List.length_cons]
      split <;> omega

/-- **Theorem 4, token law.** If every one of N tokens is active in a certificate on at most 2^m
observations, then N ≤ 2^(m-k). -/
theorem token_law {k m N} (hk : k ≤ m) {P : List (ι → Bool)} (H : Apt P) (size : P.length ≤ 2^m)
    {lab : (ι → Bool) → Nat} {μ} (C : Cert k N P lab μ) (act : ∀ i, i < N → ∃ x ∈ P, μ i x ≠ 0) : N ≤ 2^(m-k) := by
  have each : ∀ i, i < N → 2^k ≤ (P.filter (wins lab i)).length := fun i hi => by
    obtain ⟨x, hx, nz⟩ := act i hi
    have ne : arrOn P (μ i) ≠ [] := fun e => by
      have m : (μ i x, x) ∈ arrOn P (μ i) := mem_arrOn.2 ⟨hx, rfl, nz⟩
      rw [e] at m; exact List.not_mem_nil m
    exact Nat.le_trans (one_sided k _ (arrOn_good H _) ne (C.ann i hi)) (pos_le_wins (C.sign i hi))
  have low : ∀ n, n ≤ N → ((n * 2^k : Nat) : Int) ≤ sumN n (fun i => ((P.filter (wins lab i)).length : Int)) := by
    intro n
    induction n with
    | zero => intro _; rw [Nat.zero_mul]; exact Int.le_refl 0
    | succ n ih =>
      intro hn
      have a := ih (by omega)
      have b := each n (by omega)
      show _ ≤ sumN n (fun i => ((P.filter (wins lab i)).length : Int)) + ((P.filter (wins lab n)).length : Int)
      rw [Nat.succ_mul]; omega
  have a := low N (Nat.le_refl N)
  have b := wins_total lab N P
  have c : N * 2^k ≤ 2^(m-k) * 2^k := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hk]; omega
  exact Nat.le_of_mul_le_mul_right c (Nat.two_pow_pos k)

/-- Different points with m bits number at most 2^m. -/
theorem cube_size {m} {P : List (Nat → Bool)} (H : Apt P) (inC : ∀ x ∈ P, ∃ u : Cube m, x = pt m u) : P.length ≤ 2^m := by
  have := sub_length P ((allc m).map (pt m)) (H.imp (fun ⟨i, h⟩ e => h (congrFun e i))) (fun x hx => by
    obtain ⟨u, e⟩ := inC x hx
    exact List.mem_map.2 ⟨u, mem_allc m u, e.symm⟩)
  rwa [List.length_map, allc_length] at this
end Token

/-! ### The reflected Gray cycle -/
def gray : (r : Nat) → Nat → Cube r
  | 0, _ => ()
  | r+1, i => if i < 2^r then (false, gray r i) else (true, gray r (2^(r+1) - 1 - i))
def idx : (r : Nat) → Cube r → Nat
  | 0, _ => 0
  | r+1, g => if g.1 then 2^(r+1) - 1 - idx r g.2 else idx r g.2

theorem gray_lo {r i} (h : i < 2^r) : gray (r+1) i = (false, gray r i) := ite_eq_left h
theorem gray_hi {r i} (h : ¬ i < 2^r) : gray (r+1) i = (true, gray r (2^(r+1) - 1 - i)) := ite_eq_right h

theorem idx_lt : ∀ r (g : Cube r), idx r g < 2^r
  | 0, _ => Nat.one_pos
  | r+1, (b, g) => by
      have h := idx_lt r g
      have p : 2^(r+1) = 2 * 2^r := by rw [Nat.pow_succ]; omega
      cases b
      · show idx r g < _; omega
      · show 2^(r+1) - 1 - idx r g < _; omega

theorem gray_idx : ∀ r (g : Cube r), gray r (idx r g) = g
  | 0, () => rfl
  | r+1, (b, g) => by
      have h := idx_lt r g
      have p : 2^(r+1) = 2 * 2^r := by rw [Nat.pow_succ]; omega
      cases b
      · show gray (r+1) (idx r g) = _
        rw [gray_lo h, gray_idx r g]
      · show gray (r+1) (2^(r+1) - 1 - idx r g) = _
        rw [gray_hi (by omega), show 2^(r+1) - 1 - (2^(r+1) - 1 - idx r g) = idx r g by omega, gray_idx r g]

theorem idx_gray : ∀ r i, i < 2^r → idx r (gray r i) = i
  | 0, i, h => by have h : i < 1 := h; show 0 = i; omega
  | r+1, i, h => by
      have p : 2^(r+1) = 2 * 2^r := by rw [Nat.pow_succ]; omega
      by_cases c : i < 2^r
      · rw [gray_lo c]; exact idx_gray r i c
      · rw [gray_hi c]
        show 2^(r+1) - 1 - idx r (gray r (2^(r+1) - 1 - i)) = i
        rw [idx_gray r _ (by omega)]; omega

/-- Points that differ in exactly the bit t. -/
def Flip (r t : Nat) (g g' : Cube r) : Prop :=
  t < r ∧ co r t g ≠ co r t g' ∧ ∀ t', t' ≠ t → co r t' g = co r t' g'

theorem Flip.symm {r t g g'} (h : Flip r t g g') : Flip r t g' g :=
  ⟨h.1, fun e => h.2.1 e.symm, fun t' n => (h.2.2 t' n).symm⟩

theorem flip_head {r} (b b' : Bool) (g : Cube r) (h : b ≠ b') : Flip (r+1) 0 (b, g) (b', g) :=
  ⟨Nat.succ_pos r, h, fun t' n => by
    match t', n with
    | 0, n => exact absurd rfl n
    | _+1, _ => rfl⟩

theorem flip_tail {r t} (b : Bool) {g g' : Cube r} (h : Flip r t g g') : Flip (r+1) (t+1) (b, g) (b, g') :=
  ⟨Nat.succ_lt_succ h.1, h.2.1, fun t' n => by
    match t', n with
    | 0, _ => rfl
    | s+1, n => exact h.2.2 s (fun e => n (congrArg Nat.succ e))⟩

theorem gray_step : ∀ r i, i + 1 < 2^r → ∃ t, Flip r t (gray r i) (gray r (i+1))
  | 0, i, h => absurd h (show ¬ i + 1 < 1 by omega)
  | r+1, i, h => by
      have p : 2^(r+1) = 2 * 2^r := by rw [Nat.pow_succ]; omega
      by_cases a : i + 1 < 2^r
      · obtain ⟨t, f⟩ := gray_step r i a
        rw [gray_lo a, gray_lo (by omega)]
        exact ⟨t+1, flip_tail false f⟩
      · by_cases b : i < 2^r
        · rw [gray_lo b, gray_hi a, show 2^(r+1) - 1 - (i+1) = i by omega]
          exact ⟨0, flip_head _ _ _ (by decide)⟩
        · obtain ⟨t, f⟩ := gray_step r (2^(r+1) - 1 - (i+1)) (by omega)
          rw [show 2^(r+1) - 1 - (i+1) + 1 = 2^(r+1) - 1 - i by omega] at f
          rw [gray_hi a, gray_hi b]
          exact ⟨t+1, flip_tail true f.symm⟩

/-- Cyclic successor on 2^r indices, and its inverse. -/
def nxt (r i : Nat) : Nat := if i + 1 < 2^r then i + 1 else 0
def prv (r i : Nat) : Nat := if i = 0 then 2^r - 1 else i - 1

theorem nxt_lt (r i) : nxt r i < 2^r := by
  have := Nat.two_pow_pos r
  unfold nxt; split <;> omega
theorem prv_lt {r i} (h : i < 2^r) : prv r i < 2^r := by unfold prv; split <;> omega
theorem prv_nxt {r i} (h : i < 2^r) : prv r (nxt r i) = i := by
  unfold nxt
  by_cases c : i + 1 < 2^r
  · rw [ite_eq_left c]; unfold prv; rw [ite_eq_right (by omega)]; omega
  · rw [ite_eq_right c]; unfold prv; rw [ite_eq_left rfl]; omega
theorem nxt_prv {r i} (h : i < 2^r) : nxt r (prv r i) = i := by
  unfold prv
  by_cases c : i = 0
  · rw [ite_eq_left c]; unfold nxt; rw [ite_eq_right (by omega)]; exact c.symm
  · rw [ite_eq_right c]; unfold nxt; rw [ite_eq_left (by omega)]; omega
theorem prv_ne {r i} (hr : 1 ≤ r) (h : i < 2^r) : prv r i ≠ i := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have := Nat.two_pow_pos s
  have p : 2^(s+1) = 2 * 2^s := by rw [Nat.pow_succ]; omega
  unfold prv; split <;> omega

/-- The code closes up: successive points, cyclically, differ in one bit. -/
theorem gray_cycle (r i) (hr : 1 ≤ r) (h : i < 2^r) : ∃ t, Flip r t (gray r i) (gray r (nxt r i)) := by
  unfold nxt
  by_cases c : i + 1 < 2^r
  · rw [ite_eq_left c]; exact gray_step r i c
  · rw [ite_eq_right c]
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    have p : 2^(s+1) = 2 * 2^s := by rw [Nat.pow_succ]; omega
    have := Nat.two_pow_pos s
    rw [gray_hi (by omega), gray_lo this, show 2^(s+1) - 1 - i = 0 by omega]
    exact ⟨0, flip_head _ _ _ (by decide)⟩

/-! ### Points of the m-cube and functions of low degree -/
/-- The point (g, w) of the (k+r)-cube. -/
def join (k : Nat) : (r : Nat) → Cube r → Cube k → Cube (k+r)
  | 0, _, w => w
  | r+1, g, w => (g.1, join k r g.2 w)
def gp (k : Nat) : (r : Nat) → Cube (k+r) → Cube r
  | 0, _ => ()
  | r+1, x => (x.1, gp k r x.2)
def wp (k : Nat) : (r : Nat) → Cube (k+r) → Cube k
  | 0, x => x
  | r+1, x => wp k r x.2

theorem gp_join (k) : ∀ r g w, gp k r (join k r g w) = g
  | 0, (), _ => rfl
  | r+1, (b, g), w => by show (b, gp k r (join k r g w)) = _; rw [gp_join k r g w]
theorem wp_join (k) : ∀ r g w, wp k r (join k r g w) = w
  | 0, _, _ => rfl
  | r+1, (_, g), w => wp_join k r g w
theorem join_eta (k) : ∀ r (x : Cube (k+r)), join k r (gp k r x) (wp k r x) = x
  | 0, _ => rfl
  | r+1, (b, x) => by show (b, join k r (gp k r x) (wp k r x)) = _; rw [join_eta k r x]

/-- Fixing the cycle bits keeps the degree. -/
theorem low_fix (k s) : ∀ r (f : Cube (k+r) → Int), Low (k+r) s f → ∀ g, Low k s (fun w => f (join k r g w))
  | 0, _, H, _ => H
  | r+1, f, H, (b, g) => by
      match s, H with
      | 0, H => exact (low_zero k _).2 (fun w => (low_zero _ f).1 H _)
      | s+1, H =>
        cases b
        · exact low_fix k (s+1) r _ H.1 g
        · exact low_fix k (s+1) r _ (low_true (k+r) s f H) g

/-- **Face identity.** For a function of degree at most k the alternating sum over the last k bits does
not change along an edge of the cycle. Both ends form a (k+1)-face. -/
theorem face (k) : ∀ r (f : Cube (k+r) → Int), Low (k+r) (k+1) f → ∀ t g g', Flip r t g g' →
    alt k (fun w => f (join k r g w)) = alt k (fun w => f (join k r g' w))
  | 0, _, _, _, _, _, h => absurd h.1 (Nat.not_lt_zero _)
  | r+1, f, H, 0, (b, g), (b', g'), h => by
      have e : g = g' := cube_ext r g g' (fun t _ => h.2.2 (t+1) (Nat.succ_ne_zero t))
      subst e
      have D := alt_low k _ (low_fix k k r _ H.2 g)
      rw [alt_sub k (fun w => f (true, join k r g w)) (fun w => f (false, join k r g w))] at D
      have bb : b ≠ b' := h.2.1
      cases b <;> cases b'
      · exact absurd rfl bb
      · show alt k (fun w => f (false, join k r g w)) = alt k (fun w => f (true, join k r g w)); omega
      · show alt k (fun w => f (true, join k r g w)) = alt k (fun w => f (false, join k r g w)); omega
      · exact absurd rfl bb
  | r+1, f, H, t+1, (b, g), (b', g'), h => by
      have e : b = b' := h.2.2 0 (fun e => Nat.succ_ne_zero t e.symm)
      subst e
      have hf : Flip r t g g' := ⟨Nat.lt_of_succ_lt_succ h.1, h.2.1, fun t' n => h.2.2 (t'+1) (fun e => n (Nat.succ.inj e))⟩
      cases b
      · exact face k r _ H.1 t g g' hf
      · exact face k r _ (low_true (k+r) k f H) t g g' hf

theorem low_poly_sum (n k : Nat) : ∀ p : Poly Nat, Order k p → Low n (k+1) (fun u => ev p (pt n u))
  | [], _ => low_congr n _ (fun _ => 0) _ (fun _ => rfl) (by
      have := low_up (low_fun_const n 0) k; rwa [Nat.add_comm] at this)
  | m :: p, h => by
      have a := cube_mon n 1 (fun _ => 1) (low_fun_const n 1) m.2
      obtain ⟨i, hi⟩ : ∃ i, k + 1 = 1 + m.2.length + i := ⟨k - m.2.length, by have := h m (.head _); omega⟩
      have a := low_up a i
      rw [← hi] at a
      refine low_congr n _ _ _ (fun u => ?_) (low_lin n (k+1) m.1 1 _ _ a (low_poly_sum n k p (fun x hx => h x (.tail _ hx))))
      rw [ev_cons, Int.one_mul, Int.one_mul]

theorem alt_pos : ∀ n (f : Cube n → Int), (∀ u, 0 < chi n u * f u) → 0 < alt n f
  | 0, f, h => by have := h (); rwa [show chi 0 () = 1 from rfl, Int.one_mul] at this
  | n+1, f, h => by
      have a := alt_pos n (fun u => f (false, u)) (fun u => h (false, u))
      have b := alt_pos n (fun u => - f (true, u)) (fun u => by
        have : 0 < - chi n u * f (true, u) := h (true, u)
        rw [Int.neg_mul] at this
        rw [Int.mul_neg]; exact this)
      rw [alt_neg n (fun u => f (true, u))] at b
      simp only [alt]; omega

/-! ### No scores fit the cycle -/
/-- Winner at (g_i, w): token i when w has even parity, the previous token otherwise. -/
def win (r k i : Nat) (w : Cube k) : Nat := if chi k w = 1 then i else prv r i

/-- Every one of the 2^r tokens wins a corner, so all of them occur in the table. -/
theorem win_start (r k i : Nat) : win r k i (cz k) = i := ite_eq_left (chi_cz k)

/-- Scores are strictly correct at the i-th cycle point with free bits w. -/
def Fits (r k : Nat) (s : Nat → Poly Nat) (i : Nat) (w : Cube k) : Prop :=
  ∀ j, j < 2^r → j ≠ win r k i w →
    ev (s j) (pt (k+r) (join k r (gray r i) w)) < ev (s (win r k i w)) (pt (k+r) (join k r (gray r i) w))

/-- **Theorem 4, sharpness: the full Gray table has no order-k scores.** It has 2^(m-k) tokens. -/
theorem gray_blocks (r k : Nat) (hr : 1 ≤ r) (s : Nat → Poly Nat) (ord : ∀ j, j < 2^r → Order k (s j)) :
    ¬ ∀ i, i < 2^r → ∀ w, Fits r k s i w := by
  intro fit
  have edge : ∀ j, j < 2^r → alt k (fun w => ev (s j) (pt (k+r) (join k r (gray r j) w)))
      = alt k (fun w => ev (s j) (pt (k+r) (join k r (gray r (nxt r j)) w))) := fun j hj => by
    obtain ⟨t, h⟩ := gray_cycle r j hr hj
    exact face k r _ (low_poly_sum (k+r) k (s j) (ord j hj)) t _ _ h
  have gap : ∀ i, i < 2^r → alt k (fun w => ev (s (prv r i)) (pt (k+r) (join k r (gray r i) w)))
      < alt k (fun w => ev (s i) (pt (k+r) (join k r (gray r i) w))) := fun i hi => by
    have := alt_pos k (fun w => ev (s i) (pt (k+r) (join k r (gray r i) w)) - ev (s (prv r i)) (pt (k+r) (join k r (gray r i) w)))
      (fun w => by
        have f := fit i hi w
        unfold Fits win at f
        rcases chi_sq k w with e | e
        · rw [ite_eq_left e] at f
          have := f (prv r i) (prv_lt hi) (prv_ne hr hi)
          rw [e]; omega
        · rw [ite_eq_right (by rw [e]; decide)] at f
          have := f i hi (fun x => prv_ne hr hi x.symm)
          rw [e]; omega)
    rw [alt_sub k (fun w => ev (s i) (pt (k+r) (join k r (gray r i) w)))] at this
    omega
  have inc : ∀ i, i < 2^r → 0 < i → alt k (fun w => ev (s 0) (pt (k+r) (join k r (gray r 0) w)))
      < alt k (fun w => ev (s i) (pt (k+r) (join k r (gray r i) w))) := by
    intro i
    induction i with
    | zero => intro _ h; exact absurd h (Nat.lt_irrefl 0)
    | succ i ih =>
      intro hi _
      have a := gap (i+1) hi
      have b := edge i (by omega)
      rw [show prv r (i+1) = i from ite_eq_right (Nat.succ_ne_zero i)] at a
      rw [show nxt r i = i + 1 from ite_eq_left hi] at b
      by_cases z : i = 0
      · rw [z] at a b ⊢; omega
      · have := ih (by omega) (by omega); omega
  have p : 1 < 2^r := by
    obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
    have := Nat.two_pow_pos q
    rw [Nat.pow_succ]; omega
  have a := gap 0 (Nat.two_pow_pos r)
  have l := prv_lt (Nat.two_pow_pos r)
  have b := edge (prv r 0) l
  rw [nxt_prv (Nat.two_pow_pos r)] at b
  have pz : prv r 0 = 2^r - 1 := ite_eq_left rfl
  have := inc (prv r 0) l (by omega)
  omega

/-! ### Building polynomials -/
def shiftP (p : Poly Nat) : Poly Nat := p.map (fun m => (m.1, m.2.map (· + 1)))

theorem mon_shift {n} (b : Bool) (u : Cube n) : ∀ S : List Nat, mon (S.map (· + 1)) (pt (n+1) (b, u)) = mon S (pt n u)
  | [] => rfl
  | i :: S => by
      show (if co n i u then 1 else 0) * mon (S.map (· + 1)) (pt (n+1) (b, u)) = (if co n i u then 1 else 0) * _
      rw [mon_shift b u S]

theorem ev_shift {n} (b : Bool) (u : Cube n) : ∀ p : Poly Nat, ev (shiftP p) (pt (n+1) (b, u)) = ev p (pt n u)
  | [] => rfl
  | m :: p => by
      show ev ((m.1, m.2.map (· + 1)) :: shiftP p) _ = _
      rw [ev_cons, ev_cons, ev_shift b u p]
      show m.1 * mon (m.2.map (· + 1)) _ + _ = _
      rw [mon_shift]

/-- Every function of degree at most k on the cube is an order-k polynomial with integer coefficients. -/
theorem low_poly : ∀ n k (f : Cube n → Int), Low n (k+1) f → ∃ p : Poly Nat, Order k p ∧ ∀ u, ev p (pt n u) = f u
  | 0, k, f, _ => ⟨[(f (), [])], fun m hm => by
      rcases List.mem_cons.1 hm with e | h
      · rw [e]; exact Nat.zero_le k
      · exact absurd h List.not_mem_nil, fun () => by
      show f () * 1 + 0 = f (); omega⟩
  | n+1, 0, f, H => by
      have c := low_const (n+1) f H
      refine ⟨[(f (cz (n+1)), [])], fun m hm => ?_, fun u => ?_⟩
      · rcases List.mem_cons.1 hm with e | h
        · rw [e]; exact Nat.le_refl 0
        · exact absurd h List.not_mem_nil
      · show f (cz (n+1)) * 1 + 0 = f u
        rw [c u (cz (n+1))]; omega
  | n+1, k+1, f, H => by
      obtain ⟨p, op, hp⟩ := low_poly n (k+1) _ H.1
      obtain ⟨q, oq, hq⟩ := low_poly n k _ H.2
      refine ⟨shiftP p ++ pmul [(1, [0])] (shiftP q), fun m hm => ?_, fun (b, u) => ?_⟩
      · rcases List.mem_append.1 hm with h | h
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
          show (a.2.map _).length ≤ _
          rw [List.length_map]; exact op a ha
        · obtain ⟨a, ha, c, hc, e⟩ := mem_pmul h
          obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
          have := oq d hd
          have l : ∀ a ∈ ([(1, [0])] : Poly Nat), a.2.length = 1 := by decide
          have := l a ha
          rw [show (d.1, d.2.map (· + 1)).2.length = d.2.length from List.length_map _] at e
          omega
      · have x : ev [((1 : Int), [0])] (pt (n+1) (b, u)) = if b then 1 else 0 := by
          cases b <;> rfl
        rw [ev_append, ev_pmul, ev_shift, ev_shift, hp, hq, x]
        cases b
        · show f (false, u) + 0 * _ = _
          rw [Int.zero_mul, Int.add_zero]
        · show f (false, u) + 1 * (f (true, u) - f (false, u)) = _
          omega

/-- Converse of the vanishing rule: zero alternating sum means degree below n. -/
theorem low_top : ∀ n (f : Cube n → Int), Low n (n+1) f
  | 0, _ => trivial
  | n+1, _ => ⟨low_mono n (n+1) _ (low_top n _), low_top n _⟩
theorem low_of_alt : ∀ n (f : Cube n → Int), alt n f = 0 → Low n n f
  | 0, f, h => fun () => h
  | n+1, f, h => ⟨low_top n _, low_of_alt n _ (by
      rw [alt_sub n (fun x => f (true, x)) (fun x => f (false, x))]
      simp only [alt] at h; omega)⟩

/-- Functions of the free bits only. -/
theorem low_free (k s) (h : Cube k → Int) (H : Low k (s+1) h) : ∀ r, Low (k+r) (s+1) (fun x => h (wp k r x))
  | 0 => H
  | r+1 => ⟨low_free k s h H r, low_up_zero _ s (fun x => Int.sub_self (h (wp k r x)))⟩
where
  low_up_zero (n s) {f : Cube n → Int} (z : ∀ x, f x = 0) : Low n s f := by
    have := low_up ((low_zero n f).2 z) s
    rwa [Nat.zero_add] at this
theorem low_free' (k) (h : Cube k → Int) (H : Low k k h) (r) : Low (k+r) k (fun x => h (wp k r x)) := by
  match k, h, H with
  | 0, h, H => exact (low_zero _ _).2 (fun x => (low_zero 0 h).1 H _)
  | k+1, h, H => exact low_free (k+1) k h H r

theorem co_gp (k) : ∀ r (x : Cube (k+r)) t, t < r → co r t (gp k r x) = co (k+r) t x
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _+1, _, 0, _ => rfl
  | r+1, x, t+1, h => co_gp k r x.2 t (Nat.lt_of_succ_lt_succ h)

/-- Number of cycle bits other than t on which x differs from g. -/
def far : (r : Nat) → Nat → Cube r → Cube r → Int
  | 0, _, _, _ => 0
  | r+1, 0, g, x => dist r g.2 x.2
  | r+1, t+1, g, x => (if x.1 = !g.1 then 1 else 0) + far r t g.2 x.2
where
  dist : (r : Nat) → Cube r → Cube r → Int
  | 0, _, _ => 0
  | r+1, g, x => (if x.1 = !g.1 then 1 else 0) + dist r g.2 x.2

theorem dist_low (k) : ∀ r (g : Cube r), Low (k+r) 2 (fun x => far.dist r g (gp k r x))
  | 0, _ => low_mono _ 1 _ (low_fun_const _ 0)
  | r+1, g => by
      have h : Low (k+r+1) 2 (fun x => far.dist r g.2 (gp k r x.2)) :=
        ⟨dist_low k r g.2, low_mono _ 0 _ ((low_zero _ _).2 (fun x => Int.sub_self (far.dist r g.2 (gp k r x))))⟩
      refine low_congr (k+r+1) 2 _ _ (fun x => ?_) (low_lin (k+r+1) 2 1 1 _ _ (low_lit (k+r+1) 0 (!g.1)) h)
      show 1 * (if x.1 = !g.1 then 1 else 0) + 1 * _ = (if x.1 = !g.1 then 1 else 0) + _
      rw [Int.one_mul, Int.one_mul]; rfl
theorem far_low (k) : ∀ r t (g : Cube r), Low (k+r) 2 (fun x => far r t g (gp k r x))
  | 0, _, _ => low_mono _ 1 _ (low_fun_const _ 0)
  | r+1, 0, g => ⟨dist_low k r g.2, low_mono _ 0 _ ((low_zero _ _).2 (fun x => Int.sub_self (far.dist r g.2 (gp k r x))))⟩
  | r+1, t+1, g => by
      have h : Low (k+r+1) 2 (fun x => far r t g.2 (gp k r x.2)) :=
        ⟨far_low k r t g.2, low_mono _ 0 _ ((low_zero _ _).2 (fun x => Int.sub_self (far r t g.2 (gp k r x))))⟩
      refine low_congr (k+r+1) 2 _ _ (fun x => ?_) (low_lin (k+r+1) 2 1 1 _ _ (low_lit (k+r+1) 0 (!g.1)) h)
      show 1 * (if x.1 = !g.1 then 1 else 0) + 1 * _ = (if x.1 = !g.1 then 1 else 0) + _
      rw [Int.one_mul, Int.one_mul]; rfl

theorem dist_spec : ∀ r (g x : Cube r), 0 ≤ far.dist r g x ∧ (far.dist r g x = 0 ↔ ∀ t, t < r → co r t g = co r t x)
  | 0, _, _ => ⟨Int.le_refl 0, fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩
  | r+1, (b, g), (c, x) => by
      have h := dist_spec r g x
      show 0 ≤ (if c = !b then 1 else 0) + far.dist r g x ∧ ((if c = !b then 1 else 0) + far.dist r g x = 0 ↔ _)
      by_cases e : c = !b
      · rw [ite_eq_left e]
        refine ⟨by omega, fun z => by omega, fun z => ?_⟩
        have : b = c := z 0 (Nat.succ_pos r)
        rw [this] at e
        cases c <;> exact absurd e (by decide)
      · rw [ite_eq_right e]
        have bc : b = c := by cases b <;> cases c <;> first | rfl | exact absurd rfl e
        refine ⟨by omega, fun z t ht => ?_, fun z => ?_⟩
        · match t, ht with
          | 0, _ => exact bc
          | t+1, ht => exact h.2.1 (by omega) t (Nat.lt_of_succ_lt_succ ht)
        · rw [h.2.2 (fun t ht => z (t+1) (Nat.succ_lt_succ ht))]; rfl
theorem far_spec : ∀ r t (g x : Cube r), 0 ≤ far r t g x ∧ (far r t g x = 0 ↔ ∀ t', t' < r → t' ≠ t → co r t' g = co r t' x)
  | 0, _, _, _ => ⟨Int.le_refl 0, fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩
  | r+1, 0, (b, g), (c, x) => by
      have h := dist_spec r g x
      refine ⟨h.1, fun z t ht n => ?_, fun z => h.2.2 (fun t ht => z (t+1) (Nat.succ_lt_succ ht) (Nat.succ_ne_zero t))⟩
      match t, ht, n with
      | 0, _, n => exact absurd rfl n
      | t+1, ht, _ => exact h.2.1 z t (Nat.lt_of_succ_lt_succ ht)
  | r+1, s+1, (b, g), (c, x) => by
      have h := far_spec r s g x
      show 0 ≤ (if c = !b then 1 else 0) + far r s g x ∧ ((if c = !b then 1 else 0) + far r s g x = 0 ↔ _)
      by_cases e : c = !b
      · rw [ite_eq_left e]
        refine ⟨by omega, fun z => by omega, fun z => ?_⟩
        have : b = c := z 0 (Nat.succ_pos r) (fun e => Nat.succ_ne_zero s e.symm)
        rw [this] at e
        cases c <;> exact absurd e (by decide)
      · rw [ite_eq_right e]
        have bc : b = c := by cases b <;> cases c <;> first | rfl | exact absurd rfl e
        refine ⟨by omega, fun z t ht n => ?_, fun z => ?_⟩
        · match t, ht, n with
          | 0, _, _ => exact bc
          | t+1, ht, n => exact h.2.1 (by omega) t (Nat.lt_of_succ_lt_succ ht) (fun e => n (congrArg Nat.succ e))
        · rw [h.2.2 (fun t ht n => z (t+1) (Nat.succ_lt_succ ht) (fun e => n (Nat.succ.inj e)))]; rfl

/-! ### Signed sums over the free bits -/
def spike : (k : Nat) → Cube k → Cube k → Int
  | 0, _, _ => 1
  | k+1, v, w => if w.1 = v.1 then spike k v.2 w.2 else 0

/-- Σ_w h(w), written as an alternating sum. -/
def tsum (k : Nat) (h : Cube k → Int) : Int := alt k (fun w => chi k w * h w)

theorem tsum_succ (k) (h : Cube (k+1) → Int) : tsum (k+1) h = tsum k (fun w => h (false, w)) + tsum k (fun w => h (true, w)) := by
  unfold tsum
  show alt k (fun w => chi k w * h (false, w)) - alt k (fun w => - chi k w * h (true, w)) = _
  rw [alt_congr k (fun w => - chi k w * h (true, w)) (fun w => - (chi k w * h (true, w))) (fun w => Int.neg_mul _ _), alt_neg]
  exact Int.sub_neg _ _
theorem tsum_lin (a b : Int) : ∀ k (f g : Cube k → Int), tsum k (fun w => a * f w + b * g w) = a * tsum k f + b * tsum k g
  | 0, f, g => by
      show 1 * (a * f () + b * g ()) = a * (1 * f ()) + b * (1 * g ())
      rw [Int.one_mul, Int.one_mul, Int.one_mul]
  | k+1, f, g => by
      rw [tsum_succ, tsum_succ, tsum_succ, tsum_lin a b k, tsum_lin a b k, Int.mul_add, Int.mul_add]; omega
theorem tsum_zero : ∀ k, tsum k (fun _ => 0) = 0
  | 0 => rfl
  | k+1 => by rw [tsum_succ, tsum_zero k]; rfl
theorem tsum_one : ∀ k, tsum k (fun _ => 1) = 2^k
  | 0 => rfl
  | k+1 => by rw [tsum_succ, tsum_one k, Int.pow_succ]; omega
theorem tsum_spike : ∀ k (v : Cube k), tsum k (spike k v) = 1
  | 0, _ => rfl
  | k+1, (b, v) => by
      rw [tsum_succ]
      cases b
      · show tsum k (spike k v) + tsum k (fun _ => 0) = 1
        rw [tsum_spike k v, tsum_zero]; rfl
      · show tsum k (fun _ => 0) + tsum k (spike k v) = 1
        rw [tsum_spike k v, tsum_zero]; rfl
theorem spike_val : ∀ k (v w : Cube k), (spike k v w = 1 ∧ w = v) ∨ (spike k v w = 0 ∧ w ≠ v)
  | 0, (), () => Or.inl ⟨rfl, rfl⟩
  | k+1, (b, v), (c, w) => by
      show ((if c = b then spike k v w else 0) = 1 ∧ _) ∨ ((if c = b then spike k v w else 0) = 0 ∧ _)
      by_cases e : c = b
      · rw [ite_eq_left e]
        rcases spike_val k v w with h | h
        · exact Or.inl ⟨h.1, by rw [e, h.2]⟩
        · exact Or.inr ⟨h.1, fun z => h.2 (congrArg Prod.snd z)⟩
      · rw [ite_eq_right e]
        exact Or.inr ⟨rfl, fun z => e (congrArg Prod.fst z)⟩

/-- A common bound for finitely many functions on a cube. -/
theorem cube_bound : ∀ k (f : Cube k → Int), ∃ B : Int, 0 ≤ B ∧ ∀ w, -B ≤ f w ∧ f w ≤ B
  | 0, f => ⟨if 0 ≤ f () then f () else - f (), by split <;> omega, fun () => by constructor <;> split <;> omega⟩
  | k+1, f => by
      obtain ⟨a, ha, h⟩ := cube_bound k (fun w => f (false, w))
      obtain ⟨b, hb, h'⟩ := cube_bound k (fun w => f (true, w))
      refine ⟨a + b, by omega, fun (c, w) => ?_⟩
      cases c
      · have := h w; exact ⟨by omega, by omega⟩
      · have := h' w; exact ⟨by omega, by omega⟩
theorem nat_bound {k} (f : Nat → Cube k → Int) : ∀ n, ∃ B : Int, 0 ≤ B ∧ ∀ i, i < n → ∀ w, -B ≤ f i w ∧ f i w ≤ B
  | 0 => ⟨0, Int.le_refl 0, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | n+1 => by
      obtain ⟨a, ha, h⟩ := nat_bound f n
      obtain ⟨b, hb, h'⟩ := cube_bound k (f n)
      refine ⟨a + b, by omega, fun i hi w => ?_⟩
      by_cases c : i = n
      · rw [c]; have := h' w; exact ⟨by omega, by omega⟩
      · have := h i (by omega) w; exact ⟨by omega, by omega⟩

/-! ### Restoring the table by one deletion -/
section Restore
variable (r k d : Nat) (v : Cube k)

/-- Target margin: 1 everywhere except 1 - 2^m at the deleted corner, so margins sum to zero. -/
def marg (i : Nat) (w : Cube k) : Int := 1 + (if i = d then - 2^(k+r) else 0) * spike k v w
/-- Carry into edge i: the total margin of the earlier cycle points. -/
def carry (i : Nat) : Int := sumN i (fun j => tsum k (marg r k d v j))
/-- Values of token i at the start and at the end of its edge. -/
def startV (i : Nat) (w : Cube k) : Int := chi k w * (marg r k d v i w + carry r k d v i * spike k (cz k) w)
def endV (i : Nat) (w : Cube k) : Int := chi k w * (carry r k d v (i+1) * spike k (cz k) w)

theorem carry_total (hd : d < 2^r) : carry r k d v (2^r) = 0 := by
  unfold carry
  rw [sumN_congr (2^r) (g := fun j => 2^k * 1 + (- 2^(k+r)) * (if j = d then 1 else 0)) (fun j _ => by
    show tsum k (fun w => 1 + (if j = d then - 2^(k+r) else 0) * spike k v w) = _
    have := tsum_lin 1 (if j = d then - 2^(k+r) else 0) k (fun _ => 1) (spike k v)
    rw [tsum_one, tsum_spike] at this
    rw [show (fun w => 1 + (if j = d then - 2^(k+r) else 0) * spike k v w)
      = fun w => 1 * 1 + (if j = d then - 2^(k+r) else 0) * spike k v w from rfl, this]
    split <;> omega), sumN_lin, sumN_delta, ite_eq_left hd]
  have ones : ∀ n, sumN n (fun _ => 1) = (n : Int) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => show sumN n _ + 1 = _; rw [ih]; omega
  rw [ones, Int.natCast_pow, Int.pow_add]
  show 2^k * 2^r + -(2^k * 2^r) * 1 = 0
  omega

/-- Both ends of an edge have the same alternating sum. -/
theorem edge_level (i : Nat) : alt k (fun w => endV r k d v i w - startV r k d v i w) = 0 := by
  rw [alt_sub k (endV r k d v i) (startV r k d v i)]
  have a : alt k (endV r k d v i) = carry r k d v (i+1) := by
    have := tsum_lin (carry r k d v (i+1)) 0 k (spike k (cz k)) (fun _ => 0)
    rw [tsum_spike, tsum_zero, Int.mul_one, Int.mul_zero, Int.add_zero] at this
    refine Eq.trans (alt_congr k _ _ (fun w => ?_)) this
    show _ = chi k w * (_ + 0 * 0)
    rw [Int.mul_zero, Int.add_zero]; rfl
  have b : alt k (startV r k d v i) = tsum k (marg r k d v i) + carry r k d v i := by
    have := tsum_lin 1 (carry r k d v i) k (marg r k d v i) (spike k (cz k))
    rw [tsum_spike, Int.one_mul, Int.mul_one] at this
    refine Eq.trans (alt_congr k _ _ (fun w => ?_)) this
    show _ = chi k w * (1 * _ + _)
    rw [Int.one_mul]; rfl
  rw [a, b]
  show sumN i _ + tsum k (marg r k d v i) - _ = 0
  unfold carry; omega

/-- **Theorem 4, restoration.** Delete the corner (g_d, v). Order-k scores with integer coefficients are
strictly correct on all remaining 2^m - 1 corners, for every k ≥ 1. -/
theorem gray_restore (hr : 1 ≤ r) (hk : 1 ≤ k) (hd : d < 2^r) :
    ∃ s : Nat → Poly Nat, (∀ j, Order k (s j)) ∧
      ∀ i, i < 2^r → ∀ w, ¬ (i = d ∧ w = v) → Fits r k s i w := by
  obtain ⟨B1, n1, b1⟩ := nat_bound (startV r k d v) (2^r)
  obtain ⟨B2, n2, b2⟩ := nat_bound (endV r k d v) (2^r)
  -- one score function per token
  have mk : ∀ j, ∃ p : Poly Nat, Order k p ∧ (j < 2^r → ∃ t, Flip r t (gray r j) (gray r (nxt r j)) ∧
      ∀ i w, i < 2^r → ev p (pt (k+r) (join k r (gray r i) w)) =
        startV r k d v j w + (if co r t (gray r i) = !(co r t (gray r j)) then 1 else 0) * (endV r k d v j w - startV r k d v j w)
          - (2 * (B1 + B2) + 1) * far r t (gray r j) (gray r i)) := by
    intro j
    by_cases hj : j < 2^r
    · obtain ⟨t, ft⟩ := gray_cycle r j hr hj
      have L1 : Low (k+r) (k+1) (fun x => startV r k d v j (wp k r x)) := low_free k k _ (low_top k _) r
      have L2 : Low (k+r) (k+1) (fun x => lit (k+r) t (!(co r t (gray r j))) x * (endV r k d v j (wp k r x) - startV r k d v j (wp k r x))) :=
        low_aff_mul (k+r) k _ _ (low_lit _ _ _) (low_free' k _ (low_of_alt k _ (edge_level r k d v j)) r)
      have L3 : Low (k+r) (k+1) (fun x => far r t (gray r j) (gp k r x)) := by
        have := low_up (far_low k r t (gray r j)) (k - 1)
        rwa [show 2 + (k - 1) = k + 1 by omega] at this
      obtain ⟨p, op, hp⟩ := low_poly (k+r) k _ (low_lin _ _ 1 (-(2 * (B1 + B2) + 1)) _ _ (low_lin _ _ 1 1 _ _ L1 L2) L3)
      refine ⟨p, op, fun _ => ⟨t, ft, fun i w _ => ?_⟩⟩
      rw [hp]
      show 1 * (1 * startV r k d v j (wp k r _) + 1 * (lit (k+r) t _ _ * (endV r k d v j (wp k r _) - startV r k d v j (wp k r _))))
        + -(2 * (B1 + B2) + 1) * far r t (gray r j) (gp k r _) = _
      unfold lit
      rw [wp_join, gp_join, ← co_gp k r _ t ft.1, gp_join, Int.neg_mul]
      omega
    · exact ⟨[], fun _ h => absurd h List.not_mem_nil, fun h => absurd h hj⟩
  -- collect the scores without choosing from infinitely many statements
  have col : ∀ n, ∃ s : Nat → Poly Nat, (∀ j, Order k (s j)) ∧ ∀ j, j < n → (j < 2^r → ∃ t, Flip r t (gray r j) (gray r (nxt r j)) ∧
      ∀ i w, i < 2^r → ev (s j) (pt (k+r) (join k r (gray r i) w)) =
        startV r k d v j w + (if co r t (gray r i) = !(co r t (gray r j)) then 1 else 0) * (endV r k d v j w - startV r k d v j w)
          - (2 * (B1 + B2) + 1) * far r t (gray r j) (gray r i)) := by
    intro n
    induction n with
    | zero => exact ⟨fun _ => [], fun _ _ h => absurd h List.not_mem_nil, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    | succ n ih =>
      obtain ⟨s, os, hs⟩ := ih
      obtain ⟨p, op, hp⟩ := mk n
      refine ⟨fun j => if j = n then p else s j, fun j => ?_, fun j hj => ?_⟩
      · show Order k (if j = n then p else s j)
        by_cases c : j = n
        · rw [ite_eq_left c]; exact op
        · rw [ite_eq_right c]; exact os j
      · show _ → ∃ t, _ ∧ ∀ i w, _ → ev (if j = n then p else s j) _ = _
        by_cases c : j = n
        · rw [ite_eq_left c, c]; exact hp
        · rw [ite_eq_right c]; exact hs j (by omega)
  obtain ⟨s, os, hs⟩ := col (2^r)
  -- the token that starts at g_i, the token that ends there, and everyone else
  have vS : ∀ i, i < 2^r → ∀ w, ev (s i) (pt (k+r) (join k r (gray r i) w)) = startV r k d v i w := by
    intro i hi w
    obtain ⟨t, _, e⟩ := hs i hi hi
    rw [e i w hi, ite_eq_right (by cases co r t (gray r i) <;> decide), (far_spec r t _ _).2.2 (fun _ _ _ => rfl)]; omega
  have vE : ∀ j, j < 2^r → ∀ w, ev (s j) (pt (k+r) (join k r (gray r (nxt r j)) w)) = endV r k d v j w := by
    intro j hj w
    obtain ⟨t, f, e⟩ := hs j hj hj
    have opp : co r t (gray r (nxt r j)) = !(co r t (gray r j)) := by
      have := f.2.1
      cases a : co r t (gray r j) <;> cases b : co r t (gray r (nxt r j)) <;> first | rfl | exact absurd (a.trans b.symm) this
    rw [e _ w (nxt_lt r j), ite_eq_left opp, (far_spec r t _ _).2.2 (fun t' _ n => f.2.2 t' n)]; omega
  have vO : ∀ i j, i < 2^r → j < 2^r → j ≠ i → j ≠ prv r i → ∀ w,
      ev (s j) (pt (k+r) (join k r (gray r i) w)) < -(B1 + B2) := by
    intro i j hi hj ne ne' w
    obtain ⟨t, f, e⟩ := hs j hj hj
    have sp := far_spec r t (gray r j) (gray r i)
    have nz : far r t (gray r j) (gray r i) ≠ 0 := fun z => by
      have ag := sp.2.1 z
      by_cases c : co r t (gray r j) = co r t (gray r i)
      · have : gray r j = gray r i := cube_ext r _ _ (fun t' h' => by
          by_cases q : t' = t
          · rw [q]; exact c
          · exact ag t' h' q)
        exact ne (by rw [← idx_gray r j hj, this, idx_gray r i hi])
      · have : gray r (nxt r j) = gray r i := cube_ext r _ _ (fun t' h' => by
          by_cases q : t' = t
          · rw [q]
            have := f.2.1
            cases x : co r t (gray r j) <;> cases y : co r t (gray r i) <;> cases z : co r t (gray r (nxt r j)) <;>
              first | rfl | exact absurd (x.trans y.symm) c | exact absurd (x.trans z.symm) this
          · exact (f.2.2 t' q).symm.trans (ag t' h' q))
        have q : nxt r j = i := by rw [← idx_gray r _ (nxt_lt r j), this, idx_gray r i hi]
        exact ne' (by rw [← q, prv_nxt hj])
    have one : 1 ≤ far r t (gray r j) (gray r i) := by have := sp.1; omega
    have big := Int.mul_le_mul_of_nonneg_left one (show 0 ≤ 2 * (B1 + B2) + 1 by omega)
    have x1 := b1 j hj w
    have x2 := b2 j hj w
    rw [e i w hi]
    split <;> omega
  refine ⟨s, os, fun i hi w live => ?_⟩
  -- the two local tokens differ by the target margin
  have loc : ev (s i) (pt (k+r) (join k r (gray r i) w)) - ev (s (prv r i)) (pt (k+r) (join k r (gray r i) w)) = chi k w * marg r k d v i w := by
    have a := vS i hi w
    have b := vE (prv r i) (prv_lt hi) w
    rw [nxt_prv hi] at b
    have c : carry r k d v (prv r i + 1) = carry r k d v i := by
      by_cases z : i = 0
      · rw [z, show prv r 0 = 2^r - 1 from ite_eq_left rfl, Nat.sub_add_cancel (Nat.two_pow_pos r), carry_total r k d v hd]; rfl
      · rw [show prv r i = i - 1 from ite_eq_right z, Nat.sub_add_cancel (by omega)]
    rw [a, b]
    unfold startV endV
    rw [c, Int.mul_add]; omega
  have m1 : marg r k d v i w = 1 := by
    unfold marg
    by_cases z : i = d
    · rcases spike_val k v w with h | h
      · exact absurd ⟨z, h.2⟩ live
      · rw [h.1, Int.mul_zero]; rfl
    · rw [ite_eq_right z, Int.zero_mul]; rfl
  rw [m1, Int.mul_one] at loc
  have a := vS i hi w
  have b := vE (prv r i) (prv_lt hi) w
  rw [nxt_prv hi] at b
  have x1 := b1 i hi w
  have x2 := b2 (prv r i) (prv_lt hi) w
  intro j hj nj
  unfold win at nj ⊢
  rcases chi_sq k w with e | e
  · rw [ite_eq_left e] at nj ⊢
    rw [e] at loc
    by_cases q : j = prv r i
    · rw [q]; omega
    · have := vO i j hi hj nj q w; omega
  · have ne1 : ¬ chi k w = 1 := by rw [e]; decide
    rw [ite_eq_right ne1] at nj ⊢
    rw [e] at loc
    by_cases q : j = i
    · rw [q]; omega
    · have := vO i j hi hj q nj w; omega
end Restore
end I2
