module

public import CAP.Face.SideMain
public import CAP.Face.OuterKernel

/-! # Meaning of the test for the pairs that are no edges -/

@[expose] public noncomputable section
namespace CAP.Face
open Real K

local notation "W" => (18446744073709551616 : ℕ)
attribute [local irreducible] pk

/-! ### Interpolation on one interval -/
theorem Curved.add {f g : ℝ → ℝ} {a b c d : ℝ} (h : Curved f a b c) (k : Curved g a b d) : Curved (fun t => f t + g t) a b (c + d) := fun t ht => by
  have h1 := h t ht
  have h2 := k t ht
  simp only [lerp] at *; linarith
theorem Curved.smul {f : ℝ → ℝ} {a b c s : ℝ} (hs : 0 ≤ s) (h : Curved f a b c) : Curved (fun t => s * f t) a b (s * c) := fun t ht => by
  have h1 := mul_le_mul_of_nonneg_left (h t ht) hs
  simp only [lerp] at *; linarith
theorem Curved.zero (a b : ℝ) : Curved (fun _ => 0) a b 0 := fun t _ => by simp [lerp]
theorem Curved.congr {f g : ℝ → ℝ} {a b c : ℝ} (h : Curved f a b c) (e : ∀ t, f t = g t) : Curved g a b c := by
  have : f = g := funext e
  rwa [← this]
/-- A lower bound on an interval from the values at the ends. -/
theorem Curved.ge {f : ℝ → ℝ} {a b c m : ℝ} (h : Curved f a b c) (hab : a < b) {e : ℝ} (e0 : 0 ≤ e) (hc : c * ((b - a) ^ 2 / 8) ≤ e) (h0 : m + e ≤ f a)
    (h1 : m + e ≤ f b) {t : ℝ} (ht : t ∈ Set.Icc a b) : m ≤ f t := by
  have g := h t ht
  have l := lerp_ge (pos_mem hab ht) h0 h1
  have b0 := bump_nonneg ht
  have b1 := bump_le a b t
  rcases le_total c 0 with n | p
  · have := mul_nonneg (neg_nonneg.mpr n) b0; linarith
  · have := mul_le_mul_of_nonneg_left b1 p; linarith

/-- The series in one interval, from the rows of the table. -/
theorem ser_curved {φ : ℕ → ℝ → ℝ} {N : ℕ} {a b : ℝ} {Q : List ℕ} (hQ : N ≤ Q.length)
    (cur : ∀ l < N, ∃ c : ℝ, 1 + c * ((b - a) ^ 2 / 8) ≤ (Q.getD l 0 : ℝ) / 2 ^ 24 ∧ Curved (fun t => -φ l t) a b c) {H : List ℕ} (hH : H.length ≤ N) :
    ∃ c : ℝ, Curved (fun t => -ser φ H t) a b c ∧
      c * ((b - a) ^ 2 / 8) ≤ ((dot H Q : ℕ) : ℝ) / 2 ^ 50 - (K.sum H * 16777216 : ℕ) / 2 ^ 50 := by
  classical
  choose! c hc using cur
  have S : ∀ s : Finset ℕ, (∀ l ∈ s, l < N) → Curved (fun t => ∑ l ∈ s, (H.getD l 0 : ℝ) / 2 ^ 26 * -φ l t) a b (∑ l ∈ s, (H.getD l 0 : ℝ) / 2 ^ 26 * c l) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simpa using Curved.zero a b
    | insert l s hl ih =>
      intro hs
      have := (Curved.smul (s := (H.getD l 0 : ℝ) / 2 ^ 26) (by positivity) (hc l (hs l (by simp))).2).add (ih fun x hx => hs x (by simp [hx]))
      simpa only [Finset.sum_insert hl] using this
  refine ⟨_, (S (Finset.range H.length) fun l hl => (Finset.mem_range.mp hl).trans_le hH).congr fun t => ?_, ?_⟩
  · unfold ser; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun l _ => by ring
  · rw [dot_eq H _ (hH.trans hQ), sum_eq, ← sub_div, le_div_iff₀ (by positivity)]
    push_cast
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun l hl => ?_
    have := (hc l ((Finset.mem_range.mp hl).trans_le hH)).1
    rw [le_div_iff₀ (by positivity)] at this
    have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) (H.getD l 0))
    nlinarith
theorem ser_value {φ : ℕ → ℝ → ℝ} {N : ℕ} {t : ℝ} {P : List ℕ} (hP : N ≤ P.length) (val : ∀ l < N, φ l t + 1 ≤ (P.getD l 0 : ℝ) / 2 ^ 24)
    {H : List ℕ} (hH : H.length ≤ N) : (K.sum H * 16777216 : ℕ) / 2 ^ 50 - ((dot H P : ℕ) : ℝ) / 2 ^ 50 ≤ -ser φ H t := by
  rw [dot_eq H _ (hH.trans hP), sum_eq, ← sub_div, div_le_iff₀ (by positivity), ser]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, Finset.sum_mul]
  refine Finset.sum_le_sum fun l hl => ?_
  have := val l ((Finset.mem_range.mp hl).trans_le hH)
  rw [le_div_iff₀ (by positivity)] at this
  have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) (H.getD l 0))
  nlinarith

/-! ### The grid -/
/-- **What the tables of the grid say.** `p 0 < … < p n`: nodes, `φ`: the functions of the coefficients in the order `s₁⁺, s₁⁻, s₂⁺, …`, `V a`, `Q i`:
their values and curvatures (unit `2^-24`, offset one), `iv`, `ic`: those of `1/r`, unit `2^-50`, `l`, `l'`: losses, unit `2^-50`. -/
structure OuP (φ : ℕ → ℝ → ℝ) (n N : ℕ) (p : ℕ → ℝ) (T : List Lg) (V Q : ℕ → List ℕ) (iv ic l l' : ℕ → ℕ) (c : Ou) : Prop where
  mono : ∀ i < n, p i < p (i + 1)
  N2 : 2 * T.length ≤ N
  lV : ∀ a ≤ n, N ≤ (V a).length
  lQ : ∀ i < n, N ≤ (Q i).length
  val : ∀ a ≤ n, ∀ j < N, φ j (p a) + 1 ≤ ((V a).getD j 0 : ℝ) / 2 ^ 24
  cur : ∀ i < n, ∀ j < N, ∃ c : ℝ, 1 + c * ((p (i + 1) - p i) ^ 2 / 8) ≤ ((Q i).getD j 0 : ℝ) / 2 ^ 24 ∧ Curved (fun t => -φ j t) (p i) (p (i + 1)) c
  inv : ∀ a ≤ n, (iv a : ℝ) / 2 ^ 50 ≤ (√(2 - 2 * p a))⁻¹
  inc : ∀ i < n, ∃ c : ℝ, c * ((p (i + 1) - p i) ^ 2 / 8) ≤ (ic i : ℝ) / 2 ^ 50 ∧ Curved (fun t => (√(2 - 2 * t))⁻¹) (p i) (p (i + 1)) c
  O : c.O = pk W (n + 1) fun _ => 1
  H : c.H = pk W (n + 1) fun _ => 9223372036854775808
  P : c.P = W ^ (n + 1)
  bas : c.bas < W ^ (n + 1)
  lc : c.lc < W ^ (n + 1)
  lt : ∀ t ∈ T, t.tp < W ^ (n + 1 + (n + 1)) ∧ t.tm < W ^ (n + 1 + (n + 1))
  all : ∀ j < n + 1 + (n + 1), ∀ t ∈ T, dg W t.tp j ≤ 33554432 ∧ dg W t.tm j ≤ 33554432
  vb : ∀ a ≤ n, dg W c.bas a + l a ≤ 9223372036854775808 + iv a
  vc : ∀ i < n, dg W c.lc i + ic i ≤ 9223372036854775808 + l' i
  mon : ∀ i < n, l' i ≤ l i ∧ l' i ≤ l (i + 1)
  lb : ∀ a < n + 1, 9223372036854775808 ≤ dg W c.bas a ∧ dg W c.bas a < 13835058055282163712
  ll : ∀ a < n + 1, 9223372036854775808 ≤ dg W c.lc a ∧ dg W c.lc a < 13835058055282163712
  vA : ∀ a ≤ n, ValAt a T (V a)
  cA : ∀ i < n, CurAt (n + 1 + i) T (Q i)

theorem rv_pk' {M : ℕ} : ∀ {T : List Lg} {ps qs : List ℕ}, (∀ t ∈ T, t.tp < W ^ M ∧ t.tm < W ^ M) →
    rv T ps qs = pk W M fun i => rl (fun x => dg W x i) T ps qs := by
  intro T
  induction T with
  | nil => intro ps qs _; simp only [rv, rl, pk_zero]
  | cons t T ih =>
    intro ps qs h
    cases ps with
    | nil => simp only [rv, rl, pk_zero]
    | cons p ps =>
      cases qs with
      | nil => simp only [rv, rl, pk_zero]
      | cons q qs =>
        have t0 := h t (by simp)
        simp only [rv, rl]
        rw [ih fun x hx => h x (by simp [hx]), ← pk_add, ← pk_add, ← pk_mul, ← pk_mul, pk_dg t0.1, pk_dg t0.2]

/-- a point between the first and the last node lies in an interval -/
theorem grid_cell {p : ℕ → ℝ} {n : ℕ} (hn : 0 < n) {t : ℝ} (h0 : p 0 ≤ t) (h1 : t ≤ p n) : ∃ i < n, t ∈ Set.Icc (p i) (p (i + 1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases le_total (p n) t with c | c
    · exact ⟨n, by omega, c, h1⟩
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ⟨0, by omega, h0, h1⟩
      · obtain ⟨i, hi, h⟩ := ih hn c; exact ⟨i, by omega, h⟩

/-- **The test for a pair that is no edge.** -/
theorem outer_sound {φ : ℕ → ℝ → ℝ} {n N : ℕ} {p : ℕ → ℝ} {T : List Lg} {V Q : ℕ → List ℕ} {iv ic l l' : ℕ → ℕ} {c : Ou}
    (P : OuP φ n N p T V Q iv ic l l' c) (hn : 0 < n) {ps qs : List ℕ} {k : ℕ} (h : outerK c T ps qs k = true) {t : ℝ} (h0 : p 0 ≤ t) (h1 : t ≤ p n) :
    (k : ℝ) / 2 ^ 50 ≤ (√(2 - 2 * t))⁻¹ - ser φ (hl T ps qs) t := by
  have h := dotS_sound h
  simp only [zero_add, frc_eq, Bool.and_eq_true] at h
  obtain ⟨g1, g2, g3⟩ := h
  have g1 : hv T ps qs * 16777216 + k ≤ 4611686018427387904 := Nat.le_of_ble_eq_true g1
  have g2 : (c.lc + hv T ps qs * 16777216 * c.O - rv T ps qs / c.P) &&& c.H = c.H := Nat.eq_of_beq_eq_true g2
  have g3 : (c.bas + rv T ps qs % c.P - (hv T ps qs * 16777216 + k) * c.O) &&& c.H = c.H := Nat.eq_of_beq_eq_true g3
  have p0 : 0 < W ^ (n + 1) := Nat.pow_pos (by norm_num)
  have Sb := pk_dg P.bas
  have Sl := pk_dg P.lc
  set hs := hv T ps qs with hsd
  set r : ℕ → ℕ := fun j => rl (fun x => dg W x j) T ps qs with rd
  have rle : ∀ j < n + 1 + (n + 1), r j ≤ 33554432 * hs := fun j hj => rl_le (P.all j hj) ps qs
  have er : rv T ps qs = pk W (n + 1) r + W ^ (n + 1) * pk W (n + 1) fun j => r (n + 1 + j) := by rw [rv_pk' P.lt]; exact pk_append W (n + 1) (n + 1) r
  have l0 : pk W (n + 1) r < W ^ (n + 1) := pk_lt fun i hi => by have := rle i (by omega); omega
  have r1 : rv T ps qs % c.P = pk W (n + 1) r := by rw [P.P, er]; generalize W ^ (n + 1) = Z at *; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l0]
  have r2 : rv T ps qs / c.P = pk W (n + 1) fun j => r (n + 1 + j) := by
    rw [P.P, er]; generalize W ^ (n + 1) = Z at *; rw [Nat.add_mul_div_left _ _ p0, Nat.div_eq_of_lt l0, zero_add]
  have V1 : ∀ j < n + 1, 9223372036854775808 + (hs * 16777216 + k) ≤ dg W c.bas j + r j := by
    have e : c.bas + rv T ps qs % c.P - (hs * 16777216 + k) * c.O = pk W (n + 1) fun j => dg W c.bas j + r j - (hs * 16777216 + k) := by
      rw [r1, P.O, pk_mul]
      nth_rewrite 1 [← Sb]
      rw [pk_add, pk_sub fun i hi => ?_]
      · exact pk_congr fun i _ => by simp
      · have := (P.lb i hi).1; omega
    rw [e, P.H, show W = 2 ^ 64 by norm_num, Nat.and_comm] at g3
    have := top_test (w := 64) (by norm_num) (fun j hj => ?_) g3
    · intro j hj
      have t := this j hj
      have := (P.lb j hj).1
      norm_num at t ⊢
      omega
    · have := (P.lb j hj).2
      have := rle j (by omega)
      norm_num
      omega
  have C1 : ∀ j < n + 1, r (n + 1 + j) + 9223372036854775808 ≤ dg W c.lc j + hs * 16777216 := by
    have e : c.lc + hs * 16777216 * c.O - rv T ps qs / c.P = pk W (n + 1) fun j => dg W c.lc j + hs * 16777216 - r (n + 1 + j) := by
      rw [r2, P.O, pk_mul]
      nth_rewrite 1 [← Sl]
      rw [pk_add, pk_sub fun i hi => ?_]
      · exact pk_congr fun i _ => by simp
      · have := (P.ll i hi).1
        have := rle (n + 1 + i) (by omega)
        omega
    rw [e, P.H, show W = 2 ^ 64 by norm_num, Nat.and_comm] at g2
    have := top_test (w := 64) (by norm_num) (fun j hj => ?_) g2
    · intro j hj
      have t := this j hj
      have := (P.ll j hj).1
      have := rle (n + 1 + j) (by omega)
      norm_num at t ⊢
      omega
    · have := (P.ll j hj).2
      have := rle (n + 1 + j) (by omega)
      norm_num
      omega
  obtain ⟨i, hi, ht⟩ := grid_cell hn h0 h1
  have len := (hl_len T ps qs).trans P.N2
  -- values at the nodes
  have node : ∀ a ≤ n, (k : ℝ) / 2 ^ 50 + (l a : ℝ) / 2 ^ 50 ≤ (√(2 - 2 * p a))⁻¹ + -ser φ (hl T ps qs) (p a) := fun a ha => by
    have s := ser_value (P.lV a ha) (P.val a ha) len
    have d1 := (val_dot (ps := ps) (qs := qs) (P.vA a ha)).1
    have d1 : r a + dot (hl T ps qs) (V a) = 33554432 * hs := d1
    have ivh := P.inv a ha
    have vb := P.vb a ha
    have v1 := V1 a (by omega)
    rw [sum_hl] at s
    have key : k + l a + dot (hl T ps qs) (V a) ≤ iv a + hs * 16777216 := by omega
    have key := (Nat.cast_le (α := ℝ)).mpr key
    push_cast at key s ⊢
    have : ((k : ℝ) / 2 ^ 50 + (l a : ℝ) / 2 ^ 50) = (k + l a) / 2 ^ 50 := by ring
    rw [this]
    have e2 : ((k + l a : ℝ)) / 2 ^ 50 ≤ (iv a : ℝ) / 2 ^ 50 + (hs * 16777216 / 2 ^ 50 - (dot (hl T ps qs) (V a) : ℕ) / 2 ^ 50) := by
      rw [← sub_div, ← add_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  obtain ⟨c1, k1, u1⟩ := P.inc i hi
  obtain ⟨c2, u2, k2⟩ := ser_curved (P.lQ i hi) (P.cur i hi) len
  have m := P.mon i hi
  have fin := (u1.add u2).ge (P.mono i hi) (m := (k : ℝ) / 2 ^ 50) (e := (l' i : ℝ) / 2 ^ 50) (by positivity) ?_ ?_ ?_ ht
  · linarith
  · have d1 := (cur_dot (ps := ps) (qs := qs) (P.cA i hi)).1
    have d1 : r (n + 1 + i) = dot (hl T ps qs) (Q i) := d1
    have vc := P.vc i hi
    have v1 := C1 i (by omega)
    rw [sum_hl] at k2
    have key : ic i + dot (hl T ps qs) (Q i) ≤ l' i + hs * 16777216 := by omega
    have key := (Nat.cast_le (α := ℝ)).mpr key
    push_cast at key k2 ⊢
    rw [add_mul]
    refine (add_le_add k1 k2).trans ?_
    rw [← sub_div, ← add_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · have := node i (by omega)
    have : ((l' i : ℕ) : ℝ) / 2 ^ 50 ≤ l i / 2 ^ 50 := div_le_div_of_nonneg_right (by exact_mod_cast m.1) (by positivity)
    linarith
  · have := node (i + 1) (by omega)
    have : ((l' i : ℕ) : ℝ) / 2 ^ 50 ≤ l (i + 1) / 2 ^ 50 := div_le_div_of_nonneg_right (by exact_mod_cast m.2) (by positivity)
    linarith
end CAP.Face
