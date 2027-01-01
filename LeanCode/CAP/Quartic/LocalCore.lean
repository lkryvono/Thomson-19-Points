module

public import CAP.Quartic.LocalAll

/-!
# The excluded regions

If the condition number `k` of the certificate is violated, then the configuration is close to the centre `c` of the region. `core_forms`: the test gives a bound for `∑ |v_i|²` and
`|∑ c_i ⊗ v_i|²`, `v_i = q_i - c_i + u₁ b₁ + u₂ b₂`, with the rounded frames. `core_close`: a bound for the distance `∑ |y_i - c_i|²` and for `|∑ c_i ⊗ (y_i - c_i)|²`.
-/

@[expose] public section
namespace CAP.Quartic.V
open Finset CAP CAP.Slab.K CAP.Quartic.K CAP.Quartic
open CAP.Slab (V)
open scoped RealInnerProductSpace

section
variable {D : Chart} {Y : ℕ → V} {T : ℕ}
/-- the rounded frames and the centre as real numbers -/
noncomputable def fR (T i a l : ℕ) : ℝ := (ft T i a l : ℝ) / 2 ^ 20
noncomputable def cC' (C i l : ℕ) : ℝ := (cT C i l : ℝ) / 2 ^ 20
/-- `v_i` for the rounded frames and for the exact ones -/
noncomputable def vR (D : Chart) (Y : ℕ → V) (T C i l : ℕ) : ℝ := fR T i 2 l - cC' C i l + zt D Y i 0 * fR T i 0 l + zt D Y i 1 * fR T i 1 l
noncomputable def vE (D : Chart) (Y : ℕ → V) (C i l : ℕ) : ℝ := fr D i 2 l - cC' C i l + zt D Y i 0 * fr D i 0 l + zt D Y i 1 * fr D i 1 l
theorem sp_eq (i a : ℕ) (ha : a < 2) : sp (2 * i + a + 1) = i ∧ sa (2 * i + a + 1) = a := by
  constructor
  · show (2 * i + a + 1 - 1) / 2 = i; omega
  · show (2 * i + a + 1 - 1) % 2 = a; omega
theorem sym_cases {p : ℕ} (hp : p < 39) : p = 0 ∨ ∃ i < 19, ∃ a < 2, p = 2 * i + a + 1 := by
  rcases Nat.eq_zero_or_pos p with h | h
  · exact Or.inl h
  · exact Or.inr ⟨(p - 1) / 2, by omega, (p - 1) % 2, by omega, by omega⟩
/-- the nine functions `∑ c_i ⊗ v_i` -/
theorem cw_sum (C k l : ℕ) : ∑ p ∈ range 39, (cw T C k l p : ℝ) * zg D Y p = 4 * 2 ^ 40 * ∑ i ∈ range 19, cC' C i k * vR D Y T C i l := by
  rw [sum_sym, zg_zero, mul_one]
  have e0 : (cw T C k l 0 : ℝ) = 4 * 2 ^ 40 * ∑ i ∈ range 19, cC' C i k * (fR T i 2 l - cC' C i l) := by
    unfold cw; rw [cond_beq, if_pos rfl, im_eq, si_eq, mul_sum]; push_cast; rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold cg fR cC'; rw [im_eq, is_eq, Slab.K.of_eq]; push_cast; ring
  have e1 : ∀ i ∈ range 19, ∑ a ∈ range 2, (cw T C k l (2 * i + a + 1) : ℝ) * zg D Y (2 * i + a + 1) = 4 * 2 ^ 40 * (cC' C i k * (zt D Y i 0 * fR T i 0 l + zt D Y i 1 * fR T i 1 l)) := fun i _ => by
    have : ∀ a ∈ range 2, (cw T C k l (2 * i + a + 1) : ℝ) * zg D Y (2 * i + a + 1) = 2 ^ 40 * (cC' C i k * fR T i a l) * (4 * zt D Y i a) := fun a ha => by
      have ha := mem_range.mp ha
      rw [zg_succ i a ha]; unfold cw; rw [cond_beq, if_neg (by omega), (sp_eq i a ha).1, (sp_eq i a ha).2, im_eq]; unfold fR cC'; push_cast; ring
    rw [sum_congr rfl this]; simp only [sum_range_succ, range_zero, sum_empty, zero_add]; ring
  rw [e0, sum_congr rfl e1, ← mul_sum, ← mul_add, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun i _ => by unfold vR; ring
/-- the coefficients of `4 v_i l` -/
noncomputable def lv (T C i l p : ℕ) : ℤ := if p = 0 then 4 * cg T C i l else if sp p = i then ft T i (sa p) l else 0
theorem lv_sum {i : ℕ} (hi : i < 19) (C l : ℕ) : ∑ p ∈ range 39, (lv T C i l p : ℝ) * zg D Y p = 4 * 2 ^ 20 * vR D Y T C i l := by
  rw [sum_sym, zg_zero, mul_one]
  have e : ∀ j ∈ range 19, ∑ a ∈ range 2, (lv T C i l (2 * j + a + 1) : ℝ) * zg D Y (2 * j + a + 1) = if j = i then 4 * 2 ^ 20 * (zt D Y i 0 * fR T i 0 l + zt D Y i 1 * fR T i 1 l) else 0 := fun j _ => by
    have : ∀ a ∈ range 2, (lv T C i l (2 * j + a + 1) : ℝ) * zg D Y (2 * j + a + 1) = if j = i then 2 ^ 20 * fR T i a l * (4 * zt D Y i a) else 0 := fun a ha => by
      have ha := mem_range.mp ha
      unfold lv; rw [if_neg (by omega), (sp_eq j a ha).1, (sp_eq j a ha).2]
      split_ifs with q
      · subst q; rw [zg_succ j a ha]; unfold fR; ring
      · simp
    rw [sum_congr rfl this]
    split_ifs
    · simp only [sum_range_succ, range_zero, sum_empty, zero_add]; ring
    · simp
  rw [sum_congr rfl e, sum_ite_eq' (range 19) i, if_pos (mem_range.mpr hi)]
  unfold lv vR; rw [if_pos rfl]; unfold cg fR cC'; rw [is_eq]; push_cast; ring
theorem cq_eq (C : ℕ) {p q : ℕ} (hp : p < 39) (hq : q < 39) (h : p ≤ q) : cq T C p q = ∑ i ∈ range 19, ∑ l ∈ range 3, lv T C i l p * lv T C i l q := by
  have i3s : ∀ f : ℕ → ℤ, i3 f = ∑ l ∈ range 3, f l := fun f => by rw [i3_eq]; simp [sum_range_succ]
  unfold cq
  rw [cond_beq]
  by_cases q0 : q = 0
  · have p0 : p = 0 := by omega
    subst q0 p0
    rw [if_pos rfl, im_eq, si_eq, Slab.K.of_eq, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [i3s, mul_sum]
    exact sum_congr rfl fun l _ => by unfold lv; rw [if_pos rfl, im_eq]; push_cast; ring
  rw [if_neg q0, cond_beq]
  obtain ⟨i, hi, a, ha, rfl⟩ := (sym_cases hq).resolve_left q0
  obtain ⟨s1, s2⟩ := sp_eq i a ha
  by_cases p0 : p = 0
  · subst p0
    have R : ∑ j ∈ range 19, ∑ l ∈ range 3, lv T C j l 0 * lv T C j l (2 * i + a + 1) = ∑ l ∈ range 3, lv T C i l 0 * lv T C i l (2 * i + a + 1) :=
      sum_eq_single i (fun j _ hj => sum_eq_zero fun l _ => by
        have : lv T C j l (2 * i + a + 1) = 0 := by unfold lv; rw [if_neg q0, if_neg (by rw [s1]; exact Ne.symm hj)]
        rw [this, mul_zero]) fun r => absurd (mem_range.mpr hi) r
    rw [R, if_pos rfl, s1, s2, im_eq, i3s, Slab.K.of_eq, mul_sum]
    exact sum_congr rfl fun l _ => by unfold lv; rw [if_pos rfl, if_neg q0, if_pos s1, s2, im_eq]; push_cast; ring
  · rw [if_neg p0, cond_beq]
    obtain ⟨j, hj, b, hb, rfl⟩ := (sym_cases hp).resolve_left p0
    obtain ⟨t1, t2⟩ := sp_eq j b hb
    rw [s1, s2, t1, t2]
    by_cases r : j = i
    · subst r
      have R : ∑ k ∈ range 19, ∑ l ∈ range 3, lv T C k l (2 * j + b + 1) * lv T C k l (2 * j + a + 1) = ∑ l ∈ range 3, lv T C j l (2 * j + b + 1) * lv T C j l (2 * j + a + 1) :=
        sum_eq_single j (fun k _ hk => sum_eq_zero fun l _ => by
          have : lv T C k l (2 * j + a + 1) = 0 := by unfold lv; rw [if_neg q0, if_neg (by rw [s1]; exact Ne.symm hk)]
          rw [this, mul_zero]) fun r => absurd (mem_range.mpr hi) r
      rw [R, if_pos rfl, i3s]
      exact sum_congr rfl fun l _ => by unfold lv; rw [if_neg p0, if_neg q0, if_pos t1, if_pos s1, s2, t2, im_eq]
    · rw [if_neg r, Slab.K.of_eq]; symm
      refine sum_eq_zero fun k _ => sum_eq_zero fun l _ => ?_
      unfold lv; rw [if_neg p0, if_neg q0, s1, t1]
      by_cases x : j = k
      · rw [if_neg (show ¬i = k by omega), mul_zero]
      · rw [if_neg x, zero_mul]
/-- a sum of products of linear functions is a sum of squares -/
theorem T2_squares {ι : Type*} (s : Finset ι) (n : ℕ) (f : ι → ℕ → ℝ) (z : ℕ → ℝ) : T2 n (fun p q => ∑ k ∈ s, f k p * f k q) z = ∑ k ∈ s, (∑ p ∈ range n, f k p * z p) ^ 2 := by
  have e : ∀ k, (∑ p ∈ range n, f k p * z p) ^ 2 = ∑ p ∈ range n, ∑ q ∈ range n, f k p * f k q * (z p * z q) := fun k => by
    rw [sq, sum_mul_sum]; exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
  simp only [e]
  rw [sum_comm]
  unfold T2
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun q _ => sum_mul _ _ _

/-- the square of the tangential part -/
noncomputable def uu2 (D : Chart) (Y : ℕ → V) : ℝ := ∑ i ∈ range 19, (zt D Y i 0 ^ 2 + zt D Y i 1 ^ 2)
/-- **A violated condition.** -/
theorem core_forms {K : Core} {u X k : ℕ} (t : coreK T K u X k = true) (h : qz 39 (dv 39 u X k) (zg D Y) < 0) :
    (K.la : ℝ) / 2 ^ 12 * ∑ i ∈ range 19, ∑ l ∈ range 3, vR D Y T K.C i l ^ 2 + (K.e1 : ℝ) / 2 ^ 12 * ∑ k ∈ range 3, ∑ l ∈ range 3, (∑ i ∈ range 19, cC' K.C i k * vR D Y T K.C i l) ^ 2 + (K.ku : ℝ) / 2 ^ 20 * uu2 D Y ≤
      (K.rb : ℝ) / 2 ^ 30 + (∑ a ∈ range 39, |zg D Y a|) ^ 2 / 2 ^ 24 := by
  set z := zg D Y with hz
  have i3s : ∀ f : ℕ → ℤ, i3 f = ∑ l ∈ range 3, f l := fun f => by rw [i3_eq]; simp [sum_range_succ]
  -- the matrix is close to that of the formula
  have near := T2_abs (n := 39) (A := fun a b => (dv 39 u X k a b : ℝ) - (ce T K (min a b) (max a b) : ℝ) / 2 ^ 72) (m := 1) (fun a ha b hb => by
    have e : dv 39 u X k a b = dv 39 u X k (min a b) (max a b) := by
      rcases le_total a b with c | c
      · rw [min_eq_left c, max_eq_right c]
      · rw [min_eq_right c, max_eq_left c]; unfold dv de; rw [tm_comm]
    have := quot_near (m := 2 ^ 72) (by positivity) (ble_iff.mp (al_iff.mp (al_iff.mp t (max a b) (max_lt ha hb)) (min a b) (Nat.lt_succ_of_le min_le_max)))
    rw [rd_eq] at this
    rw [e]; unfold dv de; push_cast at this ⊢
    rw [show ((Nat.pow 2 (Nat.pred u) : ℕ) : ℝ) = 2 ^ (u - 1) by show ((2 ^ (u - 1) : ℕ) : ℝ) = _; push_cast; rfl] at this
    norm_num at this ⊢; exact this) z
  have d := T2_sub 39 (fun a b => (dv 39 u X k a b : ℝ)) (fun a b => (ce T K (min a b) (max a b) : ℝ) / 2 ^ 72) z
  rw [← d] at near
  have h' : T2 39 (fun a b => (dv 39 u X k a b : ℝ)) z < 0 := h
  have up : T2 39 (fun a b => (ce T K (min a b) (max a b) : ℝ) / 2 ^ 72) z ≤ (∑ a ∈ range 39, |z a|) ^ 2 := by have := (abs_le.mp near).1; linarith
  -- the formula
  have fo : T2 39 (fun a b => (ce T K (min a b) (max a b) : ℝ) / 2 ^ 72) z = 1 / 2 ^ 72 * ((K.la : ℝ) * 2 ^ 40 * ∑ x ∈ range 19 ×ˢ range 3, (∑ p ∈ range 39, (lv T K.C x.1 x.2 p : ℝ) * z p) ^ 2 +
      (K.e1 : ℝ) * ∑ x ∈ range 3 ×ˢ range 3, (∑ p ∈ range 39, (cw T K.C x.1 x.2 p : ℝ) * z p) ^ 2 + (2 ^ 76 * (K.ku : ℝ) * uu2 D Y - 2 ^ 66 * (K.rb : ℝ))) := by
    have e : ∀ a < 39, ∀ b < 39, (ce T K (min a b) (max a b) : ℝ) / 2 ^ 72 = 1 / 2 ^ 72 * ((K.la : ℝ) * 2 ^ 40 * (∑ x ∈ range 19 ×ˢ range 3, (lv T K.C x.1 x.2 a : ℝ) * lv T K.C x.1 x.2 b) +
        ((K.e1 : ℝ) * (∑ x ∈ range 3 ×ˢ range 3, (cw T K.C x.1 x.2 a : ℝ) * cw T K.C x.1 x.2 b) + if a = b then if a = 0 then -(2 ^ 66 * (K.rb : ℝ)) else 2 ^ 72 * (K.ku : ℝ) else 0)) := fun a ha b hb => by
      unfold ce
      rw [cq_eq K.C (min_lt_of_left_lt ha) (max_lt ha hb) min_le_max, cond_beq, cond_beq, ia_eq, ia_eq, im_eq, im_eq, i3s, nn_eq, Slab.K.of_eq, Slab.K.of_eq, Slab.K.of_eq, Slab.K.of_eq]
      simp only [i3s]
      rw [show Nat.shiftLeft K.la 40 = K.la * 2 ^ 40 from Nat.shiftLeft_eq _ _, show Nat.shiftLeft K.rb 66 = K.rb * 2 ^ 66 from Nat.shiftLeft_eq _ _, show Nat.shiftLeft K.ku 72 = K.ku * 2 ^ 72 from Nat.shiftLeft_eq _ _]
      have s1 : ∑ i ∈ range 19, ∑ l ∈ range 3, lv T K.C i l (min a b) * lv T K.C i l (max a b) = ∑ i ∈ range 19, ∑ l ∈ range 3, lv T K.C i l a * lv T K.C i l b := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
        rcases le_total a b with c | c
        · rw [min_eq_left c, max_eq_right c]
        · rw [min_eq_right c, max_eq_left c, mul_comm]
      have s2 : ∑ k ∈ range 3, ∑ l ∈ range 3, im (cw T K.C k l (min a b)) (cw T K.C k l (max a b)) = ∑ k ∈ range 3, ∑ l ∈ range 3, cw T K.C k l a * cw T K.C k l b := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
        rw [im_eq]
        rcases le_total a b with c | c
        · rw [min_eq_left c, max_eq_right c]
        · rw [min_eq_right c, max_eq_left c, mul_comm]
      rw [s1, s2, sum_product, sum_product]
      by_cases c : a = b
      · subst c; simp only [min_self, max_self, if_true]
        split_ifs <;> push_cast <;> ring
      · rw [if_neg (show ¬min a b = max a b by omega), if_neg c]; push_cast; ring
    rw [T2_congr e z, T2_smul, T2_add', T2_smul, T2_add', T2_smul, T2_squares, T2_squares]
    have dg : T2 39 (fun a b => if a = b then if a = 0 then -(2 ^ 66 * (K.rb : ℝ)) else 2 ^ 72 * (K.ku : ℝ) else 0) z = 2 ^ 76 * (K.ku : ℝ) * uu2 D Y - 2 ^ 66 * (K.rb : ℝ) := by
      unfold T2
      have : ∀ a ∈ range 39, ∑ b ∈ range 39, (if a = b then if a = 0 then -(2 ^ 66 * (K.rb : ℝ)) else 2 ^ 72 * (K.ku : ℝ) else 0) * (z a * z b) = (if a = 0 then -(2 ^ 66 * (K.rb : ℝ)) else 2 ^ 72 * (K.ku : ℝ)) * z a ^ 2 := fun a ha => by
        rw [sum_eq_single a]
        · rw [if_pos rfl]; ring
        · exact fun b _ hb => by rw [if_neg (Ne.symm hb), zero_mul]
        · exact fun r => absurd ha r
      rw [sum_congr rfl this, sum_sym, if_pos rfl, hz, zg_zero]
      have : ∀ i ∈ range 19, ∑ a ∈ range 2, (if 2 * i + a + 1 = 0 then -(2 ^ 66 * (K.rb : ℝ)) else 2 ^ 72 * (K.ku : ℝ)) * zg D Y (2 * i + a + 1) ^ 2 = 2 ^ 76 * (K.ku : ℝ) * (zt D Y i 0 ^ 2 + zt D Y i 1 ^ 2) := fun i _ => by
        rw [sum_congr rfl fun a ha => by rw [if_neg (by omega), zg_succ i a (mem_range.mp ha)]]
        simp only [sum_range_succ, range_zero, sum_empty, zero_add]; ring
      rw [sum_congr rfl this, ← mul_sum]; unfold uu2; ring
    rw [dg]; ring
  rw [fo] at up
  have a1 : ∑ x ∈ range 19 ×ˢ range 3, (∑ p ∈ range 39, (lv T K.C x.1 x.2 p : ℝ) * z p) ^ 2 = (4 * 2 ^ 20) ^ 2 * ∑ i ∈ range 19, ∑ l ∈ range 3, vR D Y T K.C i l ^ 2 := by
    rw [sum_product, mul_sum]; refine sum_congr rfl fun i hi => ?_
    rw [mul_sum]; exact sum_congr rfl fun l _ => by rw [hz, lv_sum (mem_range.mp hi)]; ring
  have a2 : ∑ x ∈ range 3 ×ˢ range 3, (∑ p ∈ range 39, (cw T K.C x.1 x.2 p : ℝ) * z p) ^ 2 = (4 * 2 ^ 40) ^ 2 * ∑ k ∈ range 3, ∑ l ∈ range 3, (∑ i ∈ range 19, cC' K.C i k * vR D Y T K.C i l) ^ 2 := by
    rw [sum_product, mul_sum]; refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun l _ => by rw [hz, cw_sum]; ring
  rw [a1, a2] at up
  generalize ∑ i ∈ range 19, ∑ l ∈ range 3, vR D Y T K.C i l ^ 2 = S at up ⊢
  generalize ∑ k ∈ range 3, ∑ l ∈ range 3, (∑ i ∈ range 19, cC' K.C i k * vR D Y T K.C i l) ^ 2 = Q at up ⊢
  generalize (∑ a ∈ range 39, |z a|) ^ 2 = Z at up ⊢
  have : 1 / 2 ^ 72 * ((K.la : ℝ) * 2 ^ 40 * ((4 * 2 ^ 20) ^ 2 * S) + (K.e1 : ℝ) * ((4 * 2 ^ 40) ^ 2 * Q) + (2 ^ 76 * (K.ku : ℝ) * uu2 D Y - 2 ^ 66 * (K.rb : ℝ))) =
      2 ^ 24 * ((K.la : ℝ) / 2 ^ 12 * S + (K.e1 : ℝ) / 2 ^ 12 * Q + (K.ku : ℝ) / 2 ^ 20 * uu2 D Y - (K.rb : ℝ) / 2 ^ 30) := by ring
  rw [this] at up
  have p : (0 : ℝ) < 2 ^ 24 := by positivity
  have up := (le_div_iff₀' p).mpr up
  linarith
where T2_add' {n : ℕ} {A B : ℕ → ℕ → ℝ} {z : ℕ → ℝ} : T2 n (fun a b => A a b + B a b) z = T2 n A z + T2 n B z := by unfold T2; simp only [add_mul, sum_add_distrib]
end
end CAP.Quartic.V
