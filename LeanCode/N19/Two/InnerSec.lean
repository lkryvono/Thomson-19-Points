import N19.Two.InnerNum

/-! Two points cannot lie inside the same 3-cycle. -/

namespace N19.Fan
open scoped RealInnerProductSpace
noncomputable section

/-- One plane and one of its corners, seen from `l`. -/
theorem inc_vec {l a n : V} (hl : ‖l‖ = 1) (ha : ‖a‖ = 1) (hn : ‖n‖ = 1) {s : ℝ} (s0 : 0.74 ≤ s) (s1 : s < 1) (na : ⟪n, a⟫ = s)
    (nl : ⟪l, n⟫ ≤ s) (t0 : 0.0952 ≤ ⟪l, a⟫) (t1 : ⟪l, a⟫ ≤ 0.7855) :
    ⟪l, a⟫ ^ 2 < 1 ∧ ⟪l, n⟫ ^ 2 < 1 ∧ 0.381 ≤ ⟪hat l n, hat l a⟫ ∧ (⟪l, a⟫ ≤ 0.25 → 0.719 ≤ ⟪hat l n, hat l a⟫) ∧
      (0.25 ≤ ⟪l, a⟫ → inc ⟪l, a⟫ ≤ ⟪hat l n, hat l a⟫) ∧
      (0.25 ≤ ⟪l, a⟫ → ⟪l, n⟫ ≤ 0.562 * s → 0.463 + 0.32 * ⟪l, a⟫ ≤ ⟪hat l n, hat l a⟫) := by
  have cs : (s - ⟪l, n⟫ * ⟪l, a⟫) ^ 2 ≤ (1 - ⟪l, n⟫ ^ 2) * (1 - ⟪l, a⟫ ^ 2) := by
    have h1 := real_inner_mul_inner_self_le (perp l n) (perp l a)
    rw [perp_inner hl, perp_inner hl, perp_inner hl, na, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hn, ha] at h1
    calc _ = (s - ⟪l, n⟫ * ⟪l, a⟫) * (s - ⟪l, n⟫ * ⟪l, a⟫) := sq _
      _ ≤ _ := h1
      _ = _ := by ring
  have key := hat_inner hl hn ha (l := l)
  rw [na] at key
  generalize ⟪hat l n, hat l a⟫ = k at key ⊢
  generalize ⟪l, n⟫ = m at *
  generalize ⟪l, a⟫ = t at *
  clear hl ha hn na
  have tt : t ^ 2 < 1 := by nlinarith only [t0, t1]
  have gap : 0 < s - m * t := by nlinarith only [mul_le_mul_of_nonneg_right nl (by linarith only [t0] : (0 : ℝ) ≤ t), t1, s0]
  have mm : m ^ 2 < 1 := by
    by_contra! bad
    have : 0 < (s - m * t) ^ 2 := by positivity
    nlinarith only [this, cs, mul_nonneg (sub_nonneg.mpr bad) (sub_nonneg.mpr tt.le)]
  replace key := key mm tt
  have S0 : 0 < Real.sqrt (1 - m ^ 2) * Real.sqrt (1 - t ^ 2) :=
    mul_pos (Real.sqrt_pos.mpr (sub_pos.mpr mm)) (Real.sqrt_pos.mpr (sub_pos.mpr tt))
  have use : ∀ {c : ℝ}, c * (Real.sqrt (1 - m ^ 2) * Real.sqrt (1 - t ^ 2)) ≤ s - m * t → c ≤ k := fun h =>
    le_of_mul_le_mul_right (h.trans_eq key.symm) S0
  have b2 : t ≤ 0.25 → 0.719 ≤ k := fun h => use (inc_far s0 nl mm (by linarith only [t0]) h)
  have b3 : 0.25 ≤ t → inc t ≤ k := fun h => use (inc_low s0 s1 nl mm h t1)
  refine ⟨tt, mm, ?_, b2, b3, fun h g => use (inc_high s0 g mm h t1)⟩
  rcases le_total t 0.25 with h | h
  · linarith only [b2 h]
  · have := b3 h; rw [inc] at this; linarith only [this, t1]

theorem sector_num {x y z s m ta tb : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (z0 : 0 ≤ z) (sum : 1 / 0.7855 ≤ x + y + z)
    (low : x * m + (y + z) * s ≤ s) (dot : x + y * ta + z * tb ≤ 0.7855) (a0 : 0.25 ≤ ta) (b0 : 0.25 ≤ tb) (s0 : 0.74 ≤ s) :
    m ≤ 0.562 * s := by
  have x1 : x ≤ 0.623 := by nlinarith [mul_le_mul_of_nonneg_left a0 y0, mul_le_mul_of_nonneg_left b0 z0]
  by_contra! bad
  have h1 : 0.273 * s ≤ x * (s - m) := by nlinarith
  nlinarith [mul_nonneg x0 (by linarith : (0 : ℝ) ≤ m - 0.562 * s), mul_nonneg (sub_nonneg.mpr x1) (by linarith : (0 : ℝ) ≤ s)]

/-- `l'` lies in the sector of `l, a, b`. -/
theorem sector_false {l l' a b c p q r : V} (hl : ‖l‖ = 1) (hl' : ‖l'‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1) {sp sq sr : ℝ} (p0 : 0.74 ≤ sp) (q0 : 0.74 ≤ sq) (r0 : 0.74 ≤ sr)
    (p1 : sp < 1) (q1 : sq < 1) (r1 : sr < 1) (pa : ⟪p, a⟫ = sp) (pb : ⟪p, b⟫ = sp) (qb : ⟪q, b⟫ = sq) (qc : ⟪q, c⟫ = sq)
    (rc : ⟪r, c⟫ = sr) (ra : ⟪r, a⟫ = sr) (pl : ⟪l, p⟫ ≤ sp) (ql : ⟪l, q⟫ ≤ sq) (rl : ⟪l, r⟫ ≤ sr) (pl' : ⟪l', p⟫ ≤ sp)
    (ta : 0.0952 ≤ ⟪l, a⟫) (tb : 0.0952 ≤ ⟪l, b⟫) (tc : 0.0952 ≤ ⟪l, c⟫) (ta1 : ⟪l, a⟫ ≤ 0.7855) (tb1 : ⟪l, b⟫ ≤ 0.7855) (tc1 : ⟪l, c⟫ ≤ 0.7855)
    (ta' : ⟪l', a⟫ ≤ 0.7855) (tb' : ⟪l', b⟫ ≤ 0.7855) (ll : ⟪l', l⟫ ≤ 0.7855) {u v w : ℝ} (u0 : 0 < u) (v0 : 0 < v) (w0 : 0 < w)
    (e : l = u • a + v • b + w • c) {x y z : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (z0 : 0 ≤ z) (e' : l' = x • l + y • a + z • b) : False := by
  have Ipa := inc_vec hl ha hp p0 p1 pa pl ta ta1
  have Ipb := inc_vec hl hb hp p0 p1 pb pl tb tb1
  have Iqb := inc_vec hl hb hq q0 q1 qb ql tb tb1
  have Iqc := inc_vec hl hc hq q0 q1 qc ql tc tc1
  have Irc := inc_vec hl hc hr r0 r1 rc rl tc tc1
  have Ira := inc_vec hl ha hr r0 r1 ra rl ta ta1
  have dep := hat_dependent hl ha hb hc Ipa.1 Ipb.1 Iqc.1 e
  have na := hat_norm hl ha Ipa.1; have nb := hat_norm hl hb Ipb.1; have nc := hat_norm hl hc Iqc.1
  have np := hat_norm hl hp Ipa.2.1; have nq := hat_norm hl hq Iqb.2.1; have nr := hat_norm hl hr Irc.2.1
  have six := six_arc na nb nc np nq nr (mul_pos u0 (perp_pos hl ha Ipa.1)) (mul_pos v0 (perp_pos hl hb Ipb.1))
    (mul_pos w0 (perp_pos hl hc Iqc.1)) dep
  have le1 {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : ⟪x, y⟫ ≤ 1 := by have := real_inner_le_norm x y; rwa [hx, hy, one_mul] at this
  have s1 := Real.arccos_le_arccos Ipa.2.2.1; have s2 := Real.arccos_le_arccos Ipb.2.2.1; have s3 := Real.arccos_le_arccos Iqb.2.2.1
  have s4 := Real.arccos_le_arccos Iqc.2.2.1; have s5 := Real.arccos_le_arccos Irc.2.2.1; have s6 := Real.arccos_le_arccos Ira.2.2.1
  -- four incidences of the least cosine and two of `0.719` have a sum below `2 π`
  have far : 2 * Real.arccos 0.719 + 4 * Real.arccos 0.381 < 2 * Real.pi := by
    by_contra! h
    have := three_arc (c₁ := 0.719) (c₂ := 0.381) (c₃ := 0.381) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith)
    norm_num at this
  have a0 : 0.25 ≤ ⟪l, a⟫ := by
    by_contra! h
    linarith [Real.arccos_le_arccos (Ipa.2.2.2.1 h.le), Real.arccos_le_arccos (Ira.2.2.2.1 h.le)]
  have b0 : 0.25 ≤ ⟪l, b⟫ := by
    by_contra! h
    linarith [Real.arccos_le_arccos (Ipb.2.2.2.1 h.le), Real.arccos_le_arccos (Iqb.2.2.2.1 h.le)]
  have one : ⟪l', l'⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hl']; norm_num
  have sum : 1 / 0.7855 ≤ x + y + z := by
    have h := one
    nth_rw 2 [e'] at h
    simp only [inner_add_right, real_inner_smul_right] at h
    rw [div_le_iff₀ (by norm_num)]
    linarith [mul_le_mul_of_nonneg_left ll x0, mul_le_mul_of_nonneg_left ta' y0, mul_le_mul_of_nonneg_left tb' z0]
  have low : x * ⟪l, p⟫ + (y + z) * sp ≤ sp := by
    have h := pl'
    rw [e'] at h
    simp only [inner_add_left, real_inner_smul_left] at h
    rw [real_inner_comm p a, real_inner_comm p b, pa, pb] at h
    linarith
  have dot : x + y * ⟪l, a⟫ + z * ⟪l, b⟫ ≤ 0.7855 := by
    have h := ll
    rw [e'] at h
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hl] at h
    rw [real_inner_comm l a, real_inner_comm l b] at h
    linarith
  have m := sector_num x0 y0 z0 sum low dot a0 b0 p0
  have h1 := Ipa.2.2.2.2.2 a0 m
  have h2 := Ipb.2.2.2.2.2 b0 m
  have h3 := Iqb.2.2.2.2.1 b0
  have h4 := Ira.2.2.2.2.1 a0
  rcases le_total Real.pi (Real.arccos ⟪hat l p, hat l a⟫ + Real.arccos ⟪hat l r, hat l a⟫ + Real.arccos ⟪hat l r, hat l c⟫) with g | g
  · exact corner_false a0 ta1 h1 h4 Irc.2.2.1 (le1 np na) (le1 nr na) (le1 nr nc) g
  · exact corner_false b0 tb1 h2 h3 Iqc.2.2.1 (le1 np nb) (le1 nq nb) (le1 nq nc) (by linarith)

end
end N19.Fan
