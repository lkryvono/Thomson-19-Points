import N19.Pole.Angle

/-! Two points cannot lie inside the same 3-cycle: numerical part. Seen from an inner point `l`, the normal of a plane and a corner of the
plane have an angle whose cosine is bounded from below by functions of the product of `l` and the corner. -/

namespace N19.Fan
open scoped RealInnerProductSpace
noncomputable section

theorem cos_mid {s m t k : ℝ} (s0 : 0.74 ≤ s) (ms : m ≤ s) (m1 : m ^ 2 < 1) (t0 : 0 ≤ t) (t1 : t < 1)
    (h : k ^ 2 * (1 - t ^ 2) ≤ 0.74 ^ 2 - t ^ 2) :
    k * (Real.sqrt (1 - m ^ 2) * Real.sqrt (1 - t ^ 2)) ≤ s - m * t := by
  have gap : 0 ≤ s - m * t := by nlinarith [mul_le_mul_of_nonneg_right ms t0]
  have pm : 0 ≤ 1 - m ^ 2 := by linarith
  have pt : 0 ≤ 1 - t ^ 2 := by nlinarith
  refine abs_le_of_sq_le_sq' ?_ gap |>.2
  rw [mul_pow, mul_pow, Real.sq_sqrt pm, Real.sq_sqrt pt]
  have a : (s ^ 2 - t ^ 2) * (1 - m ^ 2) ≤ (s - m * t) ^ 2 := by nlinarith [sq_nonneg (t - s * m)]
  have ww : 0.74 ^ 2 ≤ s ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h pm, mul_le_mul_of_nonneg_right ww pm]

/-- The lower bound for the cosine of an incidence. -/
def inc (t : ℝ) : ℝ := 0.381 + 0.63 * (0.7855 - t)

theorem inc_low {s m t : ℝ} (s0 : 0.74 ≤ s) (s1 : s < 1) (ms : m ≤ s) (m1 : m ^ 2 < 1) (t0 : 0.25 ≤ t) (t1 : t ≤ 0.7855) :
    inc t * (Real.sqrt (1 - m ^ 2) * Real.sqrt (1 - t ^ 2)) ≤ s - m * t := by
  rcases le_total (0.74 ^ 2) t with h | h
  · refine cos_near (by norm_num) s0 s1 ms m1 (by linarith) h ?_
    rw [inc]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr t1), mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr t1)) (sub_nonneg.mpr h)]
  · refine cos_mid s0 ms m1 (by linarith) (by linarith) ?_
    rw [inc]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr t0), mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr t0)) (sub_nonneg.mpr h),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr t0)) (sub_nonneg.mpr t0), mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr t0)) (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr t0))]

theorem inc_far {s m t : ℝ} (s0 : 0.74 ≤ s) (ms : m ≤ s) (m1 : m ^ 2 < 1) (t0 : 0 ≤ t) (t1 : t ≤ 0.25) :
    0.719 * (Real.sqrt (1 - m ^ 2) * Real.sqrt (1 - t ^ 2)) ≤ s - m * t :=
  cos_mid s0 ms m1 t0 (by linarith) (by nlinarith)

/-- A polynomial of the degree four that is positive between `0.25` and `0.7855`. -/
theorem high_pos {t : ℝ} (t0 : 0.25 ≤ t) (t1 : t ≤ 0.7855) : (0.463 + 0.32 * t) ^ 2 * (1 - t ^ 2) * (1 - 0.562 ^ 2 * 0.74 ^ 2) ≤ 0.74 ^ 2 * (1 - 0.562 * t) ^ 2 := by
  nlinarith [sq_nonneg (t * (t - 0.706)), sq_nonneg (t - 0.706), mul_nonneg (sub_nonneg.mpr t0) (sub_nonneg.mpr t1),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr t0) (sub_nonneg.mpr t1)) (sq_nonneg (t - 0.706)), mul_nonneg (mul_nonneg (sub_nonneg.mpr t0) (sub_nonneg.mpr t1)) (by linarith : 0 ≤ t)]

/-- The bound for a plane that lies clearly above `l`. -/
theorem inc_high {s m t : ℝ} (s0 : 0.74 ≤ s) (ms : m ≤ 0.562 * s) (m1 : m ^ 2 < 1) (t0 : 0.25 ≤ t) (t1 : t ≤ 0.7855) :
    (0.463 + 0.32 * t) * (Real.sqrt (1 - m ^ 2) * Real.sqrt (1 - t ^ 2)) ≤ s - m * t := by
  have gap : 0 ≤ s - m * t := by nlinarith
  have pm : 0 ≤ 1 - m ^ 2 := by linarith
  have pt : 0 ≤ 1 - t ^ 2 := by nlinarith
  refine abs_le_of_sq_le_sq' ?_ gap |>.2
  rw [mul_pow, mul_pow, Real.sq_sqrt pm, Real.sq_sqrt pt]
  have hp := high_pos t0 t1
  obtain ⟨q, hq⟩ : ∃ q, q = (0.463 + 0.32 * t) ^ 2 * (1 - t ^ 2) := ⟨_, rfl⟩
  rw [show (0.463 + 0.32 * t) ^ 2 * ((1 - m ^ 2) * (1 - t ^ 2)) = q * (1 - m ^ 2) by rw [hq]; ring]
  rw [← hq] at hp
  have q0 : 0 ≤ q := by rw [hq]; exact mul_nonneg (sq_nonneg _) pt
  -- the difference is monotone in `m`
  have mono : (t ^ 2 + q) * 0.562 ≤ t := by
    have : q ≤ 0.3 := by rw [hq]; nlinarith [mul_nonneg (sub_nonneg.mpr t0) (sub_nonneg.mpr t1), sq_nonneg (t - 0.45), sq_nonneg (t * (t - 0.45))]
    nlinarith
  have at1 : q * (1 - (0.562 * s) ^ 2) ≤ (s - 0.562 * s * t) ^ 2 := by
    have ss : 0.74 ^ 2 ≤ s ^ 2 := by nlinarith
    have c : 0 ≤ (1 - 0.562 * t) ^ 2 + q * 0.562 ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right ss c]
  have d : 0 ≤ (0.562 * s - m) * (2 * s * t - (t ^ 2 + q) * (0.562 * s + m)) := by
    refine mul_nonneg (by linarith) ?_
    have tq : 0 ≤ t ^ 2 + q := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : 0.562 * s + m ≤ 2 * (0.562 * s)) tq, mul_le_mul_of_nonneg_right mono (by linarith : (0 : ℝ) ≤ 2 * s)]
  nlinarith

/-- The two incidences at a corner and one more angle. -/
theorem corner_false {t a b c : ℝ} (t0 : 0.25 ≤ t) (t1 : t ≤ 0.7855) (ha : 0.463 + 0.32 * t ≤ a) (hb : inc t ≤ b) (hc : 0.381 ≤ c) (a1 : a ≤ 1) (b1 : b ≤ 1)
    (c1 : c ≤ 1) (h : Real.pi ≤ Real.arccos a + Real.arccos b + Real.arccos c) : False := by
  rw [inc] at hb
  have hl : (0 : ℝ) ≤ 0.381 + 0.63 * (0.7855 - t) := by linarith
  have m := Real.arccos_le_arccos ha
  have m' := Real.arccos_le_arccos hb
  have m'' := Real.arccos_le_arccos hc
  have k := three_arc (c₁ := 0.463 + 0.32 * t) (c₂ := 0.381 + 0.63 * (0.7855 - t)) (c₃ := 0.381) (by linarith) hl (by norm_num) (ha.trans a1) (hb.trans b1) (by norm_num) (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr t0) (sub_nonneg.mpr t1)]

end
end N19.Fan
