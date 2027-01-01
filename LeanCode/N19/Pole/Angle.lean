import N19.Fan.Plane
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-! Angles between directions. Three directions `a, b, c` with a positive linear relation have angles of sum `2 π`, so that six angles
that connect them in a circle have a sum of at least `2 π`. -/

namespace N19.Fan
open scoped RealInnerProductSpace Real
open InnerProductGeometry
noncomputable section

theorem angle_unit {u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : angle u v = Real.arccos ⟪u, v⟫ := by rw [angle, hu, hv, mul_one, div_one]

theorem angle_sum {a b c : V} {x y z : ℝ} (hb : b ≠ 0) (x0 : 0 < x) (y0 : 0 < y) (z0 : 0 < z) (e : x • a + y • b + z • c = 0) :
    angle a b + angle b c + angle c a = 2 * π := by
  have h := angle_add_angle_sub_add_angle_sub_eq_pi (x • a) (y := -(y • b)) (neg_ne_zero.mpr (smul_ne_zero y0.ne' hb))
  have e1 : x • a - -(y • b) = -(z • c) := by rw [sub_neg_eq_add]; exact eq_neg_of_add_eq_zero_left e
  have e2 : -(y • b) - x • a = z • c := by rw [← neg_sub, e1, neg_neg]
  rw [e1, e2, angle_neg_right, angle_neg_right, angle_neg_left, angle_smul_left_of_pos _ _ x0, angle_smul_right_of_pos _ _ y0,
    angle_smul_left_of_pos _ _ x0, angle_smul_right_of_pos _ _ z0, angle_smul_left_of_pos _ _ y0, angle_smul_right_of_pos _ _ z0] at h
  rw [angle_comm c a]; linarith

theorem arc_step {u v w : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) : Real.arccos ⟪u, w⟫ ≤ Real.arccos ⟪v, u⟫ + Real.arccos ⟪v, w⟫ := by
  have h := angle_le_angle_add_angle u v w
  rwa [angle_unit hu hw, angle_unit hu hv, angle_unit hv hw, real_inner_comm v u] at h

/-- The three angles of the corners. -/
theorem arc_sum {a b c : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) {x y z : ℝ} (x0 : 0 < x) (y0 : 0 < y) (z0 : 0 < z)
    (e : x • a + y • b + z • c = 0) : Real.arccos ⟪a, b⟫ + Real.arccos ⟪b, c⟫ + Real.arccos ⟪c, a⟫ = 2 * π := by
  have h := angle_sum (norm_ne_zero_iff.mp (by rw [hb]; exact one_ne_zero)) x0 y0 z0 e
  rwa [angle_unit ha hb, angle_unit hb hc, angle_unit hc ha] at h

/-- **Six incidences**: the angles between the normals and the corners. -/
theorem six_arc {a b c p q r : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1) {x y z : ℝ}
    (x0 : 0 < x) (y0 : 0 < y) (z0 : 0 < z) (e : x • a + y • b + z • c = 0) :
    2 * π ≤ (Real.arccos ⟪p, a⟫ + Real.arccos ⟪p, b⟫) + (Real.arccos ⟪q, b⟫ + Real.arccos ⟪q, c⟫) + (Real.arccos ⟪r, c⟫ + Real.arccos ⟪r, a⟫) := by
  rw [← arc_sum ha hb hc x0 y0 z0 e]
  exact add_le_add (add_le_add (arc_step ha hp hb) (arc_step hb hq hc)) (arc_step hc hr ha)

/-- Three angles of sum at least `π`. -/
theorem three_arc {c₁ c₂ c₃ : ℝ} (h1 : 0 ≤ c₁) (h2 : 0 ≤ c₂) (h3 : 0 ≤ c₃) (g1 : c₁ ≤ 1) (g2 : c₂ ≤ 1) (g3 : c₃ ≤ 1)
    (h : π ≤ Real.arccos c₁ + Real.arccos c₂ + Real.arccos c₃) : c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 + 2 * c₁ * c₂ * c₃ ≤ 1 := by
  have a1 := Real.arccos_le_pi_div_two.mpr h1
  have a2 := Real.arccos_le_pi_div_two.mpr h2
  have k := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.arccos_le_pi c₃] : 0 ≤ π - Real.arccos c₃) (by linarith) (by linarith : π - Real.arccos c₃ ≤ Real.arccos c₁ + Real.arccos c₂)
  rw [Real.cos_pi_sub, Real.cos_add, Real.cos_arccos (by linarith) g1, Real.cos_arccos (by linarith) g2, Real.cos_arccos (by linarith) g3, Real.sin_arccos, Real.sin_arccos] at k
  have s1 := Real.sq_sqrt (show 0 ≤ 1 - c₁ ^ 2 by nlinarith)
  have s2 := Real.sq_sqrt (show 0 ≤ 1 - c₂ ^ 2 by nlinarith)
  have m := pow_le_pow_left₀ (by positivity : 0 ≤ c₁ * c₂ + c₃) (by linarith : c₁ * c₂ + c₃ ≤ √(1 - c₁ ^ 2) * √(1 - c₂ ^ 2)) 2
  rw [mul_pow, s1, s2] at m
  linarith

end
end N19.Fan
