import N19.Pole.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! # The circle of the corners and the normals

Seen from a point with three neighbours, the directions of the corners `ψ₀, ψ₁, ψ₂` and of the normals `χ₀, χ₁, χ₂` of the planes through the point and
two corners alternate on a circle: the normal `χₙ` lies between `ψₙ` and `ψₙ₊₁`, at angles with the cosines `κₙ Tₙ` and `κₙ Tₙ₊₁`. All these
cosines are at least `K = 0.3466 · 1.1001`, and the six angles have the sum `2 π`. This gives bounds for every single angle. -/

namespace N19.Pole
open Real
noncomputable section

/-- The least cosine of an incidence. -/
def K : ℝ := 0.38129466

structure Ring3 (ψ₀ ψ₁ ψ₂ χ₀ χ₁ χ₂ T₀ T₁ T₂ κ₀ κ₁ κ₂ : ℝ) : Prop where
  dep : ∃ w₀ w₁ w₂ : ℝ, 0 < w₀ ∧ 0 < w₁ ∧ 0 < w₂ ∧ w₀ * cos ψ₀ + w₁ * cos ψ₁ + w₂ * cos ψ₂ = 0 ∧ w₀ * sin ψ₀ + w₁ * sin ψ₁ + w₂ * sin ψ₂ = 0
  t₀ : 0.3466 ≤ T₀
  t₁ : 0.3466 ≤ T₁
  t₂ : 0.3466 ≤ T₂
  k₀ : 1.1001 ≤ κ₀
  k₁ : 1.1001 ≤ κ₁
  k₂ : 1.1001 ≤ κ₂
  c₀₀ : cos (ψ₀ - χ₀) = κ₀ * T₀
  c₀₁ : cos (ψ₁ - χ₀) = κ₀ * T₁
  c₁₁ : cos (ψ₁ - χ₁) = κ₁ * T₁
  c₁₂ : cos (ψ₂ - χ₁) = κ₁ * T₂
  c₂₂ : cos (ψ₂ - χ₂) = κ₂ * T₂
  c₂₀ : cos (ψ₀ - χ₂) = κ₂ * T₀

namespace Ring3
variable {ψ₀ ψ₁ ψ₂ χ₀ χ₁ χ₂ T₀ T₁ T₂ κ₀ κ₁ κ₂ : ℝ} (R : Ring3 ψ₀ ψ₁ ψ₂ χ₀ χ₁ χ₂ T₀ T₁ T₂ κ₀ κ₁ κ₂)
include R

theorem rot : Ring3 ψ₁ ψ₂ ψ₀ χ₁ χ₂ χ₀ T₁ T₂ T₀ κ₁ κ₂ κ₀ := by
  obtain ⟨a, b, c, a0, b0, c0, e1, e2⟩ := R.dep
  exact ⟨⟨b, c, a, b0, c0, a0, by linarith, by linarith⟩, R.t₁, R.t₂, R.t₀, R.k₁, R.k₂, R.k₀, R.c₁₁, R.c₁₂, R.c₂₂, R.c₂₀, R.c₀₀, R.c₀₁⟩

/-- A direction in the plane. -/
theorem six : 2 * π ≤ (arccos (κ₀ * T₀) + arccos (κ₀ * T₁)) + (arccos (κ₁ * T₁) + arccos (κ₁ * T₂)) + (arccos (κ₂ * T₂) + arccos (κ₂ * T₀)) := by
  obtain ⟨a, b, c, a0, b0, c0, e1, e2⟩ := R.dep
  let d : ℝ → V := fun φ => !₂[cos φ, sin φ, 0]
  have nd : ∀ φ, ‖d φ‖ = 1 := fun φ => by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [d]
  have id : ∀ φ φ', inner ℝ (d φ) (d φ') = cos (φ' - φ) := fun φ φ' => by
    rw [cos_sub, PiLp.inner_apply, Fin.sum_univ_three]
    simp [d]
  have h := Fan.six_arc (nd ψ₀) (nd ψ₁) (nd ψ₂) (nd χ₀) (nd χ₁) (nd χ₂) a0 b0 c0 (by
    ext i; fin_cases i <;> simp [d]
    · linarith
    · linarith)
  simp only [id, R.c₀₀, R.c₀₁, R.c₁₁, R.c₁₂, R.c₂₂, R.c₂₀] at h
  exact h

omit R in
theorem low {T κ : ℝ} (hT : 0.3466 ≤ T) (hκ : 1.1001 ≤ κ) : arccos (κ * T) ≤ arccos K := by
  refine arccos_le_arccos ?_
  rw [K]; nlinarith

/-- The six angles are at most `arccos K`. -/
theorem lows : arccos (κ₀ * T₀) ≤ arccos K ∧ arccos (κ₀ * T₁) ≤ arccos K ∧ arccos (κ₁ * T₁) ≤ arccos K ∧ arccos (κ₁ * T₂) ≤ arccos K ∧
    arccos (κ₂ * T₂) ≤ arccos K ∧ arccos (κ₂ * T₀) ≤ arccos K :=
  ⟨low R.t₀ R.k₀, low R.t₁ R.k₀, low R.t₁ R.k₁, low R.t₂ R.k₁, low R.t₂ R.k₂, low R.t₀ R.k₂⟩

omit R in
theorem cosK : cos (arccos K) = K := cos_arccos (by norm_num [K]) (by norm_num [K])

omit R in
/-- `C = π - 2 arccos K`. -/
theorem C_spec : 0 ≤ π - 2 * arccos K ∧ π - 2 * arccos K ≤ π / 2 ∧ cos (π - 2 * arccos K) = 1 - 2 * K ^ 2 ∧ cos (2 * (π - 2 * arccos K)) = 2 * (1 - 2 * K ^ 2) ^ 2 - 1 := by
  have h1 : arccos K ≤ π / 2 := arccos_le_pi_div_two.mpr (by norm_num [K])
  have c : cos (π - 2 * arccos K) = 1 - 2 * K ^ 2 := by rw [cos_pi_sub, cos_two_mul, cosK]; ring
  have h2 : π / 4 ≤ arccos K := by
    rw [show π / 4 = arccos (cos (π / 4)) from (arccos_cos (by positivity) (by linarith [pi_pos])).symm]
    refine arccos_le_arccos ?_
    rw [cos_pi_div_four, K]
    have : (1.4 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  exact ⟨by linarith, by linarith, c, by rw [cos_two_mul, c]⟩

omit R in
/-- An angle that is at least `2 C - arccos K`. -/
theorem single {c : ℝ} (c1 : c ≤ 1) (h : 2 * (π - 2 * arccos K) ≤ arccos K + arccos c) : c ≤ 0.92673 := by
  by_contra! no
  obtain ⟨h1, h2, h3, h4⟩ := C_spec
  have m : arccos c ≤ arccos 0.92673 := arccos_le_arccos no.le
  have a1 : arccos K ≤ π / 2 := arccos_le_pi_div_two.mpr (by norm_num [K])
  have a2 : arccos 0.92673 ≤ π / 2 := arccos_le_pi_div_two.mpr (by norm_num)
  have k := cos_le_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ 2 * (π - 2 * arccos K)) (by linarith) (by linarith : 2 * (π - 2 * arccos K) ≤ arccos K + arccos 0.92673)
  rw [h4, cos_add, cosK, cos_arccos (by norm_num) (by norm_num), sin_arccos, sin_arccos, ← Real.sqrt_mul (by norm_num [K])] at k
  have s : √((1 - K ^ 2) * (1 - 0.92673 ^ 2)) < K * 0.92673 - (2 * (1 - 2 * K ^ 2) ^ 2 - 1) := by
    rw [Real.sqrt_lt' (by norm_num [K])]
    norm_num [K]
  linarith

theorem c00_le : κ₀ * T₀ ≤ 0.92673 := by
  have s := R.six; obtain ⟨-, l2, l3, l4, l5, l6⟩ := R.lows
  exact single (R.c₀₀ ▸ cos_le_one _) (by linarith)
theorem c01_le : κ₀ * T₁ ≤ 0.92673 := by
  have s := R.six; obtain ⟨l1, -, l3, l4, l5, l6⟩ := R.lows
  exact single (R.c₀₁ ▸ cos_le_one _) (by linarith)

theorem k_le : κ₀ ≤ 2.6738 := by
  have h := R.c00_le; have t := R.t₀; have k := R.k₀
  nlinarith

theorem t_le : T₀ ≤ 0.6447 := by
  have s := R.six; obtain ⟨-, l2, l3, l4, l5, -⟩ := R.lows
  obtain ⟨h1, h2, h3, -⟩ := C_spec
  have key : ∀ {κ : ℝ}, 1.1001 ≤ κ → κ * T₀ ≤ 1 → π - 2 * arccos K ≤ arccos (κ * T₀) → T₀ ≤ 0.6447 := by
    intro κ hκ c1 h
    have t := R.t₀
    have k := cos_le_cos_of_nonneg_of_le_pi h1 (arccos_le_pi _) h
    rw [h3, cos_arccos (by nlinarith) c1] at k
    norm_num [K] at k; nlinarith
  rcases le_total (π - 2 * arccos K) (arccos (κ₀ * T₀)) with h | h
  · exact key R.k₀ (R.c₀₀ ▸ cos_le_one _) h
  · exact key R.k₂ (R.c₂₀ ▸ cos_le_one _) (by linarith)

omit R in
theorem small : 2 * (1 - 2 * K ^ 2) ^ 2 - 1 ≤ (0.0061 : ℝ) := by norm_num [K]

omit R in
/-- The Gram determinant of three directions, for an angle `θ` that is at most `arccos g + arccos g'`. -/
theorem gram {g g' θ : ℝ} (g0 : K ≤ g) (g0' : K ≤ g') (g1 : g ≤ 1) (g1' : g' ≤ 1) (θ0 : 0 ≤ θ) (h : θ ≤ arccos g + arccos g') (x : cos θ ≤ 0.0061) :
    0 ≤ 1 - g ^ 2 - g' ^ 2 - cos θ ^ 2 + 2 * cos θ * (g * g') := by
  have kk : (0.3 : ℝ) < K := by norm_num [K]
  have a1 : arccos g ≤ π / 2 := arccos_le_pi_div_two.mpr (by linarith)
  have a2 : arccos g' ≤ π / 2 := arccos_le_pi_div_two.mpr (by linarith)
  have k := cos_le_cos_of_nonneg_of_le_pi θ0 (by linarith) h
  rw [cos_add, cos_arccos (by linarith) g1, cos_arccos (by linarith) g1', sin_arccos, sin_arccos] at k
  have s1 := Real.sq_sqrt (show 0 ≤ 1 - g ^ 2 by nlinarith)
  have s2 := Real.sq_sqrt (show 0 ≤ 1 - g' ^ 2 by nlinarith)
  have m := pow_le_pow_left₀ (by nlinarith : 0 ≤ g * g' - cos θ) (by linarith : g * g' - cos θ ≤ √(1 - g ^ 2) * √(1 - g' ^ 2)) 2
  rw [mul_pow, s1, s2] at m
  linarith

/-- Two corners. -/
theorem corners : cos (ψ₀ - ψ₁) ≤ 0.0061 ∧ 0 ≤ 1 - (1.1001 * T₀) ^ 2 - (1.1001 * T₁) ^ 2 - cos (ψ₀ - ψ₁) ^ 2 + 2 * cos (ψ₀ - ψ₁) * (1.1001 * T₀ * (1.1001 * T₁)) := by
  obtain ⟨a, b, c, a0, b0, c0, e1, e2⟩ := R.dep
  let d : ℝ → V := fun φ => !₂[cos φ, sin φ, 0]
  have nd : ∀ φ, ‖d φ‖ = 1 := fun φ => by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [d]
  have id : ∀ φ φ', inner ℝ (d φ) (d φ') = cos (φ' - φ) := fun φ φ' => by
    rw [cos_sub, PiLp.inner_apply, Fin.sum_univ_three]
    simp [d]
  have h := Fan.arc_sum (nd ψ₀) (nd ψ₁) (nd ψ₂) a0 b0 c0 (by
    ext i; fin_cases i <;> simp [d]
    · linarith
    · linarith)
  have s1 := Fan.arc_step (nd ψ₀) (nd χ₀) (nd ψ₁)
  have s2 := Fan.arc_step (nd ψ₁) (nd χ₁) (nd ψ₂)
  have s3 := Fan.arc_step (nd ψ₂) (nd χ₂) (nd ψ₀)
  simp only [id, R.c₀₀, R.c₀₁, R.c₁₁, R.c₁₂, R.c₂₂, R.c₂₀] at h s1 s2 s3
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := R.lows
  obtain ⟨h1, h2, -, h4⟩ := C_spec
  have sym : cos (ψ₁ - ψ₀) = cos (ψ₀ - ψ₁) := by rw [← cos_neg, neg_sub]
  rw [sym] at h s1
  have ce : cos (arccos (cos (ψ₀ - ψ₁))) = cos (ψ₀ - ψ₁) := cos_arccos (neg_one_le_cos _) (cos_le_one _)
  have x : cos (ψ₀ - ψ₁) ≤ 0.0061 := by
    have k := cos_le_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ 2 * (π - 2 * arccos K)) (arccos_le_pi (cos (ψ₀ - ψ₁))) (by linarith)
    rw [ce, h4] at k
    exact k.trans small
  refine ⟨x, ?_⟩
  have m0 : 1.1001 * T₀ ≤ κ₀ * T₀ := mul_le_mul_of_nonneg_right R.k₀ (by linarith [R.t₀])
  have m1 : 1.1001 * T₁ ≤ κ₀ * T₁ := mul_le_mul_of_nonneg_right R.k₀ (by linarith [R.t₁])
  have g := gram (g := 1.1001 * T₀) (g' := 1.1001 * T₁) (θ := arccos (cos (ψ₀ - ψ₁))) (by rw [K]; linarith [R.t₀]) (by rw [K]; linarith [R.t₁]) (by linarith [R.c00_le]) (by linarith [R.c01_le])
    (arccos_nonneg _) (s1.trans (add_le_add (arccos_le_arccos m0) (arccos_le_arccos m1))) (by rw [ce]; exact x)
  rwa [ce] at g

/-- The signs at the corner `1`: the two neighbours of the corner lie on different sides, the corner `2` on the side of the normal `1`. -/
theorem signs : 0 < sin (ψ₁ - χ₀) * sin (χ₁ - ψ₁) ∧ 0 < sin (ψ₁ - χ₀) * sin (ψ₂ - ψ₁) := by
  obtain ⟨a, b, c, a0, b0, c0, e1, e2⟩ := R.dep
  have x1 := R.corners.1
  have x2 := R.rot.corners.1
  -- the normal `0` is on the side of the corner `0`
  have p1 : 0 < sin (χ₀ - ψ₁) * sin (ψ₀ - ψ₁) := by
    have h := cos_sub (χ₀ - ψ₁) (ψ₀ - ψ₁)
    rw [show χ₀ - ψ₁ - (ψ₀ - ψ₁) = -(ψ₀ - χ₀) by ring, cos_neg, R.c₀₀, show χ₀ - ψ₁ = -(ψ₁ - χ₀) by ring, cos_neg, R.c₀₁] at h
    rw [show χ₀ - ψ₁ = -(ψ₁ - χ₀) by ring]
    have t0 := R.t₀; have t1 := R.t₁; have k := R.k₀; have u := R.c01_le
    have p : 0 ≤ κ₀ * T₁ := mul_nonneg (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_left x1 p
    nlinarith
  have p2 : 0 < sin (χ₁ - ψ₁) * sin (ψ₂ - ψ₁) := by
    have h := cos_sub (χ₁ - ψ₁) (ψ₂ - ψ₁)
    rw [show χ₁ - ψ₁ - (ψ₂ - ψ₁) = -(ψ₂ - χ₁) by ring, cos_neg, R.c₁₂, show χ₁ - ψ₁ = -(ψ₁ - χ₁) by ring, cos_neg, R.c₁₁] at h
    rw [show χ₁ - ψ₁ = -(ψ₁ - χ₁) by ring]
    have t1 := R.t₁; have t2 := R.t₂; have k := R.k₁; have u := R.rot.c00_le
    have sym : cos (ψ₂ - ψ₁) = cos (ψ₁ - ψ₂) := by rw [← cos_neg, neg_sub]
    rw [sym] at h
    have p : 0 ≤ κ₁ * T₁ := mul_nonneg (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_left x2 p
    nlinarith
  have d : a * sin (ψ₀ - ψ₁) + c * sin (ψ₂ - ψ₁) = 0 := by
    rw [sin_sub, sin_sub]; linear_combination cos ψ₁ * e2 - sin ψ₁ * e1
  -- signs
  have n0 : sin (ψ₀ - ψ₁) ≠ 0 := fun h => by rw [h, mul_zero] at p1; exact lt_irrefl _ p1
  have q : sin (ψ₀ - ψ₁) * sin (ψ₂ - ψ₁) < 0 := by
    have h : c * (sin (ψ₀ - ψ₁) * sin (ψ₂ - ψ₁)) = -(a * sin (ψ₀ - ψ₁) ^ 2) := by linear_combination sin (ψ₀ - ψ₁) * d
    have : 0 < a * sin (ψ₀ - ψ₁) ^ 2 := by positivity
    by_contra! k
    have := mul_nonneg c0.le k
    linarith
  have e : sin (ψ₁ - χ₀) = -sin (χ₀ - ψ₁) := by rw [← sin_neg, neg_sub]
  have r2 : 0 < sin (ψ₁ - χ₀) * sin (ψ₂ - ψ₁) := by
    rw [e]
    have m := mul_pos_of_neg_of_neg q (neg_neg_of_pos p1)
    have s : 0 < sin (ψ₀ - ψ₁) ^ 2 := by positivity
    by_contra! k
    have : sin (ψ₀ - ψ₁) * sin (ψ₂ - ψ₁) * -(sin (χ₀ - ψ₁) * sin (ψ₀ - ψ₁)) = sin (ψ₀ - ψ₁) ^ 2 * (-sin (χ₀ - ψ₁) * sin (ψ₂ - ψ₁)) := by ring
    rw [this] at m
    exact absurd m (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos s.le k))
  refine ⟨?_, r2⟩
  have m := mul_pos r2 p2
  have s : 0 < sin (ψ₂ - ψ₁) ^ 2 := by
    have : sin (ψ₂ - ψ₁) ≠ 0 := fun h => by rw [h, mul_zero] at p2; exact lt_irrefl _ p2
    positivity
  by_contra! k
  have : sin (ψ₁ - χ₀) * sin (ψ₂ - ψ₁) * (sin (χ₁ - ψ₁) * sin (ψ₂ - ψ₁)) = sin (ψ₂ - ψ₁) ^ 2 * (sin (ψ₁ - χ₀) * sin (χ₁ - ψ₁)) := by ring
  rw [this] at m
  exact absurd m (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos s.le k))

omit R in
/-- The cosine of a sum of two angles whose sines have the same sign. -/
theorem cos_add_abs {x y : ℝ} (h : 0 < sin x * sin y) : cos (x + y) = cos (arccos (cos x) + arccos (cos y)) := by
  have sq : ∀ x : ℝ, √(1 - cos x ^ 2) = |sin x| := fun x => by rw [← sin_sq, sqrt_sq_eq_abs]
  rw [cos_add, cos_add, cos_arccos (neg_one_le_cos _) (cos_le_one _), cos_arccos (neg_one_le_cos _) (cos_le_one _), sin_arccos, sin_arccos, sq, sq, ← abs_mul, abs_of_pos h]

/-- Two normals. -/
theorem normals : cos (χ₀ - χ₁) ≤ 0.0061 ∧ 0 ≤ 1 - (0.3466 * κ₀) ^ 2 - (0.3466 * κ₁) ^ 2 - cos (χ₀ - χ₁) ^ 2 + 2 * cos (χ₀ - χ₁) * (0.3466 * κ₀ * (0.3466 * κ₁)) := by
  have s := R.signs.1
  have e : cos (χ₀ - χ₁) = cos (arccos (κ₀ * T₁) + arccos (κ₁ * T₁)) := by
    rw [← R.c₀₁, ← R.c₁₁, show cos (ψ₁ - χ₁) = cos (χ₁ - ψ₁) by rw [← cos_neg, neg_sub], ← cos_add_abs s, show ψ₁ - χ₀ + (χ₁ - ψ₁) = -(χ₀ - χ₁) by ring, cos_neg]
  have six := R.six
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := R.lows
  obtain ⟨h1, h2, -, h4⟩ := C_spec
  have a1 : arccos K ≤ π / 2 := arccos_le_pi_div_two.mpr (by norm_num [K])
  have x : cos (arccos (κ₀ * T₁) + arccos (κ₁ * T₁)) ≤ 0.0061 := by
    have k := cos_le_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ 2 * (π - 2 * arccos K)) (by linarith : arccos (κ₀ * T₁) + arccos (κ₁ * T₁) ≤ π) (by linarith)
    rw [h4] at k
    exact k.trans small
  rw [e]
  refine ⟨x, ?_⟩
  have m0 : 0.3466 * κ₀ ≤ κ₀ * T₁ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left R.t₁ (by linarith [R.k₀])
  have m1 : 0.3466 * κ₁ ≤ κ₁ * T₁ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left R.t₁ (by linarith [R.k₁])
  exact gram (by rw [K]; linarith [R.k₀]) (by rw [K]; linarith [R.k₁]) (by linarith [R.c01_le]) (by linarith [R.rot.c00_le]) (add_nonneg (arccos_nonneg _) (arccos_nonneg _))
    (add_le_add (arccos_le_arccos m0) (arccos_le_arccos m1)) x

/-- A normal and the opposite corner. -/
theorem opposite : cos (ψ₂ - χ₀) ≤ -0.9221 := by
  have s := R.signs.2
  obtain ⟨a, b, c, a0, b0, c0, e1, e2⟩ := R.dep
  let d : ℝ → V := fun φ => !₂[cos φ, sin φ, 0]
  have nd : ∀ φ, ‖d φ‖ = 1 := fun φ => by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [d]
  have id : ∀ φ φ', inner ℝ (d φ) (d φ') = cos (φ' - φ) := fun φ φ' => by
    rw [cos_sub, PiLp.inner_apply, Fin.sum_univ_three]
    simp [d]
  have h := Fan.arc_sum (nd ψ₀) (nd ψ₁) (nd ψ₂) a0 b0 c0 (by
    ext i; fin_cases i <;> simp [d]
    · linarith
    · linarith)
  have s1 := Fan.arc_step (nd ψ₀) (nd χ₀) (nd ψ₁)
  have s2 := Fan.arc_step (nd ψ₁) (nd χ₁) (nd ψ₂)
  have s3 := Fan.arc_step (nd ψ₂) (nd χ₂) (nd ψ₀)
  simp only [id, R.c₀₀, R.c₀₁, R.c₁₁, R.c₁₂, R.c₂₂, R.c₂₀] at h s1 s2 s3
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := R.lows
  obtain ⟨h1, h2, -, -⟩ := C_spec
  have e : cos (ψ₂ - χ₀) = cos (arccos (κ₀ * T₁) + arccos (cos (ψ₂ - ψ₁))) := by
    rw [← R.c₀₁, ← cos_add_abs s]; congr 1; ring
  rw [e]
  obtain ⟨u, hu⟩ : ∃ u, u = arccos (κ₀ * T₁) + arccos (cos (ψ₂ - ψ₁)) := ⟨_, rfl⟩
  have u1 : u ≤ 3 * arccos K := by linarith
  have u2 : 2 * π - 3 * arccos K ≤ u := by linarith
  rw [← hu]
  have a1 : arccos K ≤ π / 2 := arccos_le_pi_div_two.mpr (by norm_num [K])
  have k : cos (3 * arccos K - π) ≤ cos (π - u) := by
    rw [← cos_abs (π - u)]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) (abs_le.mpr ⟨by linarith, by linarith⟩)
  rw [cos_sub_pi, cos_pi_sub, cos_three_mul, cosK] at k
  norm_num [K] at k; linarith

end Ring3
end
end N19.Pole
