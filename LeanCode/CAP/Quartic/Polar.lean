module

public import CAP.Slab.Align
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# From a tube to a chart

`c` is a configuration of `n` unit vectors in `ℝ³`, `G = cᵀ c`, and `g = n / 3`. The function `F = ∑ (δ_ij - (c G⁻¹ cᵀ)_ij) ⟪y_i, y_j⟫` is the square of the distance of `Y` from the space of the
linear images of `c`; it is linear in the inner products. If `F` is small and the sum of the squares of the inner products is close to its least value `n² / 3`, then a rotation of `Y` is close to `c`.
-/

@[expose] public section
noncomputable section
namespace CAP.Quartic.Polar
open Finset Matrix
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace Matrix.frobeniusNormedRing

variable {m n : ℕ}
theorem norm_sq (A : Matrix (Fin m) (Fin n) ℝ) : ‖A‖ ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity)]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp
theorem norm_sq_trace (A : Matrix (Fin m) (Fin n) ℝ) : ‖A‖ ^ 2 = trace (Aᵀ * A) := by
  rw [norm_sq, trace, sum_comm]
  exact sum_congr rfl fun j _ => by rw [diag_apply, mul_apply]; exact sum_congr rfl fun i _ => by rw [transpose_apply, sq]
/-- the inequality of Cauchy and Schwarz -/
theorem trace_le (A B : Matrix (Fin m) (Fin n) ℝ) : |trace (Aᵀ * B)| ≤ ‖A‖ * ‖B‖ := by
  have e : trace (Aᵀ * B) = ∑ x : Fin m × Fin n, A x.1 x.2 * B x.1 x.2 := by
    rw [trace, Fintype.sum_prod_type_right]
    exact sum_congr rfl fun j _ => by rw [diag_apply, mul_apply]; exact sum_congr rfl fun i _ => by rw [transpose_apply]
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [e, mul_pow, norm_sq, norm_sq, ← Fintype.sum_prod_type' fun i j => A i j ^ 2, ← Fintype.sum_prod_type' fun i j => B i j ^ 2]
  exact sum_mul_sq_le_sq_mul_sq univ (fun x : Fin m × Fin n => A x.1 x.2) fun x => B x.1 x.2
/-- a product with a positive semidefinite matrix in the middle -/
theorem trace_nonneg {P D : Matrix (Fin 3) (Fin 3) ℝ} (hP : ∀ u : Fin 3 → ℝ, 0 ≤ ∑ k, ∑ l, u k * u l * P k l) (hD : Dᵀ = D) : 0 ≤ trace (D * P * D) := by
  rw [trace]
  refine sum_nonneg fun i _ => ?_
  have e : diag (D * P * D) i = ∑ k, ∑ l, D i k * D i l * P k l := by
    rw [diag_apply, mul_apply]
    have : ∀ l, (D * P) i l * D l i = ∑ k, D i k * D i l * P k l := fun l => by
      rw [mul_apply, sum_mul]; exact sum_congr rfl fun k _ => by rw [show D l i = D i l from congrFun (congrFun hD i) l]; ring
    rw [sum_congr rfl fun l _ => this l, sum_comm]
  rw [e]; exact hP _

/-- **The polar estimate.** `P = cᵀ Z` is symmetric and positive semidefinite, `N` the inverse of `G = cᵀ c`. -/
theorem polar {C Z : Matrix (Fin 19) (Fin 3) ℝ} {N : Matrix (Fin 3) (Fin 3) ℝ} {g dY dF ga nu b x x1 x2 : ℝ} (hg : 0 < g) (hN : (Cᵀ * C) * N = 1) (hNs : Nᵀ = N) (hs : (Cᵀ * Z)ᵀ = Cᵀ * Z)
    (hp : ∀ u : Fin 3 → ℝ, 0 ≤ ∑ k, ∑ l, u k * u l * (Cᵀ * Z) k l) (tC : trace (Cᵀ * C) = 19) (tZ : trace (Zᵀ * Z) = 19) (hW : ‖Zᵀ * Z - g • (1 : Matrix (Fin 3) (Fin 3) ℝ)‖ ≤ dY)
    (hF : 19 - trace (Cᵀ * Z * N * (Cᵀ * Z)) ≤ dF) (hG : ‖Cᵀ * C - g • (1 : Matrix (Fin 3) (Fin 3) ℝ)‖ ≤ ga) (hn : ‖N - g⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ)‖ ≤ nu)
    (hb : dY + dF + ga ≤ b) (h1 : 0 < 1 - ga / g - 31 * nu) (hG30 : ‖Cᵀ * C‖ ≤ 12) (hx : b ≤ x * (1 - ga / g - 31 * nu)) (h2 : 0 < 2 - (g⁻¹ + nu) * x)
    (hx1 : b ≤ x1 * (2 - (g⁻¹ + nu) * x)) (h3 : 0 < 2 - (g⁻¹ + nu) * x1) (hx2 : b ≤ x2 * (2 - (g⁻¹ + nu) * x1)) : ‖Z - C‖ ^ 2 ≤ dF + (g⁻¹ + nu) * x2 ^ 2 := by
  set G := Cᵀ * C with hGd
  set P := Cᵀ * Z with hPd
  set W := Zᵀ * Z with hWd
  have Gs : Gᵀ = G := by rw [hGd, transpose_mul, transpose_transpose]
  have hN' : N * G = 1 := mul_eq_one_comm.mp hN
  have nu0 : 0 ≤ nu := (norm_nonneg _).trans hn
  have ga0 : 0 ≤ ga := (norm_nonneg _).trans hG
  have gi : 0 < g⁻¹ := inv_pos.mpr hg
  -- the residual
  let E := Z - C * (N * P)
  have EE : Eᵀ * E = W - P * N * P := by
    have : Eᵀ = Zᵀ - P * N * Cᵀ := by show (Z - C * (N * P))ᵀ = _; rw [transpose_sub, transpose_mul, transpose_mul, hs, hNs]
    rw [this]
    show (Zᵀ - P * N * Cᵀ) * (Z - C * (N * P)) = _
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    have a1 : Zᵀ * (C * (N * P)) = P * N * P := by
      rw [← Matrix.mul_assoc, show Zᵀ * C = P by rw [← hs, hPd, transpose_mul, transpose_transpose]]; exact (Matrix.mul_assoc P N P).symm
    have a2 : P * N * Cᵀ * Z = P * N * P := by rw [Matrix.mul_assoc, ← hPd]
    have a3 : P * N * Cᵀ * (C * (N * P)) = P * N * P := by
      have : P * N * Cᵀ * (C * (N * P)) = P * N * (Cᵀ * C) * (N * P) := by simp only [Matrix.mul_assoc]
      rw [this, ← hGd, Matrix.mul_assoc P N G, hN', Matrix.mul_one]; exact (Matrix.mul_assoc P N P).symm
    rw [a1, a2, a3]; abel
  have Es : ‖E‖ ^ 2 = 19 - trace (P * N * P) := by rw [norm_sq_trace, EE, trace_sub, tZ]
  have dF0 : 0 ≤ dF := (sq_nonneg ‖E‖).trans (Es.trans_le hF)
  have En : ‖W - P * N * P‖ ≤ dF := by
    rw [← EE]
    refine (Matrix.frobenius_norm_mul _ _).trans ?_
    rw [Matrix.frobenius_norm_transpose, ← sq]; exact Es.trans_le hF
  set D := P - G with hDd
  have Ds : Dᵀ = D := by rw [hDd, transpose_sub, hs, Gs]
  -- the difference of the squares
  have d2 : P * N * P - G = D + D + D * N * D := by
    have a : D * N * D = P * N * P - P - P + G := by
      rw [hDd, sub_mul, sub_mul, mul_sub, mul_sub, hN, Matrix.one_mul, Matrix.one_mul, Matrix.mul_assoc P N G, hN', Matrix.mul_one]; abel
    rw [a, hDd]; abel
  have n2 : ‖P * N * P - G‖ ≤ b := by
    have : P * N * P - G = (W - g • 1) - (W - P * N * P) - (G - g • 1) := by abel
    rw [this]
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add hW En)) hG).trans hb)
  -- the first bound of `D`
  have PN : ‖P‖ ≤ 19 := by
    have c1 : ‖C‖ ^ 2 = 19 := by rw [norm_sq_trace, ← hGd, tC]
    have c2 : ‖Z‖ ^ 2 = 19 := by rw [norm_sq_trace, ← hWd, tZ]
    refine (Matrix.frobenius_norm_mul _ _).trans ?_
    rw [Matrix.frobenius_norm_transpose]
    linarith [show ‖C‖ * ‖Z‖ = (‖C‖ ^ 2 + ‖Z‖ ^ 2 - (‖C‖ - ‖Z‖) ^ 2) / 2 by ring, sq_nonneg (‖C‖ - ‖Z‖)]
  have D30 : ‖D‖ ≤ 31 := (norm_sub_le _ _).trans (by linarith)
  have t3 : trace (D * (P * N * P - G)) = 2 * ‖D‖ ^ 2 + trace (D * (D * N * D)) := by
    rw [d2, mul_add, mul_add, trace_add, trace_add]
    have : trace (D * D) = ‖D‖ ^ 2 := by rw [norm_sq_trace, Ds]
    rw [this]; ring
  let v := N - g⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  have Nv : N = g⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) + v := by show N = _ + (N - _); abel
  have t4 : trace (D * (D * N * D)) = g⁻¹ * trace (D * P * D) - g⁻¹ * trace (D * (G - g • 1) * D) - ‖D‖ ^ 2 + trace (D * (D * v * D)) := by
    have a : D * (D * N * D) = g⁻¹ • (D * D * D) + D * (D * v * D) := by
      nth_rewrite 1 [Nv]; simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
    have c : D * D * D = D * P * D - D * (G - g • 1) * D - g • (D * D) := by
      have : D * D * D = D * (P - G) * D := by rw [← hDd]
      rw [this]; simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]; abel
    have e : trace (D * D) = ‖D‖ ^ 2 := by rw [norm_sq_trace, Ds]
    rw [a, trace_add, trace_smul, c, trace_sub, trace_sub, trace_smul, e, smul_eq_mul, smul_eq_mul]
    field_simp
  have t5 : |trace (D * (G - g • 1) * D)| ≤ ga * ‖D‖ ^ 2 := by
    have := trace_le D ((G - g • 1) * D)
    rw [Ds, ← Matrix.mul_assoc] at this
    refine this.trans ?_
    have := mul_le_mul_of_nonneg_left ((Matrix.frobenius_norm_mul (G - g • 1) D).trans (mul_le_mul_of_nonneg_right hG (norm_nonneg D))) (norm_nonneg D)
    exact this.trans (le_of_eq (by ring))
  have t6 : |trace (D * (D * v * D))| ≤ nu * ‖D‖ ^ 3 := by
    have := trace_le D (D * v * D)
    rw [Ds] at this
    refine this.trans ?_
    have h1 := Matrix.frobenius_norm_mul (D * v) D
    have h2 := (Matrix.frobenius_norm_mul D v).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg D))
    have h3 := h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg D))
    have := mul_le_mul_of_nonneg_left h3 (norm_nonneg D)
    refine this.trans (le_of_eq (by ring))
  have t7 := trace_nonneg hp Ds
  have t8 : trace (D * (P * N * P - G)) ≤ ‖D‖ * b := by
    have := trace_le D (P * N * P - G)
    rw [Ds] at this
    exact (le_abs_self _).trans (this.trans (mul_le_mul_of_nonneg_left n2 (norm_nonneg D)))
  have key : ‖D‖ ^ 2 * (1 - ga / g - 31 * nu) ≤ ‖D‖ * b := by
    have a1 := mul_nonneg gi.le t7
    have a2 := mul_le_mul_of_nonneg_left (abs_le.mp t5).2 gi.le
    have a3 := (abs_le.mp t6).1
    have a4 : nu * ‖D‖ ^ 3 ≤ 31 * nu * ‖D‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left D30 (mul_nonneg nu0 (sq_nonneg ‖D‖))
      linarith [show nu * ‖D‖ ^ 3 = nu * ‖D‖ ^ 2 * ‖D‖ by ring]
    have a5 : g⁻¹ * (ga * ‖D‖ ^ 2) = ga / g * ‖D‖ ^ 2 := by rw [div_eq_mul_inv]; ring
    rw [a5] at a2
    rw [t3, t4] at t8
    linarith
  have Dx : ‖D‖ ≤ x := by
    rcases (norm_nonneg D).eq_or_lt with z | z
    · rw [← z]; by_contra c
      have b0 : 0 ≤ b := (norm_nonneg _).trans n2
      have := mul_neg_of_neg_of_pos (not_le.mp c) h1; linarith
    · have k1 : ‖D‖ * (1 - ga / g - 31 * nu) ≤ b := by
        have : ‖D‖ * (‖D‖ * (1 - ga / g - 31 * nu)) ≤ ‖D‖ * b := by linarith [show ‖D‖ * (‖D‖ * (1 - ga / g - 31 * nu)) = ‖D‖ ^ 2 * (1 - ga / g - 31 * nu) by ring]
        exact le_of_mul_le_mul_left this z
      exact le_of_mul_le_mul_right (k1.trans hx) h1
  -- the second bound
  have q : ‖D * N * D‖ ≤ (g⁻¹ + nu) * ‖D‖ ^ 2 := by
    have : D * N * D = g⁻¹ • (D * D) + D * v * D := by nth_rewrite 1 [Nv]; simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg gi.le]
    have h1 := mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul D D) gi.le
    have h2 := Matrix.frobenius_norm_mul (D * v) D
    have h3 := (Matrix.frobenius_norm_mul D v).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg D))
    have h4 := h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg D))
    linarith [show (g⁻¹ + nu) * ‖D‖ ^ 2 = g⁻¹ * (‖D‖ * ‖D‖) + ‖D‖ * nu * ‖D‖ by ring]
  have r : ∀ x y : ℝ, ‖D‖ ≤ x → 0 < 2 - (g⁻¹ + nu) * x → b ≤ y * (2 - (g⁻¹ + nu) * x) → ‖D‖ ≤ y := fun x y Dx h2 hy => by
    refine le_of_mul_le_mul_right (le_trans ?_ hy) h2
    have a : (2 : ℝ) • D = (P * N * P - G) - D * N * D := by rw [d2, two_smul]; abel
    have a' : 2 * ‖D‖ ≤ b + (g⁻¹ + nu) * ‖D‖ ^ 2 := by
      have := norm_sub_le (P * N * P - G) (D * N * D)
      rw [← a, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at this
      linarith
    have c0 : 0 ≤ g⁻¹ + nu := by positivity
    have := mul_le_mul_of_nonneg_left Dx (mul_nonneg c0 (norm_nonneg D))
    linarith [show (g⁻¹ + nu) * ‖D‖ ^ 2 = (g⁻¹ + nu) * ‖D‖ * ‖D‖ by ring, show ‖D‖ * (2 - (g⁻¹ + nu) * x) = 2 * ‖D‖ - (g⁻¹ + nu) * ‖D‖ * x by ring]
  -- the distance
  have tD : trace (D * N * D) ≤ (g⁻¹ + nu) * ‖D‖ ^ 2 := by
    have a : trace (D * N * D) = g⁻¹ * ‖D‖ ^ 2 + trace (D * (v * D)) := by
      have : D * N * D = g⁻¹ • (D * D) + D * (v * D) := by nth_rewrite 1 [Nv]; simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
      rw [this, trace_add, trace_smul, smul_eq_mul, show trace (D * D) = ‖D‖ ^ 2 by rw [norm_sq_trace, Ds]]
    have b := trace_le D (v * D)
    rw [Ds] at b
    have c := mul_le_mul_of_nonneg_left ((Matrix.frobenius_norm_mul v D).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg D))) (norm_nonneg D)
    have := (le_abs_self _).trans (b.trans c)
    rw [a]; linarith [show (g⁻¹ + nu) * ‖D‖ ^ 2 = g⁻¹ * ‖D‖ ^ 2 + ‖D‖ * (nu * ‖D‖) by ring]
  have dist : ‖Z - C‖ ^ 2 = (19 - trace (P * N * P)) + trace (D * N * D) := by
    have a : trace (D * N * D) = trace (P * N * P) - 2 * trace P + 19 := by
      have : D * N * D = P * N * P - P - P + G := by
        rw [hDd, sub_mul, sub_mul, mul_sub, mul_sub, hN, Matrix.one_mul, Matrix.one_mul, Matrix.mul_assoc P N G, hN', Matrix.mul_one]; abel
      rw [this, trace_add, trace_sub, trace_sub, tC]; ring
    have b : ‖Z - C‖ ^ 2 = 38 - 2 * trace P := by
      rw [norm_sq_trace, transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, trace_sub, ← hWd, ← hGd, ← hPd, tZ, tC, show Zᵀ * C = P by rw [← hs, hPd, transpose_mul, transpose_transpose]]; ring
    rw [a, b]; ring
  rw [dist]
  have c0 : 0 ≤ g⁻¹ + nu := by positivity
  have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg D) (r x1 x2 (r x x1 Dx h2 hx1) h3 hx2) 2) c0
  linarith
end CAP.Quartic.Polar
