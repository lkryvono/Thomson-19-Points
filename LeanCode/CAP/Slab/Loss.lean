module

public import CAP.Slab.Energy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The loss of a pair against the square of a quadratic form

`LossCell` is the inequality of a cell of the loss table in units of the chord: it has only four real variables and does not depend on the number of points.
`pair_loss` is the inequality for a pair: the loss is at most four times the square of the form `α ⟪x, e⟫² - β |e|²` plus a multiple of `D²`.
-/

@[expose] public section

namespace CAP.Slab

/-- **A cell of the loss table**, for chords `s ∈ [s1, s2]`, displacements up to `K0` and new chords from `r0` on. -/
def LossCell (K0 r0 s1 s2 al be t : ℝ) : Prop :=
  ∀ s u z w : ℝ, s1 ≤ s → s ≤ s2 → -1 ≤ u → u ≤ 1 → 0 ≤ z → z * s ≤ K0 → r0 ≤ s * (1 + u * z) → 0 ≤ w → w ≤ 2 →
    4 * (lam u (1 + u * z) - (al * (u - z * (1 - u ^ 2) / 2) ^ 2 - be) ^ 2) * w ^ 2 + s ^ 2 * kap u (1 + u * z) * w / 2 ≤ 2 * t

/-- The loss of a pair in a cell, with the exact constants. -/
theorem loss_cell {K0 r0 s1 s2 al be t : ℝ} (C : LossCell K0 r0 s1 s2 al be t) {s r k D : ℝ} (hs : 0 < s) (h1 : s1 ≤ s) (h2 : s ≤ s2) (hk : 0 < k) (hK : k ≤ K0)
    (hr : r0 ≤ r) (hu : |r - s| ≤ k) (hD : k ^ 2 ≤ 2 * D) :
    s ^ 5 * loss s r k D ≤ 4 * k ^ 4 * (al * (((r ^ 2 - s ^ 2 - k ^ 2) / 2) / (s * k)) ^ 2 - be) ^ 2 + 2 * t * D ^ 2 := by
  have D0 : 0 < D := by nlinarith [pow_pos hk 2]
  obtain ⟨u1, u2⟩ := abs_le.mp hu
  have e1 : 1 + (r - s) / k * (k / s) = r / s := by field_simp; ring
  have e2 : (r - s) / k - k / s * (1 - ((r - s) / k) ^ 2) / 2 = ((r ^ 2 - s ^ 2 - k ^ 2) / 2) / (s * k) := by field_simp; ring
  have c := C s ((r - s) / k) (k / s) (k ^ 2 / D) h1 h2 (by rw [le_div_iff₀ hk]; linarith) (by rw [div_le_iff₀ hk]; linarith) (by positivity)
    (by rw [div_mul_cancel₀ _ hs.ne']; exact hK) (by rw [e1, mul_div_cancel₀ _ hs.ne']; exact hr) (by positivity) (by rw [div_le_iff₀ D0]; exact hD)
  rw [e1, e2] at c
  unfold loss
  generalize al * (((r ^ 2 - s ^ 2 - k ^ 2) / 2) / (s * k)) ^ 2 - be = F at c ⊢
  generalize lam ((r - s) / k) (r / s) = L at c ⊢
  generalize kap ((r - s) / k) (r / s) = E at c ⊢
  have m := mul_le_mul_of_nonneg_right c (sq_nonneg D)
  have q : (4 * (L - F ^ 2) * (k ^ 2 / D) ^ 2 + s ^ 2 * E * (k ^ 2 / D) / 2) * D ^ 2 = 4 * (L - F ^ 2) * k ^ 4 + s ^ 2 * E * k ^ 2 * D / 2 := by field_simp
  have g : s ^ 5 * (4 * (k ^ 4 / s ^ 5 * L) + D * (k ^ 2 * E / (2 * s ^ 3))) = 4 * k ^ 4 * L + s ^ 2 * E * k ^ 2 * D / 2 := by field_simp
  rw [q] at m
  rw [g]
  linarith

/-- **The loss of a pair.** `a`, `b` are rational approximations of `al s^(-9/2)` and `be s^(-5/2)`: the hypotheses are inequalities between rational numbers if `s²` is one. -/
theorem pair_loss {K0 r0 s1 s2 al be t : ℝ} (C : LossCell K0 r0 s1 s2 al be t) {s r k p D a b τ δ : ℝ} (hs : 0 < s) (h1 : s1 ≤ s) (h2 : s ≤ s2) (hk : 0 ≤ k) (hK : k ≤ K0)
    (hr : r0 ≤ r) (hu : |r - s| ≤ k) (hp : r ^ 2 = s ^ 2 + 2 * p + k ^ 2) (hc : |p| ≤ s * k) (hD : k ^ 2 ≤ 2 * D) (ha : 0 ≤ a) (hb : 0 ≤ b) (d0 : 0 ≤ δ) (d1 : δ ≤ 1 / 1024)
    (t0 : 0 ≤ t) (hal : δ ≤ al) (hal2 : al ≤ 9 / 4) (hbe : δ ≤ be) (hbe2 : be ≤ al)
    (a1 : (al - δ) ^ 4 ≤ a ^ 4 * (s ^ 2) ^ 9) (a2 : a ^ 4 * (s ^ 2) ^ 9 ≤ (al + δ) ^ 4) (b1 : (be - δ) ^ 4 ≤ b ^ 4 * (s ^ 2) ^ 5) (b2 : b ^ 4 * (s ^ 2) ^ 5 ≤ (be + δ) ^ 4)
    (hτ : t + 80 * δ ≤ τ * s ^ 5) : loss s r k D ≤ 4 * (a * p ^ 2 - b * k ^ 2) ^ 2 + 2 * τ * D ^ 2 := by
  have D0 : 0 ≤ D := by nlinarith [sq_nonneg k]
  have s5 : 0 < s ^ 5 := by positivity
  rcases hk.eq_or_lt with rfl | hk
  · rw [loss_zero]
    have : 0 ≤ τ := by
      by_contra h
      have := mul_neg_of_neg_of_pos (not_le.mp h) s5
      linarith
    positivity
  -- the square root of `s`
  obtain ⟨q, q0, hq⟩ : ∃ q : ℝ, 0 < q ∧ q ^ 2 = s := ⟨√s, Real.sqrt_pos.mpr hs, Real.sq_sqrt hs.le⟩
  have a1' : al - δ ≤ a * q ^ 9 := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
    calc _ ≤ _ := a1
      _ = _ := by rw [← hq]; ring
  have a2' : a * q ^ 9 ≤ al + δ := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by linarith) ?_
    calc _ = a ^ 4 * (s ^ 2) ^ 9 := by rw [← hq]; ring
      _ ≤ _ := a2
  have b1' : be - δ ≤ b * q ^ 5 := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
    calc _ ≤ _ := b1
      _ = _ := by rw [← hq]; ring
  have b2' : b * q ^ 5 ≤ be + δ := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by linarith) ?_
    calc _ = b ^ 4 * (s ^ 2) ^ 5 := by rw [← hq]; ring
      _ ≤ _ := b2
  have key := loss_cell C hs h1 h2 hk hK hr hu hD
  have ep : (r ^ 2 - s ^ 2 - k ^ 2) / 2 = p := by linarith
  rw [ep] at key
  set y := (p / (s * k)) ^ 2 with hy
  have y0 : 0 ≤ y := sq_nonneg _
  have y1 : y ≤ 1 := by
    rw [hy, sq_le_one_iff_abs_le_one, abs_div, abs_of_pos (mul_pos hs hk), div_le_one (mul_pos hs hk)]; exact hc
  -- the form in units of the chord
  have ef : s ^ 5 * (a * p ^ 2 - b * k ^ 2) ^ 2 = k ^ 4 * (a * q ^ 9 * y - b * q ^ 5) ^ 2 := by
    have : p ^ 2 = y * (s * k) ^ 2 := by rw [hy]; field_simp
    rw [this, ← hq]; ring
  set F := al * y - be with hF
  set G := a * q ^ 9 * y - b * q ^ 5 with hG
  have l0 : 0 ≤ al * y := mul_nonneg (d0.trans hal) y0
  have l1 : al * y ≤ al := mul_le_of_le_one_right (d0.trans hal) y1
  have F1 : -(9 / 4) ≤ F := by linarith
  have F2 : F ≤ 9 / 4 := by linarith
  have l2 : δ * y ≤ δ := mul_le_of_le_one_right d0 y1
  have l3 : (a * q ^ 9) * y ≤ (al + δ) * y := mul_le_mul_of_nonneg_right a2' y0
  have l4 : (al - δ) * y ≤ (a * q ^ 9) * y := mul_le_mul_of_nonneg_right a1' y0
  have g1 : G - F ≤ 2 * δ := by rw [hG, hF]; linarith
  have g2 : -(2 * δ) ≤ G - F := by rw [hG, hF]; linarith
  have sq : F ^ 2 ≤ G ^ 2 + 10 * δ := by
    have e : F ^ 2 - G ^ 2 = (F - G) * (F + G) := by ring
    have a : |F - G| ≤ 2 * δ := abs_le.mpr ⟨by linarith, by linarith⟩
    have b : |F + G| ≤ 5 := abs_le.mpr ⟨by linarith, by linarith⟩
    have c : (F - G) * (F + G) ≤ 2 * δ * 5 := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul a b (abs_nonneg _) (by linarith)
    linarith
  have k4 : k ^ 4 ≤ 4 * D ^ 2 := by
    have := mul_self_le_mul_self (sq_nonneg k) hD
    calc k ^ 4 = k ^ 2 * k ^ 2 := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have t1 : (2 * t + 160 * δ) * D ^ 2 ≤ 2 * τ * s ^ 5 * D ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg D)
  have m1 : 4 * k ^ 4 * F ^ 2 ≤ 4 * k ^ 4 * (G ^ 2 + 10 * δ) := mul_le_mul_of_nonneg_left sq (by positivity)
  have m2 : 40 * δ * k ^ 4 ≤ 40 * δ * (4 * D ^ 2) := mul_le_mul_of_nonneg_left k4 (by positivity)
  refine le_of_mul_le_mul_left ?_ s5
  have : s ^ 5 * (4 * (a * p ^ 2 - b * k ^ 2) ^ 2 + 2 * τ * D ^ 2) = 4 * k ^ 4 * G ^ 2 + 2 * τ * s ^ 5 * D ^ 2 := by
    rw [mul_add, show s ^ 5 * (4 * (a * p ^ 2 - b * k ^ 2) ^ 2) = 4 * (s ^ 5 * (a * p ^ 2 - b * k ^ 2) ^ 2) by ring, ef]; ring
  rw [this]
  linarith
end CAP.Slab
