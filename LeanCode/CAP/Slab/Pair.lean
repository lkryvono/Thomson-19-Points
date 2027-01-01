module

public import CAP.Slab.Loss
public import CAP.Slab.Lift

/-!
# The sum over the pairs with rational coefficients

`pq` is the quadratic function of a pair with approximations `u`, `v3`, `v5`, `v8` of `1/s`, `1/s³`, `1/s⁵`, `(8 - 2 ε)/s³`. `pair_lower` compares it with the term of the
pair in the energy of a stationary configuration.
-/

@[expose] public section

namespace CAP.Slab
open Finset

/-- The quadratic function of a pair: `p = ⟪x, e⟫`, `q = |e|²`, `m` the sum of the two products `⟪c, d⟫`, `A` the sum of the two squares `|d|²`. -/
def pq (u v3 v5 v8 ε p q m A : ℝ) : ℝ := 12 * u - 3 * ε * u - v8 * p + 4 * u * m + 6 * v5 * p ^ 2 - 2 * v3 * q - 2 * v3 * m * p + u * A

theorem mul_bd {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : -(X * Y) ≤ x * y := by
  have := mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  rw [← abs_mul] at this
  linarith [neg_abs_le (x * y)]
theorem abs_sub_mul_le {x y z X Y : ℝ} (hx : |x - y| ≤ X) (hy : |y - z| ≤ Y) : |x - z| ≤ X + Y := by
  have : x - z = (x - y) + (y - z) := by ring
  rw [this]; exact (abs_add_le _ _).trans (add_le_add hx hy)

/-- the powers of an approximation of `1 / s` -/
theorem inv_pow_apx {s u : ℝ} (hs : 13 / 20 ≤ s) (hu : |u * s - 1| ≤ 1 / 2 ^ 42) :
    |1 / s - u| ≤ 1 / 2 ^ 41 ∧ |1 / s ^ 3 - u ^ 3| ≤ 1 / 2 ^ 38 - 1 / 2 ^ 50 ∧ |1 / s ^ 5 - u ^ 5| ≤ 1 / 2 ^ 36 - 1 / 2 ^ 50 := by
  have s0 : 0 < s := by linarith
  have s1 : 1 / s ≤ 20 / 13 := by rw [div_le_iff₀ s0]; linarith
  have i0 : 0 < 1 / s := by positivity
  set t := 1 / s with ht
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = u * s - 1 := ⟨_, rfl⟩
  have ue : u = (1 + δ) * t := by rw [hδ, ht]; field_simp; ring
  rw [← hδ] at hu
  have d1 := abs_le.mp hu
  have e3 : 1 / s ^ 3 = t ^ 3 := by rw [ht]; field_simp
  have e5 : 1 / s ^ 5 = t ^ 5 := by rw [ht]; field_simp
  have b3 : t ^ 3 ≤ (20 / 13) ^ 3 := pow_le_pow_left₀ i0.le s1 3
  have b5 : t ^ 5 ≤ (20 / 13) ^ 5 := pow_le_pow_left₀ i0.le s1 5
  have q1 : |δ| ≤ 1 / 1024 := hu.trans (by norm_num)
  have r3 : |3 + 3 * δ + δ ^ 2| ≤ 31 / 10 := by obtain ⟨a, b⟩ := abs_le.mp q1; rw [abs_le]; constructor <;> nlinarith
  have r5 : |5 + 10 * δ + 10 * δ ^ 2 + 5 * δ ^ 3 + δ ^ 4| ≤ 51 / 10 := by
    obtain ⟨a, b⟩ := abs_le.mp q1
    have c2 : δ ^ 2 ≤ 1 / 1024 := by nlinarith
    have c20 := sq_nonneg δ
    have c3 : |δ ^ 3| ≤ 1 / 1024 := by rw [show δ ^ 3 = δ * δ ^ 2 by ring, abs_mul, abs_of_nonneg c20]; nlinarith [abs_nonneg δ]
    have c4 : |δ ^ 4| ≤ 1 / 1024 := by rw [show δ ^ 4 = δ ^ 2 * δ ^ 2 by ring, abs_mul, abs_of_nonneg c20]; nlinarith
    obtain ⟨c5, c6⟩ := abs_le.mp c3
    obtain ⟨c7, c8⟩ := abs_le.mp c4
    rw [abs_le]; constructor <;> linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [ue, show t - (1 + δ) * t = -(δ * t) by ring, abs_neg, abs_mul, abs_of_pos i0]
    calc |δ| * t ≤ 1 / 2 ^ 42 * (20 / 13) := mul_le_mul hu s1 i0.le (by positivity)
      _ ≤ _ := by norm_num
  · rw [e3, ue, show t ^ 3 - ((1 + δ) * t) ^ 3 = -(δ * (3 + 3 * δ + δ ^ 2) * t ^ 3) by ring, abs_neg, abs_mul, abs_mul, abs_of_pos (pow_pos i0 3)]
    calc |δ| * |3 + 3 * δ + δ ^ 2| * t ^ 3 ≤ 1 / 2 ^ 42 * (31 / 10) * (20 / 13) ^ 3 := mul_le_mul (mul_le_mul hu r3 (abs_nonneg _) (by positivity)) b3 (by positivity) (by positivity)
      _ ≤ _ := by norm_num
  · rw [e5, ue, show t ^ 5 - ((1 + δ) * t) ^ 5 = -(δ * (5 + 10 * δ + 10 * δ ^ 2 + 5 * δ ^ 3 + δ ^ 4) * t ^ 5) by ring, abs_neg, abs_mul, abs_mul, abs_of_pos (pow_pos i0 5)]
    calc |δ| * |5 + 10 * δ + 10 * δ ^ 2 + 5 * δ ^ 3 + δ ^ 4| * t ^ 5 ≤ 1 / 2 ^ 42 * (51 / 10) * (20 / 13) ^ 5 :=
          mul_le_mul (mul_le_mul hu r5 (abs_nonneg _) (by positivity)) b5 (by positivity) (by positivity)
      _ ≤ _ := by norm_num

/-- the error of the rational coefficients -/
theorem pq_apx {s u v3 v5 v8 ε p q m A : ℝ} (hs : 13 / 20 ≤ s) (hu : |u * s - 1| ≤ 1 / 2 ^ 42) (h3 : |v3 - u ^ 3| ≤ 1 / 2 ^ 58) (h5 : |v5 - u ^ 5| ≤ 1 / 2 ^ 58)
    (h8 : |v8 - (8 - 2 * ε) * v3| ≤ 1 / 2 ^ 58) (e0 : 0 ≤ ε) (e1 : ε ≤ 1) (q0 : 0 ≤ q) (A0 : 0 ≤ A) (hq : q ≤ 2 * A) (hp : p ^ 2 ≤ 8 * A) (hm : m ^ 2 ≤ 2 * A) :
    pq u v3 v5 v8 ε p q m A - (1 / 2 ^ 36 + 1 / 2 ^ 26 * A) ≤ 12 / s - 3 * ε / s - (8 - 2 * ε) * p / s ^ 3 + 4 * m / s + 6 * p ^ 2 / s ^ 5 - 2 * q / s ^ 3 - 2 * m * p / s ^ 3 + A / s := by
  obtain ⟨a1, a3, a5⟩ := inv_pow_apx hs hu
  have b3 := abs_sub_mul_le (z := v3) (Y := 1 / 2 ^ 58) a3 (by rw [abs_sub_comm]; exact h3)
  have b5 := abs_sub_mul_le (z := v5) (Y := 1 / 2 ^ 58) a5 (by rw [abs_sub_comm]; exact h5)
  have b3 : |1 / s ^ 3 - v3| ≤ 1 / 2 ^ 38 := b3.trans (by norm_num)
  have b5 : |1 / s ^ 5 - v5| ≤ 1 / 2 ^ 36 := b5.trans (by norm_num)
  have b8 : |(8 - 2 * ε) * (1 / s ^ 3) - v8| ≤ 1 / 2 ^ 34 := by
    have : |(8 - 2 * ε) * (1 / s ^ 3) - (8 - 2 * ε) * v3| ≤ 8 * (1 / 2 ^ 38) := by
      rw [← mul_sub, abs_mul]
      exact mul_le_mul (by rw [abs_le]; constructor <;> linarith) b3 (abs_nonneg _) (by norm_num)
    exact (abs_sub_mul_le (Y := 1 / 2 ^ 58) this (by rw [abs_sub_comm]; exact h8)).trans (by norm_num)
  have p1 : |p| ≤ 1 / 64 + 128 * A := by
    have := sq_nonneg (|p| - 1 / 32); rw [sub_sq, sq_abs] at this; linarith
  have m1 : |m| ≤ 1 / 2 + A := by
    have := sq_nonneg (|m| - 1); rw [sub_sq, sq_abs] at this; linarith
  have mp : |m * p| ≤ 5 * A := by
    rw [abs_mul]
    have := sq_nonneg (|m| - |p|); rw [sub_sq, sq_abs, sq_abs] at this; linarith
  have t1 := mul_bd (x := 12 - 3 * ε) (X := 12) (abs_le.mpr ⟨by linarith, by linarith⟩) a1
  have t2 := mul_bd (x := -p) (X := 1 / 64 + 128 * A) (by rw [abs_neg]; exact p1) b8
  have t3 := mul_bd (x := 4 * m) (X := 4 * (1 / 2 + A)) (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith) a1
  have t4 := mul_bd (x := 6 * p ^ 2) (X := 48 * A) (by rw [abs_of_nonneg (by positivity)]; linarith) b5
  have t5 := mul_bd (x := -2 * q) (X := 4 * A) (by rw [abs_le]; constructor <;> linarith) b3
  have t6 := mul_bd (x := -2 * (m * p)) (X := 10 * A) (by rw [abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0)]; linarith) b3
  have t7 := mul_bd (x := A) (X := A) (by rw [abs_of_nonneg A0]) a1
  have key : 12 / s - 3 * ε / s - (8 - 2 * ε) * p / s ^ 3 + 4 * m / s + 6 * p ^ 2 / s ^ 5 - 2 * q / s ^ 3 - 2 * m * p / s ^ 3 + A / s - pq u v3 v5 v8 ε p q m A =
      (12 - 3 * ε) * (1 / s - u) + -p * ((8 - 2 * ε) * (1 / s ^ 3) - v8) + 4 * m * (1 / s - u) + 6 * p ^ 2 * (1 / s ^ 5 - v5) + -2 * q * (1 / s ^ 3 - v3) +
        -2 * (m * p) * (1 / s ^ 3 - v3) + A * (1 / s - u) := by unfold pq; ring
  have sum := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add t1 t2) t3) t4) t5) t6) t7
  rw [← key] at sum
  have num : 1 / 2 ^ 36 + 1 / 2 ^ 26 * A ≥ 12 * (1 / 2 ^ 41) + (1 / 64 + 128 * A) * (1 / 2 ^ 34) + 4 * (1 / 2 + A) * (1 / 2 ^ 41) + 48 * A * (1 / 2 ^ 36) + 4 * A * (1 / 2 ^ 38) +
      10 * A * (1 / 2 ^ 38) + A * (1 / 2 ^ 41) := by norm_num; linarith
  linarith

/-- **The lower bound of a pair** by its quadratic function, the square of its form and the squares of `D`. -/
theorem pair_lower {s r k u v3 v5 v8 ε p m A z τ : ℝ} (hs : 13 / 20 ≤ s) (hr : 0 < r) (hk : 0 ≤ k) (hk2 : |r - s| ≤ k) (h : r ^ 2 = s ^ 2 + 2 * p + k ^ 2)
    (hu : |u * s - 1| ≤ 1 / 2 ^ 42) (h3 : |v3 - u ^ 3| ≤ 1 / 2 ^ 58) (h5 : |v5 - u ^ 5| ≤ 1 / 2 ^ 58) (h8 : |v8 - (8 - 2 * ε) * v3| ≤ 1 / 2 ^ 58) (e0 : 0 ≤ ε) (e1 : ε ≤ 1)
    (A0 : 0 ≤ A) (hq : k ^ 2 ≤ 2 * A) (hp : p ^ 2 ≤ 8 * A) (hm : m ^ 2 ≤ 2 * A) (hA : A + ε = 2 * ε - 2 * m)
    (L : loss s r k (A + ε) ≤ 4 * z ^ 2 + 2 * τ * (A + ε) ^ 2) :
    pq u v3 v5 v8 ε p (k ^ 2) m A - (1 / 2 ^ 36 + 1 / 2 ^ 26 * A) - 4 * z ^ 2 - 2 * τ * (A + ε) ^ 2 ≤ 4 * (3 / r + (p + k ^ 2) / r ^ 3 - (A + ε) / 4 / r) := by
  have s0 : 0 < s := by linarith
  have a := pq_apx (q := k ^ 2) hs hu h3 h5 h8 e0 e1 (sq_nonneg k) A0 hq hp hm
  have e : 4 * (3 / r + (p + k ^ 2) / r ^ 3 - (A + ε) / 4 / r) =
      12 / s - 8 * p / s ^ 3 - 2 * k ^ 2 / s ^ 3 + 6 * p ^ 2 / s ^ 5 - (A + ε) / s + (A + ε) * p / s ^ 3 - loss s r k (A + ε) := by
    rcases hk.eq_or_lt with rfl | hk
    · have : r = s := by have := abs_nonpos_iff.mp hk2; linarith
      subst this
      have : p = 0 := by nlinarith
      subst this
      rw [loss_zero]; ring
    · exact pair_exact s0 hr hk h
  have f : 12 / s - 8 * p / s ^ 3 - 2 * k ^ 2 / s ^ 3 + 6 * p ^ 2 / s ^ 5 - (A + ε) / s + (A + ε) * p / s ^ 3 =
      12 / s - 3 * ε / s - (8 - 2 * ε) * p / s ^ 3 + 4 * m / s + 6 * p ^ 2 / s ^ 5 - 2 * k ^ 2 / s ^ 3 - 2 * m * p / s ^ 3 + A / s := by
    have g1 : (A + ε) * p / s ^ 3 = (2 * ε - 2 * m) * p / s ^ 3 := by rw [hA]
    have g2 : (A + ε) / s = 2 * (2 * ε - 2 * m) / s - (A + ε) / s := by rw [hA]; ring
    rw [g1, g2]; ring
  rw [e, f]
  linarith
end CAP.Slab
