module

public import CAP.Slab.Energy
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# One pair near an approximate critical configuration

The second order part of the energy of a pair at a configuration `X`, compared with the same expression at a table `c` with `|X i - c i| ≤ ε`. The numbers `u`, `v3`, `v5` are the
approximations of `1/s`, `1/s³`, `1/s⁵` of the table.
-/

@[expose] public section

namespace CAP.Slab

theorem mul_abs_le {a b α β : ℝ} (ha : |a| ≤ α) (hb : |b| ≤ β) : |a * b| ≤ α * β := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- the loss of a pair for a small displacement -/
theorem loss_small {s r k A R : ℝ} (hs : 13 / 20 ≤ s) (hr : 0 < r) (hk : 0 ≤ k) (tri : |r - s| ≤ k) (kA : k ^ 2 ≤ 2 * A) (kR : k ^ 2 ≤ 2 * R) (R1 : R ≤ 1 / 2 ^ 12) :
    loss s r k A ≤ A * R * (24 * (1 / s) ^ 5 + 21 / 5 * (1 / s) ^ 3) := by
  have s0 : 0 < s := by linarith
  have A0 : 0 ≤ A := by nlinarith [sq_nonneg k]
  have R0 : 0 ≤ R := by nlinarith [sq_nonneg k]
  rcases hk.eq_or_lt with h | k0
  · rw [← h, loss_zero]; positivity
  have k1 : k ≤ 1 / 45 := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by norm_num) (kR.trans ?_)
    norm_num at R1 ⊢; linarith
  obtain ⟨t1, t2⟩ := abs_le.mp tri
  set W := (r - s) / k with hW
  have W1 : W ^ 2 ≤ 1 := by
    rw [hW, div_pow, div_le_one (by positivity)]
    nlinarith
  have ρ1 : 96 / 100 ≤ r / s := by rw [le_div_iff₀ s0]; linarith
  have i0 : 0 < 1 / (r / s) := by positivity
  have i1 : 1 / (r / s) ≤ 100 / 96 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have X0 := sq_nonneg W
  have lm : lam W (r / s) ≤ 3 / 2 := by
    unfold lam
    have e1 : 0 ≤ W ^ 2 * (1 - W ^ 2) * (3 / (2 * (r / s)) + 1 / (2 * (r / s) ^ 3)) := mul_nonneg (mul_nonneg X0 (by linarith)) (by positivity)
    have e2 : W ^ 2 * (2 * W ^ 2 - 1) / (r / s) ^ 2 ≤ W ^ 2 * (100 / 96) ^ 2 := by
      have a : W ^ 2 * (2 * W ^ 2 - 1) / (r / s) ^ 2 = W ^ 2 * ((2 * W ^ 2 - 1) * (1 / (r / s)) ^ 2) := by field_simp
      rw [a]
      refine mul_le_mul_of_nonneg_left ?_ X0
      have b : (1 / (r / s)) ^ 2 ≤ (100 / 96) ^ 2 := pow_le_pow_left₀ i0.le i1 2
      have c : 0 ≤ (1 / (r / s)) ^ 2 := by positivity
      nlinarith
    have e3 : (1 - W ^ 2) ^ 2 ≤ 1 - W ^ 2 := by nlinarith
    nlinarith
  have kp : kap W (r / s) ≤ 21 / 10 := by
    unfold kap
    have a : (1 + 2 / (r / s)) * W ^ 2 ≤ 1 + 2 / (r / s) := by
      refine mul_le_of_le_one_right (by positivity) W1
    have b : 2 / (r / s) = 2 * (1 / (r / s)) := by ring
    rw [b] at a ⊢; linarith
  unfold loss
  rw [← hW]
  have k4 : k ^ 4 ≤ 4 * (A * R) := by
    have := mul_le_mul kA kR (sq_nonneg k) (by positivity)
    nlinarith
  have a1 : k ^ 4 / s ^ 5 * lam W (r / s) ≤ 4 * (A * R) / s ^ 5 * (3 / 2) := by
    refine (mul_le_mul_of_nonneg_left lm (by positivity)).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right k4 (by positivity)) (by norm_num))
  have a2 : A * (k ^ 2 * kap W (r / s) / (2 * s ^ 3)) ≤ A * (2 * R * (21 / 10) / (2 * s ^ 3)) := by
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity)) A0
    exact (mul_le_mul_of_nonneg_left kp (by positivity)).trans (mul_le_mul_of_nonneg_right kR (by norm_num))
  have e : 4 * (4 * (A * R) / s ^ 5 * (3 / 2)) + A * (2 * R * (21 / 10) / (2 * s ^ 3)) ≤ A * R * (24 * (1 / s) ^ 5 + 21 / 5 * (1 / s) ^ 3) := by
    have : A * R * (24 * (1 / s) ^ 5 + 21 / 5 * (1 / s) ^ 3) - (4 * (4 * (A * R) / s ^ 5 * (3 / 2)) + A * (2 * R * (21 / 10) / (2 * s ^ 3))) = A * R * (21 / 10) / s ^ 3 := by
      field_simp; ring
    have p : 0 ≤ A * R * (21 / 10) / s ^ 3 := by positivity
    linarith
  linarith

/-- the normalized quantities of a pair -/
theorem tiny_apx {s sc k p pc u ε : ℝ} (hs : 13 / 20 ≤ s) (hs2 : s ≤ 2) (hsc : |s - sc| ≤ 2 * ε) (hu : |u * sc - 1| ≤ 1 / 4398046511104) (e0 : 1 / 1073741824 ≤ ε) (e1 : ε ≤ 1 / 4096)
    (hk : 0 ≤ k) (hp : |p| ≤ s * k) (hpc : |p - pc| ≤ 2 * ε * k) :
    49 / 100 ≤ u ∧ u ≤ 155 / 100 ∧ ∃ y P : ℝ, 0 < y ∧ 1 / s = u * y ∧ p = P * s ∧ |P| ≤ k ∧ |y - 1| ≤ 203 / 100 * (ε * u) ∧ |u * pc - P| ≤ 405 / 100 * (ε * u) * k := by
  have s0 : 0 < s := by linarith
  have ε0 : 0 < ε := lt_of_lt_of_le (by norm_num) e0
  obtain ⟨c1, c2⟩ := abs_le.mp hsc
  obtain ⟨u1, u2⟩ := abs_le.mp hu
  have sc0 : 6495 / 10000 ≤ sc := by linarith
  have sc2 : sc ≤ 2001 / 1000 := by linarith
  have u0 : 0 < u := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) (by linarith : 0 ≤ sc)
    linarith
  have ul : 49 / 100 ≤ u := by
    by_contra h
    have := mul_lt_mul_of_pos_right (not_le.mp h) (by linarith : 0 < sc)
    linarith
  have uh : u ≤ 155 / 100 := by
    by_contra h
    have := mul_lt_mul_of_pos_right (not_le.mp h) (by linarith : 0 < sc)
    linarith
  refine ⟨ul, uh, ?_⟩
  obtain ⟨h, hh⟩ : ∃ h, h = ε * u := ⟨_, rfl⟩
  have h0 : 0 < h := by rw [hh]; positivity
  have hl : 1 / 1073741824 * (49 / 100) ≤ h := by rw [hh]; exact mul_le_mul e0 ul (by norm_num) ε0.le
  have hh1 : h ≤ 1 / 2500 := by rw [hh]; exact (mul_le_mul e1 uh u0.le (by norm_num)).trans (by norm_num)
  obtain ⟨x, hx⟩ : ∃ x, x = u * s := ⟨_, rfl⟩
  have x1 : |x - 1| ≤ 202 / 100 * h := by
    have a : x - 1 = (u * sc - 1) + u * (s - sc) := by rw [hx]; ring
    have b : |u * (s - sc)| ≤ u * (2 * ε) := by rw [abs_mul, abs_of_pos u0]; exact mul_le_mul_of_nonneg_left hsc u0.le
    rw [a]
    refine (abs_add_le _ _).trans ?_
    have : u * (2 * ε) = 2 * h := by rw [hh]; ring
    linarith
  obtain ⟨x2, x3⟩ := abs_le.mp x1
  have x0 : 0 < x := by rw [hx]; positivity
  have yx : 1 / x * x = 1 := by field_simp
  have pP : p = p / s * s := by field_simp
  have P1 : |p / s| ≤ k := by rw [abs_div, abs_of_pos s0, div_le_iff₀ s0]; linarith
  refine ⟨1 / x, p / s, by positivity, by rw [hx]; field_simp, pP, P1, ?_, ?_⟩
  · rw [← hh]
    have a : (1 / x - 1) * x = 1 - x := by rw [sub_mul, yx, one_mul]
    have b : |1 / x - 1| * x = |x - 1| := by rw [← abs_of_pos x0, ← abs_mul, abs_of_pos x0, a, abs_sub_comm]
    by_contra c
    have c := mul_lt_mul_of_pos_right (not_le.mp c) x0
    have : 203 / 100 * h * (1 - 202 / 100 * h) ≤ 203 / 100 * h * x := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have : h * h ≤ h * (1 / 2500) := mul_le_mul_of_nonneg_left hh1 h0.le
    linarith
  · rw [← hh]
    have a : u * pc - p / s = -(u * (p - pc)) + (x - 1) * (p / s) := by
      have : u * p = x * (p / s) := by rw [hx]; field_simp
      linarith
    have b : |-(u * (p - pc))| ≤ u * (2 * ε * k) := by rw [abs_neg, abs_mul, abs_of_pos u0]; exact mul_le_mul_of_nonneg_left hpc u0.le
    rw [a]
    refine (abs_add_le _ _).trans ((add_le_add b (mul_abs_le x1 P1)).trans ?_)
    have : u * (2 * ε * k) = 2 * h * k := by rw [hh]; ring
    have := mul_nonneg h0.le hk
    linarith

/-- the comparison of the normalized quantities -/
theorem tiny_main {k u y P Z A q ε : ℝ} (ε0 : 0 < ε) (e1 : ε ≤ 1 / 4096) (hk : 0 ≤ k) (k1 : k ≤ 1 / 45) (kA : k ^ 2 ≤ 2 * A) (hq : |q| * k ≤ 2 * ε * A) (ul : 49 / 100 ≤ u) (uh : u ≤ 155 / 100)
    (y0 : 0 < y) (P1 : |P| ≤ k) (y1 : |y - 1| ≤ 203 / 100 * (ε * u)) (ZP : |Z - P| ≤ 405 / 100 * (ε * u) * k) :
    6 * u ^ 3 * Z ^ 2 - 2 * u ^ 3 * k ^ 2 + u ^ 2 * (A * Z) + 2 * u ^ 2 * (q * Z) + u * A - 250 * (ε * u ^ 4 * A) ≤
      6 * u ^ 3 * (P ^ 2 * y ^ 3) - 2 * u ^ 3 * k ^ 2 * y ^ 3 + u ^ 2 * (A * (P * y ^ 2)) + u * A * y := by
  have A0 : 0 ≤ A := by linarith [sq_nonneg k]
  have u0 : 0 < u := by linarith
  obtain ⟨h, hh⟩ : ∃ h, h = ε * u := ⟨_, rfl⟩
  rw [← hh] at y1 ZP
  have h0 : 0 < h := by rw [hh]; positivity
  have hh1 : h ≤ 1 / 2500 := by rw [hh]; exact (mul_le_mul e1 uh u0.le (by norm_num)).trans (by norm_num)
  obtain ⟨y2, y3⟩ := abs_le.mp y1
  have yb : |y ^ 3 - 1| ≤ 62 / 10 * h := by
    have a : y ^ 3 - 1 = (y - 1) * (y ^ 2 + y + 1) := by ring
    have b : |y ^ 2 + y + 1| ≤ 304 / 100 := by
      rw [abs_of_pos (by positivity)]
      have : y ^ 2 ≤ (1001 / 1000) ^ 2 := pow_le_pow_left₀ y0.le (by linarith) 2
      norm_num at this; linarith
    rw [a]; refine (mul_abs_le y1 b).trans ?_; linarith
  have yb2 : |y ^ 2 - 1| ≤ 41 / 10 * h := by
    have a : y ^ 2 - 1 = (y - 1) * (y + 1) := by ring
    have b : |y + 1| ≤ 2002 / 1000 := by rw [abs_of_pos (by positivity)]; linarith
    rw [a]; refine (mul_abs_le y1 b).trans ?_; linarith
  have hk0 : 0 ≤ h * k := mul_nonneg h0.le hk
  have Z1 : |Z| ≤ 1002 / 1000 * k := by
    have : Z = (Z - P) + P := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    have : 405 / 100 * h * k ≤ 2 / 1000 * k := mul_le_mul_of_nonneg_right (by linarith) hk
    linarith
  have u3 : 0 < u ^ 3 := by positivity
  have u2 : 0 ≤ u ^ 2 := by positivity
  have M1 : 6 * u ^ 3 * (Z ^ 2 - P ^ 2 * y ^ 3) ≤ 6 * u ^ 3 * (144 / 10 * (h * k ^ 2)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have a : Z ^ 2 - P ^ 2 * y ^ 3 = (Z - P) * (Z + P) - P ^ 2 * (y ^ 3 - 1) := by ring
    have b : |Z + P| ≤ 2002 / 1000 * k := (abs_add_le _ _).trans (by linarith)
    have c := (abs_le.mp (mul_abs_le ZP b)).2
    have d : |P ^ 2 * (y ^ 3 - 1)| ≤ k ^ 2 * (62 / 10 * h) := mul_abs_le (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) P1 2) yb
    have d := (abs_le.mp d).1
    rw [a]
    have e : 0 ≤ h * k ^ 2 := by positivity
    have f : 405 / 100 * h * k * (2002 / 1000 * k) = 405 / 100 * (2002 / 1000) * (h * k ^ 2) := by ring
    have g : k ^ 2 * (62 / 10 * h) = 62 / 10 * (h * k ^ 2) := by ring
    linarith
  have M2 : 2 * u ^ 3 * k ^ 2 * (y ^ 3 - 1) ≤ 2 * u ^ 3 * k ^ 2 * (62 / 10 * h) := mul_le_mul_of_nonneg_left (abs_le.mp yb).2 (by positivity)
  have M12 : u ^ 3 * (h * k ^ 2) ≤ 2 * (ε * u ^ 4 * A) := by
    have : ε * u ^ 4 * A = u ^ 3 * (h * A) := by rw [hh]; ring
    rw [this]
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left kA h0.le) u3.le
    linarith
  have uu : u ^ 2 ≤ 417 / 100 * u ^ 4 := by
    have a : (49 / 100 : ℝ) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by norm_num) ul 2
    have : 1 ≤ 417 / 100 * u ^ 2 := by norm_num at a; linarith
    calc u ^ 2 = u ^ 2 * 1 := (mul_one _).symm
      _ ≤ u ^ 2 * (417 / 100 * u ^ 2) := mul_le_mul_of_nonneg_left this (sq_nonneg _)
      _ = _ := by ring
  have G0 : 0 ≤ ε * A := by positivity
  have G2 : ε * u ^ 2 * A ≤ 417 / 100 * (ε * u ^ 4 * A) := by
    have := mul_le_mul_of_nonneg_left uu G0
    linarith
  have M3 : u ^ 2 * (A * (Z - P * y ^ 2)) + 2 * u ^ 2 * (q * Z) ≤ 435 / 100 * (ε * u ^ 2 * A) := by
    have a : Z - P * y ^ 2 = (Z - P) - P * (y ^ 2 - 1) := by ring
    have b : |Z - P * y ^ 2| ≤ 815 / 100 * (h * k) := by
      rw [a]; refine (abs_sub _ _).trans ((add_le_add ZP (mul_abs_le P1 yb2)).trans (le_of_eq ?_)); ring
    have c := (abs_le.mp b).2
    have d : |q * Z| ≤ 1002 / 1000 * (2 * ε * A) := by
      rw [abs_mul]
      calc |q| * |Z| ≤ |q| * (1002 / 1000 * k) := mul_le_mul_of_nonneg_left Z1 (abs_nonneg _)
        _ = 1002 / 1000 * (|q| * k) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hq (by norm_num)
    have d := (abs_le.mp d).2
    have e : A * (Z - P * y ^ 2) ≤ A * (ε * (3 / 10)) := by
      refine mul_le_mul_of_nonneg_left (c.trans ?_) A0
      have : h * k ≤ ε * (155 / 100) * (1 / 45) := by rw [hh]; exact mul_le_mul (mul_le_mul_of_nonneg_left uh ε0.le) k1 hk (by positivity)
      linarith
    have f1 := mul_le_mul_of_nonneg_left e u2
    have f2 := mul_le_mul_of_nonneg_left d u2
    have g : 0 ≤ ε * u ^ 2 * A := by positivity
    linarith
  have M4 : u * A * (1 - y) ≤ 203 / 100 * (ε * u ^ 2 * A) := by
    have := mul_le_mul_of_nonneg_left (show 1 - y ≤ 203 / 100 * h by linarith) (mul_nonneg u0.le A0)
    have e : u * A * (203 / 100 * h) = 203 / 100 * (ε * u ^ 2 * A) := by rw [hh]; ring
    linarith
  have g : 0 ≤ ε * u ^ 4 * A := by positivity
  linarith

/-- the rounding of the powers -/
theorem tiny_round {k u v3 v5 A pc q ε : ℝ} (h3 : |v3 - u ^ 3| ≤ 1 / 288230376151711744) (h5 : |v5 - u ^ 5| ≤ 1 / 288230376151711744) (e0 : 1 / 1073741824 ≤ ε) (e1 : ε ≤ 1 / 4096)
    (k1 : k ≤ 1 / 45) (kA : k ^ 2 ≤ 2 * A) (hq : |q| * k ≤ 2 * ε * A) (ul : 49 / 100 ≤ u) (pc1 : |pc| ≤ 201 / 100 * k) :
    6 * (v5 - u ^ 5) * pc ^ 2 - 2 * (v3 - u ^ 3) * k ^ 2 + (v3 - u ^ 3) * ((A + 2 * q) * pc) ≤ ε * u ^ 4 * A := by
  have A0 : 0 ≤ A := by linarith [sq_nonneg k]
  have ε0 : 0 < ε := lt_of_lt_of_le (by norm_num) e0
  have e5 : 6 * (v5 - u ^ 5) * pc ^ 2 ≤ 1 / 288230376151711744 * 50 * A := by
    have a : |(v5 - u ^ 5) * pc ^ 2| ≤ 1 / 288230376151711744 * (201 / 100 * k) ^ 2 := mul_abs_le h5 (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) pc1 2)
    have := (abs_le.mp a).2
    have e : (201 / 100 * k) ^ 2 = 40401 / 10000 * k ^ 2 := by ring
    rw [e] at this
    linarith
  have e3 : -(2 * (v3 - u ^ 3) * k ^ 2) ≤ 1 / 288230376151711744 * 4 * A := by
    have := mul_le_mul_of_nonneg_right (abs_le.mp h3).1 (sq_nonneg k)
    linarith
  have e4 : (v3 - u ^ 3) * ((A + 2 * q) * pc) ≤ 1 / 288230376151711744 * A := by
    have a : |(A + 2 * q) * pc| ≤ A * (201 / 100 * k) + 2 * (201 / 100 * (2 * ε * A)) := by
      have : (A + 2 * q) * pc = A * pc + 2 * (q * pc) := by ring
      rw [this]
      refine (abs_add_le _ _).trans (add_le_add (mul_abs_le (le_of_eq (abs_of_nonneg A0)) pc1) ?_)
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      calc |q| * |pc| ≤ |q| * (201 / 100 * k) := mul_le_mul_of_nonneg_left pc1 (abs_nonneg _)
        _ = 201 / 100 * (|q| * k) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hq (by norm_num)
    have b := (abs_le.mp (mul_abs_le h3 a)).2
    have c : A * k ≤ A * (1 / 45) := mul_le_mul_of_nonneg_left k1 A0
    have d : ε * A ≤ 1 / 4096 * A := mul_le_mul_of_nonneg_right e1 A0
    linarith
  have rest : 1 / 288230376151711744 * 55 * A ≤ ε * u ^ 4 * A := by
    refine mul_le_mul_of_nonneg_right ?_ A0
    have : (49 / 100 : ℝ) ^ 4 ≤ u ^ 4 := pow_le_pow_left₀ (by norm_num) ul 4
    calc (1 / 288230376151711744 * 55 : ℝ) ≤ 1 / 1073741824 * (49 / 100) ^ 4 := by norm_num
      _ ≤ ε * u ^ 4 := mul_le_mul e0 this (by positivity) ε0.le
  linarith

/-- the loss in the normalized quantities -/
theorem tiny_loss {u y A R ε : ℝ} (e1 : ε ≤ 1 / 4096) (ε0 : 0 < ε) (A0 : 0 ≤ A) (R0 : 0 ≤ R) (ul : 49 / 100 ≤ u) (uh : u ≤ 155 / 100) (y0 : 0 < y) (y1 : |y - 1| ≤ 203 / 100 * (ε * u)) :
    A * R * (24 * (u * y) ^ 5 + 21 / 5 * (u * y) ^ 3) ≤ 48 * R * u ^ 4 * A := by
  have u0 : 0 < u := by linarith
  have hh1 : ε * u ≤ 1 / 2500 := (mul_le_mul e1 uh u0.le (by norm_num)).trans (by norm_num)
  have y2 : y ≤ 1001 / 1000 := by linarith [(abs_le.mp y1).2]
  have y5 : y ^ 5 ≤ 101 / 100 := (pow_le_pow_left₀ y0.le y2 5).trans (by norm_num)
  have y3 : y ^ 3 ≤ 101 / 100 := (pow_le_pow_left₀ y0.le y2 3).trans (by norm_num)
  have u4 : 0 < u ^ 4 := by positivity
  have u3 : 0 < u ^ 3 := by positivity
  have a : (u * y) ^ 5 ≤ 157 / 100 * u ^ 4 := by
    calc (u * y) ^ 5 = u * y ^ 5 * u ^ 4 := by ring
      _ ≤ 157 / 100 * u ^ 4 := mul_le_mul_of_nonneg_right ((mul_le_mul uh y5 (by positivity) (by norm_num)).trans (by norm_num)) u4.le
  have b : (u * y) ^ 3 ≤ 207 / 100 * u ^ 4 := by
    have c : 1 ≤ 2041 / 1000 * u := by linarith
    calc (u * y) ^ 3 = y ^ 3 * u ^ 3 := by ring
      _ ≤ 101 / 100 * (2041 / 1000 * u * u ^ 3) := mul_le_mul y3 (le_mul_of_one_le_left u3.le c) u3.le (by norm_num)
      _ = 101 / 100 * (2041 / 1000) * u ^ 4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) u4.le
  have AR : 0 ≤ A * R := mul_nonneg A0 R0
  calc A * R * (24 * (u * y) ^ 5 + 21 / 5 * (u * y) ^ 3) ≤ A * R * (48 * u ^ 4) := mul_le_mul_of_nonneg_left (by linarith) AR
    _ = _ := by ring

/-- **One pair.** -/
theorem tiny_pair {s sc r k p pc u v3 v5 A q ε R : ℝ} (hs : 13 / 20 ≤ s) (hs2 : s ≤ 2) (hsc : |s - sc| ≤ 2 * ε) (hu : |u * sc - 1| ≤ 1 / 2 ^ 42) (h3 : |v3 - u ^ 3| ≤ 1 / 2 ^ 58)
    (h5 : |v5 - u ^ 5| ≤ 1 / 2 ^ 58) (e0 : 1 / 2 ^ 30 ≤ ε) (e1 : ε ≤ 1 / 2 ^ 12) (hr : 0 < r) (hk : 0 ≤ k) (tri : |r - s| ≤ k) (hp : |p| ≤ s * k) (hpc : |p - pc| ≤ 2 * ε * k)
    (kA : k ^ 2 ≤ 2 * A) (kR : k ^ 2 ≤ 2 * R) (R1 : R ≤ 1 / 2 ^ 12) (hq : |q| * k ≤ 2 * ε * A) :
    6 * v5 * pc ^ 2 - 2 * v3 * k ^ 2 + v3 * (A + 2 * q) * pc + u * A - (256 * ε + 48 * R) * u ^ 4 * A ≤
      6 * p ^ 2 / s ^ 5 - 2 * k ^ 2 / s ^ 3 + A * p / s ^ 3 + A / s - loss s r k A := by
  have L := loss_small hs hr hk tri kA kR R1
  have s0 : 0 < s := by linarith
  have A0 : 0 ≤ A := by linarith [sq_nonneg k]
  have R0 : 0 ≤ R := by linarith [sq_nonneg k]
  have k1 : k ≤ 1 / 45 := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by norm_num) (kR.trans ?_)
    norm_num at R1 ⊢; linarith
  norm_num at e0 e1 hu h3 h5
  have ε0 : 0 < ε := lt_of_lt_of_le (by norm_num) e0
  obtain ⟨ul, uh, y, P, y0, si, pP, P1, y1, ZP⟩ := tiny_apx hs hs2 hsc hu e0 e1 hk hp hpc
  have M := tiny_main ε0 e1 hk k1 kA hq ul uh y0 P1 y1 ZP
  have pc1 : |pc| ≤ 201 / 100 * k := by
    have : pc = p - (p - pc) := by ring
    rw [this]
    refine (abs_sub _ _).trans ((add_le_add hp hpc).trans ?_)
    have a := mul_le_mul_of_nonneg_right hs2 hk
    have b := mul_le_mul_of_nonneg_right e1 hk
    linarith
  have E := tiny_round h3 h5 e0 e1 k1 kA hq ul pc1
  have L' := tiny_loss (A := A) (R := R) e1 ε0 A0 R0 ul uh y0 y1
  rw [si] at L
  have r1 : 6 * p ^ 2 / s ^ 5 - 2 * k ^ 2 / s ^ 3 + A * p / s ^ 3 + A / s = 6 * u ^ 3 * (P ^ 2 * y ^ 3) - 2 * u ^ 3 * k ^ 2 * y ^ 3 + u ^ 2 * (A * (P * y ^ 2)) + u * A * y := by
    have a : 6 * p ^ 2 / s ^ 5 - 2 * k ^ 2 / s ^ 3 + A * p / s ^ 3 + A / s = 6 * P ^ 2 * (1 / s) ^ 3 - 2 * k ^ 2 * (1 / s) ^ 3 + A * P * (1 / s) ^ 2 + A * (1 / s) := by
      rw [pP]; field_simp
    rw [a, si]; ring
  have l1 : 6 * v5 * pc ^ 2 - 2 * v3 * k ^ 2 + v3 * (A + 2 * q) * pc + u * A = 6 * u ^ 3 * (u * pc) ^ 2 - 2 * u ^ 3 * k ^ 2 + u ^ 2 * (A * (u * pc)) + 2 * u ^ 2 * (q * (u * pc)) + u * A +
      (6 * (v5 - u ^ 5) * pc ^ 2 - 2 * (v3 - u ^ 3) * k ^ 2 + (v3 - u ^ 3) * ((A + 2 * q) * pc)) := by ring
  rw [r1, l1]
  have key : (256 * ε + 48 * R) * u ^ 4 * A = 256 * (ε * u ^ 4 * A) + 48 * R * u ^ 4 * A := by ring
  rw [key]
  have g : 0 ≤ ε * u ^ 4 * A := by positivity
  linarith
end CAP.Slab
