module

public import CAP.Slab.TinyPair
public import CAP.Slab.Real
public import Mathlib.Algebra.Order.Chebyshev

/-!
# The last step at the minimizer

The quadratic function `QF` of a slab is positive for all displacements. Its part of the second order is therefore nonnegative (`hom_nonneg`), and this gives the strict local
minimality of a critical configuration `X` whose distance from the centre of the slab is small (`tiny`): a second critical configuration near `X` with at most the same energy is `X`.
-/

@[expose] public section

namespace CAP.Slab
open Finset
open scoped RealInnerProductSpace

/-- the part of the second order of the function of a pair -/
def ph (c u v3 v5 d : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  6 * v5 i j * ip (df c i j) (df d i j) ^ 2 - 2 * v3 i j * ip (df d i j) (df d i j) - 2 * v3 i j * (ip (c i) (d i) + ip (c j) (d j)) * ip (df c i j) (df d i j) +
    u i j * (ip (d i) (d i) + ip (d j) (d j))

theorem pf_smul (c u v3 v5 v8 d : ℕ → ℕ → ℝ) (s : ℝ) (i j : ℕ) : pf c u v3 v5 v8 (fun i a => s * d i a) i j =
    (12 * u i j - 3 * (ep c i + ep c j) * u i j) + s * (4 * u i j * (ip (c i) (d i) + ip (c j) (d j)) - v8 i j * ip (df c i j) (df d i j)) + s ^ 2 * ph c u v3 v5 d i j := by
  unfold pf pq ph ip df; ring

theorem quad_nonneg {K L H : ℝ} (h : ∀ s : ℝ, 0 < K + s * L + s ^ 2 * H) : 0 ≤ H := by
  by_contra c
  have c : 0 < -H := by linarith [not_le.mp c]
  have h1 : ∀ s : ℝ, 0 < K + s ^ 2 * H := fun s => by
    have a := h s; have b := h (-s); rw [neg_sq] at b; linarith
  have a0 : 0 ≤ |K| / -H := by positivity
  have h2 := h1 (1 + |K| / -H)
  have e : |K| / -H * H = -|K| := by rw [div_neg, neg_mul, div_mul_cancel₀ _ (show H ≠ 0 from ne_of_lt (by linarith))]
  have f : (1 + |K| / -H) ^ 2 * H ≤ (1 + |K| / -H) * H := by
    have : 0 ≤ (1 + |K| / -H) * (|K| / -H) * -H := by positivity
    nlinarith
  have g := le_abs_self K
  linarith

section
variable {n : ℕ} {c u v3 v5 v8 al be : ℕ → ℕ → ℝ} {μ ω : ℝ} {k : ℕ → ℕ → ℕ → ℕ → ℝ} {E l : ℕ → ℕ → ℝ} {Θ B π kd kc t lm Es : ℝ}

/-- **The part of the second order** of a positive quadratic function. -/
theorem hom_nonneg {d : ℕ → ℕ → ℝ} {lam : ℝ} (h : ∀ s : ℝ, 0 < QF n c u v3 v5 v8 al be μ ω k E l Θ B π kd kc t lm Es (fun i a => s * d i a) (s * lam)) :
    0 ≤ ∑ i ∈ range n, ∑ j ∈ range n, (if i = j then 0 else ph c u v3 v5 d i j) + 32 * μ * ∑ i ∈ range n, ip (c i) (d i) ^ 2 +
      ω * (ga n c d 0 1 ^ 2 + ga n c d 1 2 ^ 2 + ga n c d 2 0 ^ 2) - Θ * qf n k (fun i a => d i a - lam * E i a) -
      B * ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), yp (fm c al be) E (fun i a => 2 * d i a - lam * E i a) i j ^ 2 + π * (dt n l d - lam * dt n l E) ^ 2 +
      kd * dt n d d + t * lam ^ 2 - (n / 2 ^ 25 + 1 / 2 ^ 13) * dt n d d := by
  refine quad_nonneg (K := ∑ i ∈ range n, ∑ j ∈ range n, (if i = j then 0 else 12 * u i j - 3 * (ep c i + ep c j) * u i j) + kc - t * lm ^ 2 - 24 * Es - (n ^ 2 / 2 ^ 36 + n / 2 ^ 34))
    (L := ∑ i ∈ range n, ∑ j ∈ range n, (if i = j then 0 else 4 * u i j * (ip (c i) (d i) + ip (c j) (d j)) - v8 i j * ip (df c i j) (df d i j))) fun s => ?_
  refine lt_of_lt_of_eq (h s) ?_
  have p1 : ∑ i ∈ range n, ∑ j ∈ range n, (if i = j then 0 else pf c u v3 v5 v8 (fun i a => s * d i a) i j) =
      ∑ i ∈ range n, ∑ j ∈ range n, (if i = j then 0 else 12 * u i j - 3 * (ep c i + ep c j) * u i j) +
        s * ∑ i ∈ range n, ∑ j ∈ range n, (if i = j then 0 else 4 * u i j * (ip (c i) (d i) + ip (c j) (d j)) - v8 i j * ip (df c i j) (df d i j)) +
        s ^ 2 * ∑ i ∈ range n, ∑ j ∈ range n, (if i = j then 0 else ph c u v3 v5 d i j) := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split
    · ring
    · rw [pf_smul]
  have p2 : ∑ i ∈ range n, ip (c i) (fun a => s * d i a) ^ 2 = s ^ 2 * ∑ i ∈ range n, ip (c i) (d i) ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by unfold ip; ring
  have p3 : ∀ p q, ga n c (fun i a => s * d i a) p q = s * ga n c d p q := fun p q => by
    unfold ga; rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  have p4 : qf n k (fun i a => s * d i a - s * lam * E i a) = s ^ 2 * qf n k (fun i a => d i a - lam * E i a) := by
    rw [← qf_smul]; exact congrArg _ (by funext i a; ring)
  have p5 : ∀ i j, yp (fm c al be) E (fun i a => 2 * (s * d i a) - s * lam * E i a) i j = s * yp (fm c al be) E (fun i a => 2 * d i a - lam * E i a) i j := fun i j => by
    unfold yp; rw [mul_sum]; refine sum_congr rfl fun e _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun f _ => by ring
  have p6 : dt n l (fun i a => s * d i a) = s * dt n l d := by
    unfold dt; rw [mul_sum]; refine sum_congr rfl fun e _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun f _ => by ring
  have p7 : dt n (fun i a => s * d i a) (fun i a => s * d i a) = s ^ 2 * dt n d d := by
    unfold dt; rw [mul_sum]; refine sum_congr rfl fun e _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun f _ => by ring
  have p8 : ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), yp (fm c al be) E (fun i a => 2 * (s * d i a) - s * lam * E i a) i j ^ 2 =
      s ^ 2 * ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), yp (fm c al be) E (fun i a => 2 * d i a - lam * E i a) i j ^ 2 := by
    rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [p5, mul_pow]
  unfold QF
  rw [p1, p2, p3, p3, p3, p4, p6, p7, p8]
  ring
end

/-! ### The theorem -/
section
variable {n : ℕ} {X Y : Fin n → V} {c : ℕ → ℕ → ℝ} {K0 r0 μ : ℝ} {u v3 v5 v8 al be τ : ℕ → ℕ → ℝ}

theorem ip_cs (v w : ℕ → ℝ) : ip v w ^ 2 ≤ ip v v * ip w w := by
  unfold ip; nlinarith [sq_nonneg (v 0 * w 1 - v 1 * w 0), sq_nonneg (v 0 * w 2 - v 2 * w 0), sq_nonneg (v 1 * w 2 - v 2 * w 1)]
theorem ip_nonneg (v : ℕ → ℝ) : 0 ≤ ip v v := by unfold ip; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

/-- the energy of `Y` against the energy of `X`, one pair -/
theorem pair_two (hX : ∀ i, ‖X i‖ = 1) (hY : ∀ i, ‖Y i‖ = 1) {i j : Fin n} (s0 : 0 < ‖X i - X j‖) (r0 : 0 < ‖Y i - Y j‖) :
    pt Y (fun i => Y i - X i) i j + 2 * pt X (fun i => Y i - X i) i j - 36 * ‖X i - X j‖⁻¹ =
      6 * ⟪X i - X j, (Y i - X i) - (Y j - X j)⟫ ^ 2 / ‖X i - X j‖ ^ 5 - 2 * ‖(Y i - X i) - (Y j - X j)‖ ^ 2 / ‖X i - X j‖ ^ 3 +
        (‖Y i - X i‖ ^ 2 + ‖Y j - X j‖ ^ 2) * ⟪X i - X j, (Y i - X i) - (Y j - X j)⟫ / ‖X i - X j‖ ^ 3 + (‖Y i - X i‖ ^ 2 + ‖Y j - X j‖ ^ 2) / ‖X i - X j‖ -
        loss ‖X i - X j‖ ‖Y i - Y j‖ ‖(Y i - X i) - (Y j - X j)‖ (‖Y i - X i‖ ^ 2 + ‖Y j - X j‖ ^ 2) := by
  have a : ∀ i, 2 * ⟪Y i, Y i - X i⟫ = ‖Y i - X i‖ ^ 2 := fun i => by
    rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, hX, hY]; ring
  have b : ∀ i, 2 * ⟪X i, Y i - X i⟫ = -‖Y i - X i‖ ^ 2 := fun i => by
    rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, hX, hY, real_inner_comm]; ring
  have ye : Y i - Y j = (X i - X j) + ((Y i - X i) - (Y j - X j)) := by abel
  have hr : ‖Y i - Y j‖ ^ 2 = ‖X i - X j‖ ^ 2 + 2 * ⟪X i - X j, (Y i - X i) - (Y j - X j)⟫ + ‖(Y i - X i) - (Y j - X j)‖ ^ 2 := by rw [ye, norm_add_sq_real]
  have ip : ⟪Y i - Y j, (Y i - X i) - (Y j - X j)⟫ = ⟪X i - X j, (Y i - X i) - (Y j - X j)⟫ + ‖(Y i - X i) - (Y j - X j)‖ ^ 2 := by
    rw [ye, inner_add_left, real_inner_self_eq_norm_sq]
  have t1 : pt Y (fun i => Y i - X i) i j = 4 * (3 / ‖Y i - Y j‖ + (⟪X i - X j, (Y i - X i) - (Y j - X j)⟫ + ‖(Y i - X i) - (Y j - X j)‖ ^ 2) / ‖Y i - Y j‖ ^ 3 -
      (‖Y i - X i‖ ^ 2 + ‖Y j - X j‖ ^ 2) / 4 / ‖Y i - Y j‖) := by unfold pt; rw [ip, a, a]
  have t2 : pt X (fun i => Y i - X i) i j = 12 / ‖X i - X j‖ + 4 * ⟪X i - X j, (Y i - X i) - (Y j - X j)⟫ / ‖X i - X j‖ ^ 3 + (‖Y i - X i‖ ^ 2 + ‖Y j - X j‖ ^ 2) / ‖X i - X j‖ := by
    unfold pt; rw [b, b]; field_simp; ring
  rw [t1, t2]
  rcases (norm_nonneg ((Y i - X i) - (Y j - X j))).eq_or_lt with h | h
  · have z : (Y i - X i) - (Y j - X j) = 0 := norm_eq_zero.mp h.symm
    have e : Y i - Y j = X i - X j := by rw [ye, z, add_zero]
    rw [e, z, norm_zero, inner_zero_right, loss_zero]
    field_simp; ring
  · rw [pair_exact s0 r0 h hr]
    field_simp; ring

/-- **Strict local minimality.** -/
theorem tiny (hX : ∀ i, ‖X i‖ = 1) (hY : ∀ i, ‖Y i‖ = 1) (sX : Stat X) (sY : Stat Y) (sepX : ∀ i j, i ≠ j → 13 / 20 ≤ ‖X i - X j‖) (sepY : ∀ i j, i ≠ j → 0 < ‖Y i - Y j‖)
    (C : Cen n K0 r0 c u v3 v5 v8 al be τ μ) (us : ∀ i j, u j i = u i j) {ω : ℝ} {k : ℕ → ℕ → ℕ → ℕ → ℝ} {E l : ℕ → ℕ → ℝ} {Θ B π kd kc lm Es : ℝ}
    (HQ : ∀ d : ℕ → ℕ → ℝ, (∀ a, d n a = 0) → ∀ lam, 0 < QF n c u v3 v5 v8 al be μ ω k E l Θ B π kd kc 0 lm Es d lam) (hΘ : 0 ≤ Θ) (hB : 0 ≤ B) (hω : 0 ≤ ω) (hμ : μ ≤ 2)
    (hk : ∀ d, 0 ≤ qf n k d) (q0 : dt n l E ≠ 0) {ε R T : ℝ} (cl : ∀ i : Fin n, (X i 0 - c i 0) ^ 2 + (X i 1 - c i 1) ^ 2 + (X i 2 - c i 2) ^ 2 ≤ ε ^ 2) (e0 : 1 / 2 ^ 30 ≤ ε) (e1 : ε ≤ 1 / 2 ^ 12)
    (hR : ∑ i, ‖Y i - X i‖ ^ 2 ≤ R) (R1 : R ≤ 1 / 2 ^ 12) (gX : ∀ p q : Fin 3, ∑ i, (Y i - X i) p * X i q = ∑ i, (Y i - X i) q * X i p)
    (hT : ∀ i < n, ∑ j ∈ range n, (if i = j then 0 else u i j ^ 4) ≤ T) (num : 2 * T * (256 * ε + 48 * R) + 64 * (R / 2 + 2 * ε ^ 2) + 3 * ω * n * ε ^ 2 < -kd) (hE : en Y ≤ en X) : Y = X := by
  have ε0 : 0 < ε := lt_of_lt_of_le (by positivity) e0
  let δ : Fin n → V := fun i => Y i - X i
  let vc : Fin n → V := fun i => !₂[c i 0, c i 1, c i 2]
  have vc' : ∀ (i : Fin n) (a : Fin 3), vc i a = c i a := fun i a => by fin_cases a <;> rfl
  let d : ℕ → ℕ → ℝ := fun i a => if h : i < n ∧ a < 3 then δ ⟨i, h.1⟩ ⟨a, h.2⟩ else 0
  have de : ∀ (i : Fin n) (a : Fin 3), d i a = δ i a := fun i a => dif_pos (⟨i.isLt, a.isLt⟩ : (i : ℕ) < n ∧ (a : ℕ) < 3)
  have dn : ∀ a, d n a = 0 := fun a => dif_neg (by simp)
  have g2 : ∀ i, ‖X i - vc i‖ ≤ ε := fun i => by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) ε0.le (le_of_eq_of_le ?_ (cl i))
    rw [nq3]; simp only [PiLp.sub_apply, vc']; rfl
  have Ai : ∀ i : Fin n, ip (d i) (d i) = ‖δ i‖ ^ 2 := fun i => by
    have h := de i
    rw [nq3]; unfold ip; rw [← h 0, ← h 1, ← h 2]; simp only [Fin.val_zero, Fin.val_one, Fin.val_two]; ring
  have cd : ∀ i : Fin n, ip (c i) (d i) = ⟪vc i, δ i⟫ := fun i => by
    have h := de i
    rw [in3, vc', vc', vc', ← h 0, ← h 1, ← h 2]; rfl
  have Dd : dt n d d = ∑ i, ‖δ i‖ ^ 2 := by rw [dt_ip, sum_range]; exact sum_congr rfl fun i _ => Ai i
  have one : ∀ i, ‖δ i‖ ^ 2 ≤ R := fun i => (single_le_sum (f := fun i => ‖δ i‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans hR
  have R0 : 0 ≤ R := (sum_nonneg fun _ _ => sq_nonneg _).trans hR
  have b : ∀ i, 2 * ⟪X i, δ i⟫ = -‖δ i‖ ^ 2 := fun i => by
    show 2 * ⟪X i, Y i - X i⟫ = -‖Y i - X i‖ ^ 2
    rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, hX, hY, real_inner_comm]; ring
  have gd : ∀ i, |⟪X i - vc i, δ i⟫| ≤ ε * ‖δ i‖ := fun i => (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (g2 i) (norm_nonneg _))
  -- the radial part
  have rad : ∀ i : Fin n, ip (c i) (d i) ^ 2 ≤ (R / 2 + 2 * ε ^ 2) * ‖δ i‖ ^ 2 := fun i => by
    have a : ip (c i) (d i) = -(‖δ i‖ ^ 2 / 2) - ⟪X i - vc i, δ i⟫ := by rw [cd, inner_sub_left]; linarith [b i]
    have h1 : ⟪X i - vc i, δ i⟫ ^ 2 ≤ ε ^ 2 * ‖δ i‖ ^ 2 := by rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (gd i) 2
    have h2 : ‖δ i‖ ^ 2 * ‖δ i‖ ^ 2 ≤ R * ‖δ i‖ ^ 2 := mul_le_mul_of_nonneg_right (one i) (sq_nonneg _)
    rw [a]
    have h3 := sq2 (-(‖δ i‖ ^ 2 / 2)) (-⟪X i - vc i, δ i⟫)
    rw [← sub_eq_add_neg] at h3
    refine h3.trans ?_
    rw [neg_sq, neg_sq, show (‖δ i‖ ^ 2 / 2) ^ 2 = ‖δ i‖ ^ 2 * ‖δ i‖ ^ 2 / 4 by ring]
    linarith
  -- the rotations
  have gau : ∀ p q : Fin 3, ga n c d p q ^ 2 ≤ n * ε ^ 2 * dt n d d := fun p q => by
    have a : ga n c d p q = -∑ i : Fin n, ((X i - vc i) p * δ i q - (X i - vc i) q * δ i p) := by
      unfold ga
      rw [sum_range]
      have h : ∑ i : Fin n, (X i p * δ i q - X i q * δ i p) = 0 := by
        rw [sum_sub_distrib, sub_eq_zero]
        have := gX q p
        simp only [mul_comm (X _ _)]
        exact this
      rw [← sub_eq_zero, sub_neg_eq_add, ← sum_add_distrib, ← h]
      refine sum_congr rfl fun i _ => ?_
      have e1 : ∀ a : Fin 3, (X i - vc i) a = X i a - c i a := fun a => by rw [PiLp.sub_apply, vc']
      rw [de, de, e1, e1]; ring
    have z : ∀ i : Fin n, ((X i - vc i) p * δ i q - (X i - vc i) q * δ i p) ^ 2 ≤ ε ^ 2 * ‖δ i‖ ^ 2 := fun i => by
      have h1 : (X i - vc i) p ^ 2 + (X i - vc i) q ^ 2 ≤ ε ^ 2 ∨ p = q := by
        by_cases e : p = q
        · exact Or.inr e
        · left
          have : ‖X i - vc i‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (g2 i) 2
          rw [nq3] at this
          have a0 := sq_nonneg ((X i - vc i) 0); have a1 := sq_nonneg ((X i - vc i) 1); have a2 := sq_nonneg ((X i - vc i) 2)
          fin_cases p <;> fin_cases q <;> first | exact absurd rfl e | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; linarith)
      rcases h1 with h1 | rfl
      · have h2 : δ i p ^ 2 + δ i q ^ 2 ≤ ‖δ i‖ ^ 2 ∨ p = q := by
          by_cases e : p = q
          · exact Or.inr e
          · left
            rw [nq3]
            have a0 := sq_nonneg (δ i 0); have a1 := sq_nonneg (δ i 1); have a2 := sq_nonneg (δ i 2)
            fin_cases p <;> fin_cases q <;> first | exact absurd rfl e | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; linarith)
        rcases h2 with h2 | rfl
        · refine le_trans ?_ (mul_le_mul h1 h2 (by positivity) (by positivity))
          nlinarith [sq_nonneg ((X i - vc i) p * δ i p + (X i - vc i) q * δ i q)]
        · rw [sub_self, zero_pow two_ne_zero]; positivity
      · rw [sub_self, zero_pow two_ne_zero]; positivity
    rw [a, neg_sq, Dd, mul_assoc, mul_sum]
    refine (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i : Fin n => (X i - vc i) p * δ i q - (X i - vc i) q * δ i p)).trans ?_
    rw [card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => z i) (Nat.cast_nonneg _)
  -- the pairs
  let κ := 256 * ε + 48 * R
  have pair : ∀ i j : Fin n, (if (i : ℕ) = j then 0 else ph c u v3 v5 d i j) - κ * (if (i : ℕ) = j then 0 else u i j ^ 4) * (‖δ i‖ ^ 2 + ‖δ j‖ ^ 2) ≤
      pt Y (fun i => Y i - X i) i j + 2 * pt X (fun i => Y i - X i) i j - 36 * ‖X i - X j‖⁻¹ := fun i j => by
    by_cases h : i = j
    · subst h
      rw [if_pos rfl, if_pos rfl]; simp [pt]
    have hij : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
    rw [if_neg hij, if_neg hij, pair_two hX hY (by linarith [sepX i j h]) (sepY i j h)]
    have ec : ∀ a : Fin 3, (vc i - vc j) a = df c i j a := fun a => by rw [PiLp.sub_apply, vc', vc']; rfl
    have ed : ∀ a : Fin 3, (δ i - δ j) a = df d i j a := fun a => by rw [PiLp.sub_apply, ← de, ← de]; rfl
    have sc : √(ip (df c i j) (df c i j)) = ‖vc i - vc j‖ := by
      rw [show ip (df c i j) (df c i j) = ‖vc i - vc j‖ ^ 2 by
        rw [nq3, ec, ec, ec]; unfold ip; simp only [Fin.val_zero, Fin.val_one, Fin.val_two]; ring, Real.sqrt_sq (norm_nonneg _)]
    have pc : ip (df c i j) (df d i j) = ⟪vc i - vc j, δ i - δ j⟫ := by rw [in3, ec, ec, ec, ed, ed, ed]; rfl
    have qc : ip (df d i j) (df d i j) = ‖δ i - δ j‖ ^ 2 := by
      rw [nq3, ed, ed, ed]; unfold ip; simp only [Fin.val_zero, Fin.val_one, Fin.val_two]; ring
    have G : ‖(X i - X j) - (vc i - vc j)‖ ≤ 2 * ε := by
      have : (X i - X j) - (vc i - vc j) = (X i - vc i) - (X j - vc j) := by abel
      rw [this]; exact (norm_sub_le _ _).trans (by linarith [g2 i, g2 j])
    have kk : ‖δ i - δ j‖ ≤ ‖δ i‖ + ‖δ j‖ := norm_sub_le _ _
    have kA : ‖δ i - δ j‖ ^ 2 ≤ 2 * (‖δ i‖ ^ 2 + ‖δ j‖ ^ 2) := (pow_le_pow_left₀ (norm_nonneg _) kk 2).trans (sq2 _ _)
    have two : ‖δ i‖ ^ 2 + ‖δ j‖ ^ 2 ≤ R := by
      refine le_trans ?_ hR
      rw [← sum_pair (f := fun i => ‖δ i‖ ^ 2) h]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    have hu := C.hu i i.isLt j j.isLt hij
    rw [sc] at hu
    have key := tiny_pair (s := ‖X i - X j‖) (sc := ‖vc i - vc j‖) (r := ‖Y i - Y j‖) (k := ‖δ i - δ j‖) (p := ⟪X i - X j, δ i - δ j⟫) (pc := ⟪vc i - vc j, δ i - δ j⟫) (u := u i j)
      (v3 := v3 i j) (v5 := v5 i j) (A := ‖δ i‖ ^ 2 + ‖δ j‖ ^ 2) (q := ⟪X i - vc i, δ i⟫ + ⟪X j - vc j, δ j⟫) (ε := ε) (R := R) (sepX i j h)
      ((norm_sub_le _ _).trans (by rw [hX, hX]; norm_num)) ((abs_norm_sub_norm_le _ _).trans G) hu (C.h3 i i.isLt j j.isLt hij) (C.h5 i i.isLt j j.isLt hij) e0 e1 (sepY i j h) (norm_nonneg _)
      (by have := abs_norm_sub_norm_le (Y i - Y j) (X i - X j)
          rwa [show Y i - Y j - (X i - X j) = δ i - δ j by show _ = (Y i - X i) - (Y j - X j); abel] at this)
      (abs_real_inner_le_norm _ _) (by rw [← inner_sub_left]; exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right G (norm_nonneg _))) kA (kA.trans (by linarith)) R1
      (by
        have a1 : |⟪X i - vc i, δ i⟫ + ⟪X j - vc j, δ j⟫| ≤ ε * (‖δ i‖ + ‖δ j‖) := (abs_add_le _ _).trans (by linarith [gd i, gd j])
        calc _ ≤ ε * (‖δ i‖ + ‖δ j‖) * (‖δ i‖ + ‖δ j‖) := mul_le_mul a1 kk (norm_nonneg _) (by positivity)
          _ = ε * (‖δ i‖ + ‖δ j‖) ^ 2 := by ring
          _ ≤ ε * (2 * (‖δ i‖ ^ 2 + ‖δ j‖ ^ 2)) := mul_le_mul_of_nonneg_left (sq2 _ _) ε0.le
          _ = _ := by ring)
    refine le_trans (le_of_eq ?_) key
    have m : ip (c i) (d i) + ip (c j) (d j) = -((‖δ i‖ ^ 2 + ‖δ j‖ ^ 2) + 2 * (⟪X i - vc i, δ i⟫ + ⟪X j - vc j, δ j⟫)) / 2 := by
      rw [cd, cd, inner_sub_left, inner_sub_left]; linarith [b i, b j]
    unfold ph
    rw [pc, qc, m, Ai, Ai]
    ring
  -- the sum of the pairs
  have S := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin n))) => sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin n))) => pair i j
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at S
  have eY := energy_center hY sY fun i => Y i - X i
  have eX := energy_center hX sX fun i => Y i - X i
  have eX' : ∑ i, ∑ j, ‖X i - X j‖⁻¹ = 2 * en X := by unfold en; ring
  rw [← eY, ← eX, eX'] at S
  have w1 : ∑ i : Fin n, ∑ j : Fin n, κ * (if (i : ℕ) = j then 0 else u i j ^ 4) * (‖δ i‖ ^ 2 + ‖δ j‖ ^ 2) ≤ κ * (2 * T) * dt n d d := by
    have a1 : ∑ i : Fin n, ∑ j : Fin n, (if (i : ℕ) = j then 0 else u i j ^ 4) * ‖δ i‖ ^ 2 ≤ T * dt n d d := by
      rw [Dd, mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [← sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have := hT i i.isLt
      rw [sum_range] at this; exact this
    have a2 : ∑ i : Fin n, ∑ j : Fin n, (if (i : ℕ) = j then 0 else u i j ^ 4) * ‖δ j‖ ^ 2 ≤ T * dt n d d := by
      rw [sum_comm]
      refine le_trans (le_of_eq ?_) a1
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      by_cases h : (i : ℕ) = j
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (Ne.symm h), us]
    have κ0 : 0 ≤ κ := by positivity
    calc _ = κ * (∑ i : Fin n, ∑ j : Fin n, (if (i : ℕ) = j then 0 else u i j ^ 4) * ‖δ i‖ ^ 2 + ∑ i : Fin n, ∑ j : Fin n, (if (i : ℕ) = j then 0 else u i j ^ 4) * ‖δ j‖ ^ 2) := by
          rw [← sum_add_distrib, mul_sum]
          refine sum_congr rfl fun i _ => ?_
          rw [← sum_add_distrib, mul_sum]
          exact sum_congr rfl fun j _ => by ring
      _ ≤ κ * (T * dt n d d + T * dt n d d) := mul_le_mul_of_nonneg_left (add_le_add a1 a2) κ0
      _ = _ := by ring
  -- the part of the second order
  have H := hom_nonneg (d := d) (lam := dt n l d / dt n l E) fun s => HQ (fun i a => s * d i a) (fun a => by rw [dn, mul_zero]) _
  rw [div_mul_cancel₀ _ q0, sub_self] at H
  have z1 := mul_nonneg hΘ (hk fun i a => d i a - dt n l d / dt n l E * E i a)
  have z2 := mul_nonneg hB (sum_nonneg fun i (_ : i ∈ range (n + 1)) => sum_nonneg fun j (_ : j ∈ range (n + 1)) => sq_nonneg (yp (fm c al be) E (fun i a => 2 * d i a - dt n l d / dt n l E * E i a) i j))
  have rad' : 32 * μ * ∑ i ∈ range n, ip (c i) (d i) ^ 2 ≤ 64 * (R / 2 + 2 * ε ^ 2) * dt n d d := by
    have a : ∑ i ∈ range n, ip (c i) (d i) ^ 2 ≤ (R / 2 + 2 * ε ^ 2) * dt n d d := by
      rw [Dd, mul_sum, sum_range]; exact sum_le_sum fun i _ => rad i
    have a0 : 0 ≤ ∑ i ∈ range n, ip (c i) (d i) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have := mul_le_mul_of_nonneg_right (show 32 * μ ≤ 64 by linarith) a0
    linarith
  have gau' : ω * (ga n c d 0 1 ^ 2 + ga n c d 1 2 ^ 2 + ga n c d 2 0 ^ 2) ≤ 3 * ω * n * ε ^ 2 * dt n d d := by
    have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (gau 0 1) (gau 1 2)) (gau 2 0)) hω
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at this
    linarith
  have pp : ∑ i ∈ range n, ∑ j ∈ range n, (if i = j then 0 else ph c u v3 v5 d i j) = ∑ i : Fin n, ∑ j : Fin n, (if (i : ℕ) = j then 0 else ph c u v3 v5 d i j) := by
    rw [sum_range]; exact sum_congr rfl fun i _ => by rw [sum_range]
  rw [pp] at H
  have D0 := dt_nonneg n d
  have n0 : 0 ≤ ((n : ℝ) / 2 ^ 25 + 1 / 2 ^ 13) * dt n d d := by positivity
  have fin : dt n d d ≤ 0 := by
    by_contra h
    have := mul_lt_mul_of_pos_right num (not_le.mp h)
    linarith
  funext i
  have a : ‖δ i‖ ^ 2 ≤ 0 := (single_le_sum (f := fun i => ‖δ i‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans (Dd ▸ fin)
  have : δ i = 0 := by rw [← norm_eq_zero]; exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm a (sq_nonneg _))
  exact sub_eq_zero.mp this
end
end CAP.Slab
