module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# The energy of a stationary configuration around an arbitrary centre

For a stationary configuration `Y` of `n` unit vectors and any centre `c` the energy is a quadratic function of `d = Y - c` minus a loss of the fourth order:
the equations of equilibrium remove all terms of the third order (comparison at weight one third).

* `energy_center`: the sum over the ordered pairs,
* `pair_exact`: one pair, with the remainders `lam` and `kap`.
-/

@[expose] public section

namespace CAP.Slab
open Finset
open scoped RealInnerProductSpace

abbrev V := EuclideanSpace ℝ (Fin 3)
variable {n : ℕ}

/-- The energy as half the sum over the ordered pairs. -/
noncomputable def en (Y : Fin n → V) : ℝ := (∑ i, ∑ j, ‖Y i - Y j‖⁻¹) / 2
/-- The equations of equilibrium. -/
def Stat (Y : Fin n → V) : Prop := ∀ i, ∑ j, (‖Y i - Y j‖⁻¹) ^ 3 • (Y j - ⟪Y i, Y j⟫ • Y i) = (0 : V)

/-- The term of an ordered pair: `4 (3 / r + ⟪y, e⟫ / r³ - (D i + D j) / (4 r))` with `D i = 2 ⟪Y i, d i⟫`. -/
noncomputable def pt (Y d : Fin n → V) (i j : Fin n) : ℝ :=
  4 * (3 / ‖Y i - Y j‖ + ⟪Y i - Y j, d i - d j⟫ / ‖Y i - Y j‖ ^ 3 - (2 * ⟪Y i, d i⟫ + 2 * ⟪Y j, d j⟫) / 4 / ‖Y i - Y j‖)

/-- **The energy of a stationary configuration**, with any field `d`. -/
theorem energy_center {Y : Fin n → V} (hY : ∀ i, ‖Y i‖ = 1) (sy : Stat Y) (d : Fin n → V) : 24 * en Y = ∑ i, ∑ j, pt Y d i j := by
  let f := fun i j => (‖Y i - Y j‖⁻¹) ^ 3 * (⟪Y j, d i⟫ - ⟪Y i, Y j⟫ * ⟪Y i, d i⟫)
  have row (i) : ∑ j, f i j = 0 := by
    have h := congrArg (fun v : V => ⟪v, d i⟫) (sy i)
    simpa only [sum_inner, real_inner_smul_left, inner_sub_left, inner_zero_left, f] using h
  have tot : ∑ i, ∑ j, (f i j + f j i) = 0 := by
    simp only [sum_add_distrib, row]
    rw [sum_comm]; simp [row]
  have e : ∀ i j, pt Y d i j = 12 * ‖Y i - Y j‖⁻¹ - 4 * (f i j + f j i) := by
    intro i j
    have s2 : ‖Y i - Y j‖ ^ 2 = 2 - 2 * ⟪Y i, Y j⟫ := by rw [norm_sub_sq_real, hY, hY]; ring
    have c1 : ⟪Y j, Y i⟫ = ⟪Y i, Y j⟫ := real_inner_comm _ _
    unfold pt
    by_cases z : ‖Y i - Y j‖ = 0
    · simp [f, z, norm_sub_rev (Y j) (Y i)]
    have t : (2 * ⟪Y i, d i⟫ + 2 * ⟪Y j, d j⟫) / 4 / ‖Y i - Y j‖ = (2 * ⟪Y i, d i⟫ + 2 * ⟪Y j, d j⟫) / 4 * ‖Y i - Y j‖ ^ 2 / ‖Y i - Y j‖ ^ 3 := by
      field_simp
    rw [t, s2]
    simp only [f, norm_sub_rev (Y j) (Y i), c1, inner_sub_left, inner_sub_right]
    ring
  simp only [e, sum_sub_distrib, ← mul_sum, tot]
  unfold en; ring

/-! ### One pair -/

/-- The remainder of `3 / r + ⟪y, e⟫ / r ^ 3`, normalized: `w` the change of the chord over `|e|`, `ρ` the new chord over the old one. -/
noncomputable def lam (w ρ : ℝ) : ℝ :=
  3 / 8 * (1 - w ^ 2) ^ 2 - w ^ 2 * (1 - w ^ 2) * (3 / (2 * ρ) + 1 / (2 * ρ ^ 3)) + w ^ 2 * (2 * w ^ 2 - 1) / ρ ^ 2
/-- The remainder of `1 / r`, normalized. -/
noncomputable def kap (w ρ : ℝ) : ℝ := (1 + 2 / ρ) * w ^ 2 - 1

theorem lam_exact {s r k p : ℝ} (hs : 0 < s) (hr : 0 < r) (hk : 0 < k) (h : r ^ 2 = s ^ 2 + 2 * p + k ^ 2) :
    3 / r + (p + k ^ 2) / r ^ 3 = 3 / s - 2 * p / s ^ 3 - k ^ 2 / (2 * s ^ 3) + 3 / 2 * p ^ 2 / s ^ 5 -
      k ^ 4 / s ^ 5 * lam ((r - s) / k) (r / s) := by
  have hp : p = (r ^ 2 - s ^ 2 - k ^ 2) / 2 := by linarith
  subst hp
  unfold lam
  field_simp
  ring

theorem inv_exact {s r k p : ℝ} (hs : 0 < s) (hr : 0 < r) (hk : 0 < k) (h : r ^ 2 = s ^ 2 + 2 * p + k ^ 2) :
    1 / r = 1 / s - p / s ^ 3 + k ^ 2 * kap ((r - s) / k) (r / s) / (2 * s ^ 3) := by
  have hp : p = (r ^ 2 - s ^ 2 - k ^ 2) / 2 := by linarith
  subst hp
  unfold kap
  field_simp
  ring

/-- The loss of a pair: `s`, `r` the chords, `k = |e|`, `D` the sum of the two numbers `2 ⟪y, d⟫`. -/
noncomputable def loss (s r k D : ℝ) : ℝ :=
  4 * (k ^ 4 / s ^ 5 * lam ((r - s) / k) (r / s)) + D * (k ^ 2 * kap ((r - s) / k) (r / s) / (2 * s ^ 3))

/-- **One pair**, exactly: `p = ⟪x, e⟫`. -/
theorem pair_exact {s r k p D : ℝ} (hs : 0 < s) (hr : 0 < r) (hk : 0 < k) (h : r ^ 2 = s ^ 2 + 2 * p + k ^ 2) :
    4 * (3 / r + (p + k ^ 2) / r ^ 3 - D / 4 / r) =
      12 / s - 8 * p / s ^ 3 - 2 * k ^ 2 / s ^ 3 + 6 * p ^ 2 / s ^ 5 - D / s + D * p / s ^ 3 - loss s r k D := by
  have a := lam_exact hs hr hk h
  have b := inv_exact hs hr hk h
  have d : 4 * (3 / r + (p + k ^ 2) / r ^ 3 - D / 4 / r) = 4 * (3 / r + (p + k ^ 2) / r ^ 3) - D * (1 / r) := by ring
  rw [d, a, b]
  unfold loss
  field_simp
  ring

/-- The case of equal displacements. -/
theorem loss_zero (s r D : ℝ) : loss s r 0 D = 0 := by simp [loss]
end CAP.Slab
