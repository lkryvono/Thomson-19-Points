module

public import CAP.Quartic.ChartKernel
public import CAP.Quartic.GlobSound
public import CAP.Slab.Align
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Coordinates in the frames of a chart

For a configuration `Y` the numbers `zt i a` are the coordinates of `Y i` in the frame of the point `i`. The inner products of `Y` are bilinear in them, and the coordinates of a unit
vector have norm one.
-/

@[expose] public section
namespace CAP.Quartic
open Finset CAP CAP.Slab.K CAP.Quartic.K
open CAP.Slab (V)
open scoped RealInnerProductSpace

/-- the frame -/
noncomputable def fr (D : Chart) (i a k : ℕ) : ℝ := (fm D i a k : ℝ) / nr D i
theorem ieq_iff {x y : ℤ} : ieq x y = true ↔ x = y := by
  unfold ieq; rw [beq_iff, ab_eq, is_eq]; omega
theorem fr_orth {D : Chart} (h : frmK D = true) {i : ℕ} (hi : i < 19) : 0 < (nr D i : ℝ) ∧ ∀ a < 3, ∀ b < 3, ∑ k ∈ range 3, fr D i a k * fr D i b k = if a = b then 1 else 0 := by
  obtain ⟨t1, t2⟩ := and_iff.mp (al_iff.mp h i hi)
  have n0 : 0 < (nr D i : ℝ) := by exact_mod_cast blt_iff.mp t1
  refine ⟨n0, fun a ha b hb => ?_⟩
  have t := ieq_iff.mp (al_iff.mp (al_iff.mp t2 a ha) b hb)
  rw [i3_eq, cond_beq] at t
  simp only [im_eq, of_eq] at t
  have t' : ∑ k ∈ range 3, (fm D i a k : ℝ) * fm D i b k = if a = b then (nr D i : ℝ) * nr D i else 0 := by
    have := congrArg (fun x : ℤ => (x : ℝ)) t
    push_cast at this
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    rw [this]; split_ifs
    · rw [show Nat.mul (nr D i) (nr D i) = nr D i * nr D i from rfl]; push_cast; rfl
    · push_cast; rfl
  unfold fr
  have e : ∀ k, (fm D i a k : ℝ) / nr D i * (fm D i b k / nr D i) = (fm D i a k : ℝ) * fm D i b k / (nr D i * nr D i) := fun k => by field_simp
  simp only [e]
  rw [← sum_div, t']
  split_ifs
  · exact div_self (by positivity)
  · exact zero_div _
/-- the columns are orthogonal as well -/
theorem fr_orth' {D : Chart} (h : frmK D = true) {i : ℕ} (hi : i < 19) (k l : Fin 3) : ∑ a ∈ range 3, fr D i a k * fr D i a l = if k = l then 1 else 0 := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := fun a k => fr D i a k
  have h1 : A * A.transpose = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    have := (fr_orth h hi).2 a a.isLt b b.isLt
    rw [sum_range] at this
    refine this.trans ?_
    simp only [Fin.ext_iff]
  have h2 := mul_eq_one_comm.mp h1
  have := congrFun (congrFun h2 k) l
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  rw [sum_range]; exact this

section
variable {D : Chart} {Y : ℕ → V}
/-- the coordinates in the frame -/
noncomputable def zt (D : Chart) (Y : ℕ → V) (i a : ℕ) : ℝ := ∑ k : Fin 3, fr D i a k * Y i k
theorem zt_back (h : frmK D = true) {i : ℕ} (hi : i < 19) (k : Fin 3) : Y i k = ∑ a ∈ range 3, zt D Y i a * fr D i a k := by
  unfold zt
  simp only [sum_mul]
  rw [sum_comm]
  have e : ∀ l : Fin 3, ∑ a ∈ range 3, fr D i a l * Y i l * fr D i a k = Y i l * if l = k then 1 else 0 := fun l => by
    rw [← fr_orth' h hi l k, mul_sum]; exact sum_congr rfl fun a _ => by ring
  simp only [e, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
theorem inner_three (x y : V) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]; ring
/-- the products of the rows of two frames -/
noncomputable def wf (D : Chart) (i j a b : ℕ) : ℝ := ∑ k ∈ range 3, fr D i a k * fr D j b k
theorem inner_zt (h : frmK D = true) {i j : ℕ} (hi : i < 19) (hj : j < 19) : ⟪Y i, Y j⟫ = ∑ a ∈ range 3, ∑ b ∈ range 3, zt D Y i a * zt D Y j b * wf D i j a b := by
  rw [inner_three, zt_back h hi 0, zt_back h hi 1, zt_back h hi 2, zt_back h hj 0, zt_back h hj 1, zt_back h hj 2]
  unfold wf
  simp only [sum_range_succ, range_zero, sum_empty, zero_add]
  simp only [show ((0 : Fin 3) : ℕ) = 0 from rfl, show ((1 : Fin 3) : ℕ) = 1 from rfl, show ((2 : Fin 3) : ℕ) = 2 from rfl]
  ring
theorem norm_zt (h : frmK D = true) {i : ℕ} (hi : i < 19) (hY : ‖Y i‖ = 1) : zt D Y i 0 ^ 2 + zt D Y i 1 ^ 2 + zt D Y i 2 ^ 2 = 1 := by
  have a : ⟪Y i, Y i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hY]; norm_num
  rw [inner_zt h hi hi] at a
  have w : ∀ a < 3, ∀ b < 3, wf D i i a b = if a = b then 1 else 0 := (fr_orth h hi).2
  simp only [sum_range_succ, range_zero, sum_empty, zero_add] at a
  rw [w 0 (by norm_num) 0 (by norm_num), w 0 (by norm_num) 1 (by norm_num), w 0 (by norm_num) 2 (by norm_num), w 1 (by norm_num) 0 (by norm_num), w 1 (by norm_num) 1 (by norm_num),
    w 1 (by norm_num) 2 (by norm_num), w 2 (by norm_num) 0 (by norm_num), w 2 (by norm_num) 1 (by norm_num), w 2 (by norm_num) 2 (by norm_num)] at a
  norm_num at a; linarith
/-- the symbols of all points: `1` and `4 u` -/
noncomputable def zg (D : Chart) (Y : ℕ → V) (a : ℕ) : ℝ := if a = 0 then 1 else 4 * zt D Y ((a - 1) / 2) ((a - 1) % 2)
/-- the symbols of a pair -/
noncomputable def zl (D : Chart) (Y : ℕ → V) (i j x : ℕ) : ℝ :=
  if x < 5 then zg D Y (gn i j x) else if x = 5 then 8 * (zt D Y i 2 - 1) else if x = 6 then 8 * (zt D Y j 2 - 1) else 8 * (‖Y i - Y j‖ - ds D i j / 2 ^ 40)
theorem zl_val (i j : ℕ) : zl D Y i j 0 = 1 ∧ zl D Y i j 1 = 4 * zt D Y i 0 ∧ zl D Y i j 2 = 4 * zt D Y i 1 ∧ zl D Y i j 3 = 4 * zt D Y j 0 ∧ zl D Y i j 4 = 4 * zt D Y j 1 ∧
    zl D Y i j 5 = 8 * (zt D Y i 2 - 1) ∧ zl D Y i j 6 = 8 * (zt D Y j 2 - 1) ∧ zl D Y i j 7 = 8 * (‖Y i - Y j‖ - ds D i j / 2 ^ 40) := by
  have g : ∀ a, a ≠ 0 → zg D Y a = 4 * zt D Y ((a - 1) / 2) ((a - 1) % 2) := fun a h => if_neg h
  refine ⟨rfl, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · show zg D Y (2 * i + 1) = _; rw [g _ (by omega), show (2 * i + 1 - 1) / 2 = i by omega, show (2 * i + 1 - 1) % 2 = 0 by omega]
  · show zg D Y (2 * i + 2) = _; rw [g _ (by omega), show (2 * i + 2 - 1) / 2 = i by omega, show (2 * i + 2 - 1) % 2 = 1 by omega]
  · show zg D Y (2 * j + 3 - 2) = _; rw [g _ (by omega), show (2 * j + 3 - 2 - 1) / 2 = j by omega, show (2 * j + 3 - 2 - 1) % 2 = 0 by omega]
  · show zg D Y (2 * j + 4 - 2) = _; rw [g _ (by omega), show (2 * j + 4 - 2 - 1) / 2 = j by omega, show (2 * j + 4 - 2 - 1) % 2 = 1 by omega]
end
end CAP.Quartic
