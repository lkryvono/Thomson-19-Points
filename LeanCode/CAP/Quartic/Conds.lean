module

public import CAP.Quartic.Frame

/-! # The conditions and relations of a pair, written out -/

@[expose] public section
namespace CAP.Quartic
open Finset CAP CAP.Slab.K CAP.Quartic.K

theorem cv_sum0 (D : Chart) (i j : ℕ) (z : ℕ → ℝ) : T2 8 (fun a b => (cv D i j 0 (min a b) (max a b) : ℝ)) z =
    (((of D.R : ℤ) : ℝ) * (z 0 * z 0) + ((of 0 : ℤ) : ℝ) * (z 0 * z 1) + ((of 0 : ℤ) : ℝ) * (z 0 * z 2) + ((of 0 : ℤ) : ℝ) * (z 0 * z 3) + ((of 0 : ℤ) : ℝ) * (z 0 * z 4) + ((of 0 : ℤ) : ℝ) * (z 0 * z 5) + ((of 0 : ℤ) : ℝ) * (z 0 * z 6) + ((of 0 : ℤ) : ℝ) * (z 0 * z 7)) +
    (((of 0 : ℤ) : ℝ) * (z 1 * z 0) + ((nn 1024 : ℤ) : ℝ) * (z 1 * z 1) + ((of 0 : ℤ) : ℝ) * (z 1 * z 2) + ((of 0 : ℤ) : ℝ) * (z 1 * z 3) + ((of 0 : ℤ) : ℝ) * (z 1 * z 4) + ((of 0 : ℤ) : ℝ) * (z 1 * z 5) + ((of 0 : ℤ) : ℝ) * (z 1 * z 6) + ((of 0 : ℤ) : ℝ) * (z 1 * z 7)) +
    (((of 0 : ℤ) : ℝ) * (z 2 * z 0) + ((of 0 : ℤ) : ℝ) * (z 2 * z 1) + ((nn 1024 : ℤ) : ℝ) * (z 2 * z 2) + ((of 0 : ℤ) : ℝ) * (z 2 * z 3) + ((of 0 : ℤ) : ℝ) * (z 2 * z 4) + ((of 0 : ℤ) : ℝ) * (z 2 * z 5) + ((of 0 : ℤ) : ℝ) * (z 2 * z 6) + ((of 0 : ℤ) : ℝ) * (z 2 * z 7)) +
    (((of 0 : ℤ) : ℝ) * (z 3 * z 0) + ((of 0 : ℤ) : ℝ) * (z 3 * z 1) + ((of 0 : ℤ) : ℝ) * (z 3 * z 2) + ((nn 1024 : ℤ) : ℝ) * (z 3 * z 3) + ((of 0 : ℤ) : ℝ) * (z 3 * z 4) + ((of 0 : ℤ) : ℝ) * (z 3 * z 5) + ((of 0 : ℤ) : ℝ) * (z 3 * z 6) + ((of 0 : ℤ) : ℝ) * (z 3 * z 7)) +
    (((of 0 : ℤ) : ℝ) * (z 4 * z 0) + ((of 0 : ℤ) : ℝ) * (z 4 * z 1) + ((of 0 : ℤ) : ℝ) * (z 4 * z 2) + ((of 0 : ℤ) : ℝ) * (z 4 * z 3) + ((nn 1024 : ℤ) : ℝ) * (z 4 * z 4) + ((of 0 : ℤ) : ℝ) * (z 4 * z 5) + ((of 0 : ℤ) : ℝ) * (z 4 * z 6) + ((of 0 : ℤ) : ℝ) * (z 4 * z 7)) +
    (((of 0 : ℤ) : ℝ) * (z 5 * z 0) + ((of 0 : ℤ) : ℝ) * (z 5 * z 1) + ((of 0 : ℤ) : ℝ) * (z 5 * z 2) + ((of 0 : ℤ) : ℝ) * (z 5 * z 3) + ((of 0 : ℤ) : ℝ) * (z 5 * z 4) + ((of 0 : ℤ) : ℝ) * (z 5 * z 5) + ((of 0 : ℤ) : ℝ) * (z 5 * z 6) + ((of 0 : ℤ) : ℝ) * (z 5 * z 7)) +
    (((of 0 : ℤ) : ℝ) * (z 6 * z 0) + ((of 0 : ℤ) : ℝ) * (z 6 * z 1) + ((of 0 : ℤ) : ℝ) * (z 6 * z 2) + ((of 0 : ℤ) : ℝ) * (z 6 * z 3) + ((of 0 : ℤ) : ℝ) * (z 6 * z 4) + ((of 0 : ℤ) : ℝ) * (z 6 * z 5) + ((of 0 : ℤ) : ℝ) * (z 6 * z 6) + ((of 0 : ℤ) : ℝ) * (z 6 * z 7)) +
    (((of 0 : ℤ) : ℝ) * (z 7 * z 0) + ((of 0 : ℤ) : ℝ) * (z 7 * z 1) + ((of 0 : ℤ) : ℝ) * (z 7 * z 2) + ((of 0 : ℤ) : ℝ) * (z 7 * z 3) + ((of 0 : ℤ) : ℝ) * (z 7 * z 4) + ((of 0 : ℤ) : ℝ) * (z 7 * z 5) + ((of 0 : ℤ) : ℝ) * (z 7 * z 6) + ((of 0 : ℤ) : ℝ) * (z 7 * z 7)) := by
  unfold T2; simp only [sum_range_succ, range_zero, sum_empty, zero_add]; rfl
theorem cv_sum1 (D : Chart) (i j : ℕ) (z : ℕ → ℝ) : T2 8 (fun a b => (cv D i j 1 (min a b) (max a b) : ℝ)) z =
    (((ng (im (lo D i j) (hi D i j)) : ℤ) : ℝ) * (z 0 * z 0) + ((of 0 : ℤ) : ℝ) * (z 0 * z 1) + ((of 0 : ℤ) : ℝ) * (z 0 * z 2) + ((of 0 : ℤ) : ℝ) * (z 0 * z 3) + ((of 0 : ℤ) : ℝ) * (z 0 * z 4) + ((of 0 : ℤ) : ℝ) * (z 0 * z 5) + ((of 0 : ℤ) : ℝ) * (z 0 * z 6) + ((im (of 512) (ia (lo D i j) (hi D i j)) : ℤ) : ℝ) * (z 0 * z 7)) +
    (((of 0 : ℤ) : ℝ) * (z 1 * z 0) + ((of 0 : ℤ) : ℝ) * (z 1 * z 1) + ((of 0 : ℤ) : ℝ) * (z 1 * z 2) + ((of 0 : ℤ) : ℝ) * (z 1 * z 3) + ((of 0 : ℤ) : ℝ) * (z 1 * z 4) + ((of 0 : ℤ) : ℝ) * (z 1 * z 5) + ((of 0 : ℤ) : ℝ) * (z 1 * z 6) + ((of 0 : ℤ) : ℝ) * (z 1 * z 7)) +
    (((of 0 : ℤ) : ℝ) * (z 2 * z 0) + ((of 0 : ℤ) : ℝ) * (z 2 * z 1) + ((of 0 : ℤ) : ℝ) * (z 2 * z 2) + ((of 0 : ℤ) : ℝ) * (z 2 * z 3) + ((of 0 : ℤ) : ℝ) * (z 2 * z 4) + ((of 0 : ℤ) : ℝ) * (z 2 * z 5) + ((of 0 : ℤ) : ℝ) * (z 2 * z 6) + ((of 0 : ℤ) : ℝ) * (z 2 * z 7)) +
    (((of 0 : ℤ) : ℝ) * (z 3 * z 0) + ((of 0 : ℤ) : ℝ) * (z 3 * z 1) + ((of 0 : ℤ) : ℝ) * (z 3 * z 2) + ((of 0 : ℤ) : ℝ) * (z 3 * z 3) + ((of 0 : ℤ) : ℝ) * (z 3 * z 4) + ((of 0 : ℤ) : ℝ) * (z 3 * z 5) + ((of 0 : ℤ) : ℝ) * (z 3 * z 6) + ((of 0 : ℤ) : ℝ) * (z 3 * z 7)) +
    (((of 0 : ℤ) : ℝ) * (z 4 * z 0) + ((of 0 : ℤ) : ℝ) * (z 4 * z 1) + ((of 0 : ℤ) : ℝ) * (z 4 * z 2) + ((of 0 : ℤ) : ℝ) * (z 4 * z 3) + ((of 0 : ℤ) : ℝ) * (z 4 * z 4) + ((of 0 : ℤ) : ℝ) * (z 4 * z 5) + ((of 0 : ℤ) : ℝ) * (z 4 * z 6) + ((of 0 : ℤ) : ℝ) * (z 4 * z 7)) +
    (((of 0 : ℤ) : ℝ) * (z 5 * z 0) + ((of 0 : ℤ) : ℝ) * (z 5 * z 1) + ((of 0 : ℤ) : ℝ) * (z 5 * z 2) + ((of 0 : ℤ) : ℝ) * (z 5 * z 3) + ((of 0 : ℤ) : ℝ) * (z 5 * z 4) + ((of 0 : ℤ) : ℝ) * (z 5 * z 5) + ((of 0 : ℤ) : ℝ) * (z 5 * z 6) + ((of 0 : ℤ) : ℝ) * (z 5 * z 7)) +
    (((of 0 : ℤ) : ℝ) * (z 6 * z 0) + ((of 0 : ℤ) : ℝ) * (z 6 * z 1) + ((of 0 : ℤ) : ℝ) * (z 6 * z 2) + ((of 0 : ℤ) : ℝ) * (z 6 * z 3) + ((of 0 : ℤ) : ℝ) * (z 6 * z 4) + ((of 0 : ℤ) : ℝ) * (z 6 * z 5) + ((of 0 : ℤ) : ℝ) * (z 6 * z 6) + ((of 0 : ℤ) : ℝ) * (z 6 * z 7)) +
    (((im (of 512) (ia (lo D i j) (hi D i j)) : ℤ) : ℝ) * (z 7 * z 0) + ((of 0 : ℤ) : ℝ) * (z 7 * z 1) + ((of 0 : ℤ) : ℝ) * (z 7 * z 2) + ((of 0 : ℤ) : ℝ) * (z 7 * z 3) + ((of 0 : ℤ) : ℝ) * (z 7 * z 4) + ((of 0 : ℤ) : ℝ) * (z 7 * z 5) + ((of 0 : ℤ) : ℝ) * (z 7 * z 6) + ((nn 1048576 : ℤ) : ℝ) * (z 7 * z 7)) := by
  unfold T2; simp only [sum_range_succ, range_zero, sum_empty, zero_add]; rfl
theorem cv_sum2 (D : Chart) (i j : ℕ) (z : ℕ → ℝ) : T2 8 (fun a b => (cv D i j 2 (min a b) (max a b) : ℝ)) z =
    (((of 0 : ℤ) : ℝ) * (z 0 * z 0) + ((of 0 : ℤ) : ℝ) * (z 0 * z 1) + ((of 0 : ℤ) : ℝ) * (z 0 * z 2) + ((of 0 : ℤ) : ℝ) * (z 0 * z 3) + ((of 0 : ℤ) : ℝ) * (z 0 * z 4) + ((of 4096 : ℤ) : ℝ) * (z 0 * z 5) + ((of 0 : ℤ) : ℝ) * (z 0 * z 6) + ((of 0 : ℤ) : ℝ) * (z 0 * z 7)) +
    (((of 0 : ℤ) : ℝ) * (z 1 * z 0) + ((of D.be : ℤ) : ℝ) * (z 1 * z 1) + ((of 0 : ℤ) : ℝ) * (z 1 * z 2) + ((of 0 : ℤ) : ℝ) * (z 1 * z 3) + ((of 0 : ℤ) : ℝ) * (z 1 * z 4) + ((of 0 : ℤ) : ℝ) * (z 1 * z 5) + ((of 0 : ℤ) : ℝ) * (z 1 * z 6) + ((of 0 : ℤ) : ℝ) * (z 1 * z 7)) +
    (((of 0 : ℤ) : ℝ) * (z 2 * z 0) + ((of 0 : ℤ) : ℝ) * (z 2 * z 1) + ((of D.be : ℤ) : ℝ) * (z 2 * z 2) + ((of 0 : ℤ) : ℝ) * (z 2 * z 3) + ((of 0 : ℤ) : ℝ) * (z 2 * z 4) + ((of 0 : ℤ) : ℝ) * (z 2 * z 5) + ((of 0 : ℤ) : ℝ) * (z 2 * z 6) + ((of 0 : ℤ) : ℝ) * (z 2 * z 7)) +
    (((of 0 : ℤ) : ℝ) * (z 3 * z 0) + ((of 0 : ℤ) : ℝ) * (z 3 * z 1) + ((of 0 : ℤ) : ℝ) * (z 3 * z 2) + ((of 0 : ℤ) : ℝ) * (z 3 * z 3) + ((of 0 : ℤ) : ℝ) * (z 3 * z 4) + ((of 0 : ℤ) : ℝ) * (z 3 * z 5) + ((of 0 : ℤ) : ℝ) * (z 3 * z 6) + ((of 0 : ℤ) : ℝ) * (z 3 * z 7)) +
    (((of 0 : ℤ) : ℝ) * (z 4 * z 0) + ((of 0 : ℤ) : ℝ) * (z 4 * z 1) + ((of 0 : ℤ) : ℝ) * (z 4 * z 2) + ((of 0 : ℤ) : ℝ) * (z 4 * z 3) + ((of 0 : ℤ) : ℝ) * (z 4 * z 4) + ((of 0 : ℤ) : ℝ) * (z 4 * z 5) + ((of 0 : ℤ) : ℝ) * (z 4 * z 6) + ((of 0 : ℤ) : ℝ) * (z 4 * z 7)) +
    (((of 4096 : ℤ) : ℝ) * (z 5 * z 0) + ((of 0 : ℤ) : ℝ) * (z 5 * z 1) + ((of 0 : ℤ) : ℝ) * (z 5 * z 2) + ((of 0 : ℤ) : ℝ) * (z 5 * z 3) + ((of 0 : ℤ) : ℝ) * (z 5 * z 4) + ((of 0 : ℤ) : ℝ) * (z 5 * z 5) + ((of 0 : ℤ) : ℝ) * (z 5 * z 6) + ((of 0 : ℤ) : ℝ) * (z 5 * z 7)) +
    (((of 0 : ℤ) : ℝ) * (z 6 * z 0) + ((of 0 : ℤ) : ℝ) * (z 6 * z 1) + ((of 0 : ℤ) : ℝ) * (z 6 * z 2) + ((of 0 : ℤ) : ℝ) * (z 6 * z 3) + ((of 0 : ℤ) : ℝ) * (z 6 * z 4) + ((of 0 : ℤ) : ℝ) * (z 6 * z 5) + ((of 0 : ℤ) : ℝ) * (z 6 * z 6) + ((of 0 : ℤ) : ℝ) * (z 6 * z 7)) +
    (((of 0 : ℤ) : ℝ) * (z 7 * z 0) + ((of 0 : ℤ) : ℝ) * (z 7 * z 1) + ((of 0 : ℤ) : ℝ) * (z 7 * z 2) + ((of 0 : ℤ) : ℝ) * (z 7 * z 3) + ((of 0 : ℤ) : ℝ) * (z 7 * z 4) + ((of 0 : ℤ) : ℝ) * (z 7 * z 5) + ((of 0 : ℤ) : ℝ) * (z 7 * z 6) + ((of 0 : ℤ) : ℝ) * (z 7 * z 7)) := by
  unfold T2; simp only [sum_range_succ, range_zero, sum_empty, zero_add]; rfl
theorem cv_sum3 (D : Chart) (i j : ℕ) (z : ℕ → ℝ) : T2 8 (fun a b => (cv D i j 3 (min a b) (max a b) : ℝ)) z =
    (((of 0 : ℤ) : ℝ) * (z 0 * z 0) + ((of 0 : ℤ) : ℝ) * (z 0 * z 1) + ((of 0 : ℤ) : ℝ) * (z 0 * z 2) + ((of 0 : ℤ) : ℝ) * (z 0 * z 3) + ((of 0 : ℤ) : ℝ) * (z 0 * z 4) + ((of 0 : ℤ) : ℝ) * (z 0 * z 5) + ((of 4096 : ℤ) : ℝ) * (z 0 * z 6) + ((of 0 : ℤ) : ℝ) * (z 0 * z 7)) +
    (((of 0 : ℤ) : ℝ) * (z 1 * z 0) + ((of 0 : ℤ) : ℝ) * (z 1 * z 1) + ((of 0 : ℤ) : ℝ) * (z 1 * z 2) + ((of 0 : ℤ) : ℝ) * (z 1 * z 3) + ((of 0 : ℤ) : ℝ) * (z 1 * z 4) + ((of 0 : ℤ) : ℝ) * (z 1 * z 5) + ((of 0 : ℤ) : ℝ) * (z 1 * z 6) + ((of 0 : ℤ) : ℝ) * (z 1 * z 7)) +
    (((of 0 : ℤ) : ℝ) * (z 2 * z 0) + ((of 0 : ℤ) : ℝ) * (z 2 * z 1) + ((of 0 : ℤ) : ℝ) * (z 2 * z 2) + ((of 0 : ℤ) : ℝ) * (z 2 * z 3) + ((of 0 : ℤ) : ℝ) * (z 2 * z 4) + ((of 0 : ℤ) : ℝ) * (z 2 * z 5) + ((of 0 : ℤ) : ℝ) * (z 2 * z 6) + ((of 0 : ℤ) : ℝ) * (z 2 * z 7)) +
    (((of 0 : ℤ) : ℝ) * (z 3 * z 0) + ((of 0 : ℤ) : ℝ) * (z 3 * z 1) + ((of 0 : ℤ) : ℝ) * (z 3 * z 2) + ((of D.be : ℤ) : ℝ) * (z 3 * z 3) + ((of 0 : ℤ) : ℝ) * (z 3 * z 4) + ((of 0 : ℤ) : ℝ) * (z 3 * z 5) + ((of 0 : ℤ) : ℝ) * (z 3 * z 6) + ((of 0 : ℤ) : ℝ) * (z 3 * z 7)) +
    (((of 0 : ℤ) : ℝ) * (z 4 * z 0) + ((of 0 : ℤ) : ℝ) * (z 4 * z 1) + ((of 0 : ℤ) : ℝ) * (z 4 * z 2) + ((of 0 : ℤ) : ℝ) * (z 4 * z 3) + ((of D.be : ℤ) : ℝ) * (z 4 * z 4) + ((of 0 : ℤ) : ℝ) * (z 4 * z 5) + ((of 0 : ℤ) : ℝ) * (z 4 * z 6) + ((of 0 : ℤ) : ℝ) * (z 4 * z 7)) +
    (((of 0 : ℤ) : ℝ) * (z 5 * z 0) + ((of 0 : ℤ) : ℝ) * (z 5 * z 1) + ((of 0 : ℤ) : ℝ) * (z 5 * z 2) + ((of 0 : ℤ) : ℝ) * (z 5 * z 3) + ((of 0 : ℤ) : ℝ) * (z 5 * z 4) + ((of 0 : ℤ) : ℝ) * (z 5 * z 5) + ((of 0 : ℤ) : ℝ) * (z 5 * z 6) + ((of 0 : ℤ) : ℝ) * (z 5 * z 7)) +
    (((of 4096 : ℤ) : ℝ) * (z 6 * z 0) + ((of 0 : ℤ) : ℝ) * (z 6 * z 1) + ((of 0 : ℤ) : ℝ) * (z 6 * z 2) + ((of 0 : ℤ) : ℝ) * (z 6 * z 3) + ((of 0 : ℤ) : ℝ) * (z 6 * z 4) + ((of 0 : ℤ) : ℝ) * (z 6 * z 5) + ((of 0 : ℤ) : ℝ) * (z 6 * z 6) + ((of 0 : ℤ) : ℝ) * (z 6 * z 7)) +
    (((of 0 : ℤ) : ℝ) * (z 7 * z 0) + ((of 0 : ℤ) : ℝ) * (z 7 * z 1) + ((of 0 : ℤ) : ℝ) * (z 7 * z 2) + ((of 0 : ℤ) : ℝ) * (z 7 * z 3) + ((of 0 : ℤ) : ℝ) * (z 7 * z 4) + ((of 0 : ℤ) : ℝ) * (z 7 * z 5) + ((of 0 : ℤ) : ℝ) * (z 7 * z 6) + ((of 0 : ℤ) : ℝ) * (z 7 * z 7)) := by
  unfold T2; simp only [sum_range_succ, range_zero, sum_empty, zero_add]; rfl
theorem cv_sum4 (D : Chart) (i j : ℕ) (z : ℕ → ℝ) : T2 8 (fun a b => (cv D i j 4 (min a b) (max a b) : ℝ)) z =
    (((of 0 : ℤ) : ℝ) * (z 0 * z 0) + ((of 0 : ℤ) : ℝ) * (z 0 * z 1) + ((of 0 : ℤ) : ℝ) * (z 0 * z 2) + ((of 0 : ℤ) : ℝ) * (z 0 * z 3) + ((of 0 : ℤ) : ℝ) * (z 0 * z 4) + ((of 8 : ℤ) : ℝ) * (z 0 * z 5) + ((of 0 : ℤ) : ℝ) * (z 0 * z 6) + ((of 0 : ℤ) : ℝ) * (z 0 * z 7)) +
    (((of 0 : ℤ) : ℝ) * (z 1 * z 0) + ((of 4 : ℤ) : ℝ) * (z 1 * z 1) + ((of 0 : ℤ) : ℝ) * (z 1 * z 2) + ((of 0 : ℤ) : ℝ) * (z 1 * z 3) + ((of 0 : ℤ) : ℝ) * (z 1 * z 4) + ((of 0 : ℤ) : ℝ) * (z 1 * z 5) + ((of 0 : ℤ) : ℝ) * (z 1 * z 6) + ((of 0 : ℤ) : ℝ) * (z 1 * z 7)) +
    (((of 0 : ℤ) : ℝ) * (z 2 * z 0) + ((of 0 : ℤ) : ℝ) * (z 2 * z 1) + ((of 4 : ℤ) : ℝ) * (z 2 * z 2) + ((of 0 : ℤ) : ℝ) * (z 2 * z 3) + ((of 0 : ℤ) : ℝ) * (z 2 * z 4) + ((of 0 : ℤ) : ℝ) * (z 2 * z 5) + ((of 0 : ℤ) : ℝ) * (z 2 * z 6) + ((of 0 : ℤ) : ℝ) * (z 2 * z 7)) +
    (((of 0 : ℤ) : ℝ) * (z 3 * z 0) + ((of 0 : ℤ) : ℝ) * (z 3 * z 1) + ((of 0 : ℤ) : ℝ) * (z 3 * z 2) + ((of 0 : ℤ) : ℝ) * (z 3 * z 3) + ((of 0 : ℤ) : ℝ) * (z 3 * z 4) + ((of 0 : ℤ) : ℝ) * (z 3 * z 5) + ((of 0 : ℤ) : ℝ) * (z 3 * z 6) + ((of 0 : ℤ) : ℝ) * (z 3 * z 7)) +
    (((of 0 : ℤ) : ℝ) * (z 4 * z 0) + ((of 0 : ℤ) : ℝ) * (z 4 * z 1) + ((of 0 : ℤ) : ℝ) * (z 4 * z 2) + ((of 0 : ℤ) : ℝ) * (z 4 * z 3) + ((of 0 : ℤ) : ℝ) * (z 4 * z 4) + ((of 0 : ℤ) : ℝ) * (z 4 * z 5) + ((of 0 : ℤ) : ℝ) * (z 4 * z 6) + ((of 0 : ℤ) : ℝ) * (z 4 * z 7)) +
    (((of 8 : ℤ) : ℝ) * (z 5 * z 0) + ((of 0 : ℤ) : ℝ) * (z 5 * z 1) + ((of 0 : ℤ) : ℝ) * (z 5 * z 2) + ((of 0 : ℤ) : ℝ) * (z 5 * z 3) + ((of 0 : ℤ) : ℝ) * (z 5 * z 4) + ((of 1 : ℤ) : ℝ) * (z 5 * z 5) + ((of 0 : ℤ) : ℝ) * (z 5 * z 6) + ((of 0 : ℤ) : ℝ) * (z 5 * z 7)) +
    (((of 0 : ℤ) : ℝ) * (z 6 * z 0) + ((of 0 : ℤ) : ℝ) * (z 6 * z 1) + ((of 0 : ℤ) : ℝ) * (z 6 * z 2) + ((of 0 : ℤ) : ℝ) * (z 6 * z 3) + ((of 0 : ℤ) : ℝ) * (z 6 * z 4) + ((of 0 : ℤ) : ℝ) * (z 6 * z 5) + ((of 0 : ℤ) : ℝ) * (z 6 * z 6) + ((of 0 : ℤ) : ℝ) * (z 6 * z 7)) +
    (((of 0 : ℤ) : ℝ) * (z 7 * z 0) + ((of 0 : ℤ) : ℝ) * (z 7 * z 1) + ((of 0 : ℤ) : ℝ) * (z 7 * z 2) + ((of 0 : ℤ) : ℝ) * (z 7 * z 3) + ((of 0 : ℤ) : ℝ) * (z 7 * z 4) + ((of 0 : ℤ) : ℝ) * (z 7 * z 5) + ((of 0 : ℤ) : ℝ) * (z 7 * z 6) + ((of 0 : ℤ) : ℝ) * (z 7 * z 7)) := by
  unfold T2; simp only [sum_range_succ, range_zero, sum_empty, zero_add]; rfl
theorem cv_sum5 (D : Chart) (i j : ℕ) (z : ℕ → ℝ) : T2 8 (fun a b => (cv D i j 5 (min a b) (max a b) : ℝ)) z =
    (((of 0 : ℤ) : ℝ) * (z 0 * z 0) + ((of 0 : ℤ) : ℝ) * (z 0 * z 1) + ((of 0 : ℤ) : ℝ) * (z 0 * z 2) + ((of 0 : ℤ) : ℝ) * (z 0 * z 3) + ((of 0 : ℤ) : ℝ) * (z 0 * z 4) + ((of 0 : ℤ) : ℝ) * (z 0 * z 5) + ((of 8 : ℤ) : ℝ) * (z 0 * z 6) + ((of 0 : ℤ) : ℝ) * (z 0 * z 7)) +
    (((of 0 : ℤ) : ℝ) * (z 1 * z 0) + ((of 0 : ℤ) : ℝ) * (z 1 * z 1) + ((of 0 : ℤ) : ℝ) * (z 1 * z 2) + ((of 0 : ℤ) : ℝ) * (z 1 * z 3) + ((of 0 : ℤ) : ℝ) * (z 1 * z 4) + ((of 0 : ℤ) : ℝ) * (z 1 * z 5) + ((of 0 : ℤ) : ℝ) * (z 1 * z 6) + ((of 0 : ℤ) : ℝ) * (z 1 * z 7)) +
    (((of 0 : ℤ) : ℝ) * (z 2 * z 0) + ((of 0 : ℤ) : ℝ) * (z 2 * z 1) + ((of 0 : ℤ) : ℝ) * (z 2 * z 2) + ((of 0 : ℤ) : ℝ) * (z 2 * z 3) + ((of 0 : ℤ) : ℝ) * (z 2 * z 4) + ((of 0 : ℤ) : ℝ) * (z 2 * z 5) + ((of 0 : ℤ) : ℝ) * (z 2 * z 6) + ((of 0 : ℤ) : ℝ) * (z 2 * z 7)) +
    (((of 0 : ℤ) : ℝ) * (z 3 * z 0) + ((of 0 : ℤ) : ℝ) * (z 3 * z 1) + ((of 0 : ℤ) : ℝ) * (z 3 * z 2) + ((of 4 : ℤ) : ℝ) * (z 3 * z 3) + ((of 0 : ℤ) : ℝ) * (z 3 * z 4) + ((of 0 : ℤ) : ℝ) * (z 3 * z 5) + ((of 0 : ℤ) : ℝ) * (z 3 * z 6) + ((of 0 : ℤ) : ℝ) * (z 3 * z 7)) +
    (((of 0 : ℤ) : ℝ) * (z 4 * z 0) + ((of 0 : ℤ) : ℝ) * (z 4 * z 1) + ((of 0 : ℤ) : ℝ) * (z 4 * z 2) + ((of 0 : ℤ) : ℝ) * (z 4 * z 3) + ((of 4 : ℤ) : ℝ) * (z 4 * z 4) + ((of 0 : ℤ) : ℝ) * (z 4 * z 5) + ((of 0 : ℤ) : ℝ) * (z 4 * z 6) + ((of 0 : ℤ) : ℝ) * (z 4 * z 7)) +
    (((of 0 : ℤ) : ℝ) * (z 5 * z 0) + ((of 0 : ℤ) : ℝ) * (z 5 * z 1) + ((of 0 : ℤ) : ℝ) * (z 5 * z 2) + ((of 0 : ℤ) : ℝ) * (z 5 * z 3) + ((of 0 : ℤ) : ℝ) * (z 5 * z 4) + ((of 0 : ℤ) : ℝ) * (z 5 * z 5) + ((of 0 : ℤ) : ℝ) * (z 5 * z 6) + ((of 0 : ℤ) : ℝ) * (z 5 * z 7)) +
    (((of 8 : ℤ) : ℝ) * (z 6 * z 0) + ((of 0 : ℤ) : ℝ) * (z 6 * z 1) + ((of 0 : ℤ) : ℝ) * (z 6 * z 2) + ((of 0 : ℤ) : ℝ) * (z 6 * z 3) + ((of 0 : ℤ) : ℝ) * (z 6 * z 4) + ((of 0 : ℤ) : ℝ) * (z 6 * z 5) + ((of 1 : ℤ) : ℝ) * (z 6 * z 6) + ((of 0 : ℤ) : ℝ) * (z 6 * z 7)) +
    (((of 0 : ℤ) : ℝ) * (z 7 * z 0) + ((of 0 : ℤ) : ℝ) * (z 7 * z 1) + ((of 0 : ℤ) : ℝ) * (z 7 * z 2) + ((of 0 : ℤ) : ℝ) * (z 7 * z 3) + ((of 0 : ℤ) : ℝ) * (z 7 * z 4) + ((of 0 : ℤ) : ℝ) * (z 7 * z 5) + ((of 0 : ℤ) : ℝ) * (z 7 * z 6) + ((of 0 : ℤ) : ℝ) * (z 7 * z 7)) := by
  unfold T2; simp only [sum_range_succ, range_zero, sum_empty, zero_add]; rfl
theorem cv_sum6 (D : Chart) (i j : ℕ) (z : ℕ → ℝ) : T2 8 (fun a b => (cv D i j 6 (min a b) (max a b) : ℝ)) z =
    (((ia (is (dv (of (Nat.mul 64 (Nat.mul (ds D i j) (ds D i j)))) p40) (of 140737488355328)) (wr D i j 128 2 2) : ℤ) : ℝ) * (z 0 * z 0) + ((wr D i j 16 0 2 : ℤ) : ℝ) * (z 0 * z 1) + ((wr D i j 16 1 2 : ℤ) : ℝ) * (z 0 * z 2) + ((wr D i j 16 2 0 : ℤ) : ℝ) * (z 0 * z 3) + ((wr D i j 16 2 1 : ℤ) : ℝ) * (z 0 * z 4) + ((wr D i j 8 2 2 : ℤ) : ℝ) * (z 0 * z 5) + ((wr D i j 8 2 2 : ℤ) : ℝ) * (z 0 * z 6) + ((of (Nat.mul 8 (ds D i j)) : ℤ) : ℝ) * (z 0 * z 7)) +
    (((wr D i j 16 0 2 : ℤ) : ℝ) * (z 1 * z 0) + ((of 0 : ℤ) : ℝ) * (z 1 * z 1) + ((of 0 : ℤ) : ℝ) * (z 1 * z 2) + ((wr D i j 4 0 0 : ℤ) : ℝ) * (z 1 * z 3) + ((wr D i j 4 0 1 : ℤ) : ℝ) * (z 1 * z 4) + ((of 0 : ℤ) : ℝ) * (z 1 * z 5) + ((wr D i j 2 0 2 : ℤ) : ℝ) * (z 1 * z 6) + ((of 0 : ℤ) : ℝ) * (z 1 * z 7)) +
    (((wr D i j 16 1 2 : ℤ) : ℝ) * (z 2 * z 0) + ((of 0 : ℤ) : ℝ) * (z 2 * z 1) + ((of 0 : ℤ) : ℝ) * (z 2 * z 2) + ((wr D i j 4 1 0 : ℤ) : ℝ) * (z 2 * z 3) + ((wr D i j 4 1 1 : ℤ) : ℝ) * (z 2 * z 4) + ((of 0 : ℤ) : ℝ) * (z 2 * z 5) + ((wr D i j 2 1 2 : ℤ) : ℝ) * (z 2 * z 6) + ((of 0 : ℤ) : ℝ) * (z 2 * z 7)) +
    (((wr D i j 16 2 0 : ℤ) : ℝ) * (z 3 * z 0) + ((wr D i j 4 0 0 : ℤ) : ℝ) * (z 3 * z 1) + ((wr D i j 4 1 0 : ℤ) : ℝ) * (z 3 * z 2) + ((of 0 : ℤ) : ℝ) * (z 3 * z 3) + ((of 0 : ℤ) : ℝ) * (z 3 * z 4) + ((wr D i j 2 2 0 : ℤ) : ℝ) * (z 3 * z 5) + ((of 0 : ℤ) : ℝ) * (z 3 * z 6) + ((of 0 : ℤ) : ℝ) * (z 3 * z 7)) +
    (((wr D i j 16 2 1 : ℤ) : ℝ) * (z 4 * z 0) + ((wr D i j 4 0 1 : ℤ) : ℝ) * (z 4 * z 1) + ((wr D i j 4 1 1 : ℤ) : ℝ) * (z 4 * z 2) + ((of 0 : ℤ) : ℝ) * (z 4 * z 3) + ((of 0 : ℤ) : ℝ) * (z 4 * z 4) + ((wr D i j 2 2 1 : ℤ) : ℝ) * (z 4 * z 5) + ((of 0 : ℤ) : ℝ) * (z 4 * z 6) + ((of 0 : ℤ) : ℝ) * (z 4 * z 7)) +
    (((wr D i j 8 2 2 : ℤ) : ℝ) * (z 5 * z 0) + ((of 0 : ℤ) : ℝ) * (z 5 * z 1) + ((of 0 : ℤ) : ℝ) * (z 5 * z 2) + ((wr D i j 2 2 0 : ℤ) : ℝ) * (z 5 * z 3) + ((wr D i j 2 2 1 : ℤ) : ℝ) * (z 5 * z 4) + ((of 0 : ℤ) : ℝ) * (z 5 * z 5) + ((wr D i j 1 2 2 : ℤ) : ℝ) * (z 5 * z 6) + ((of 0 : ℤ) : ℝ) * (z 5 * z 7)) +
    (((wr D i j 8 2 2 : ℤ) : ℝ) * (z 6 * z 0) + ((wr D i j 2 0 2 : ℤ) : ℝ) * (z 6 * z 1) + ((wr D i j 2 1 2 : ℤ) : ℝ) * (z 6 * z 2) + ((of 0 : ℤ) : ℝ) * (z 6 * z 3) + ((of 0 : ℤ) : ℝ) * (z 6 * z 4) + ((wr D i j 1 2 2 : ℤ) : ℝ) * (z 6 * z 5) + ((of 0 : ℤ) : ℝ) * (z 6 * z 6) + ((of 0 : ℤ) : ℝ) * (z 6 * z 7)) +
    (((of (Nat.mul 8 (ds D i j)) : ℤ) : ℝ) * (z 7 * z 0) + ((of 0 : ℤ) : ℝ) * (z 7 * z 1) + ((of 0 : ℤ) : ℝ) * (z 7 * z 2) + ((of 0 : ℤ) : ℝ) * (z 7 * z 3) + ((of 0 : ℤ) : ℝ) * (z 7 * z 4) + ((of 0 : ℤ) : ℝ) * (z 7 * z 5) + ((of 0 : ℤ) : ℝ) * (z 7 * z 6) + ((of p40 : ℤ) : ℝ) * (z 7 * z 7)) := by
  unfold T2; simp only [sum_range_succ, range_zero, sum_empty, zero_add]; rfl

/-- a quadratic form with small coefficients is small -/
theorem T2_abs {n : ℕ} {A : ℕ → ℕ → ℝ} {m : ℝ} (h : ∀ a < n, ∀ b < n, |A a b| ≤ m) (z : ℕ → ℝ) : |T2 n A z| ≤ m * (∑ a ∈ range n, |z a|) ^ 2 := by
  have e : m * (∑ a ∈ range n, |z a|) ^ 2 = ∑ a ∈ range n, ∑ b ∈ range n, m * (|z a| * |z b|) := by
    rw [sq, sum_mul_sum, mul_sum]; exact sum_congr rfl fun a _ => mul_sum _ _ _
  rw [e]; unfold T2
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a ha => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b hb => ?_))
  rw [abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (h a (mem_range.mp ha) b (mem_range.mp hb)) (by positivity)
theorem T2_congr {n : ℕ} {A B : ℕ → ℕ → ℝ} (h : ∀ a < n, ∀ b < n, A a b = B a b) (z : ℕ → ℝ) : T2 n A z = T2 n B z := by
  unfold T2; exact sum_congr rfl fun a ha => sum_congr rfl fun b hb => by rw [h a (mem_range.mp ha) b (mem_range.mp hb)]
theorem T2_sub (n : ℕ) (A B : ℕ → ℕ → ℝ) (z : ℕ → ℝ) : T2 n A z - T2 n B z = T2 n (fun a b => A a b - B a b) z := by
  unfold T2; simp only [sub_mul, sum_sub_distrib]
theorem T2_smul (n : ℕ) (x : ℝ) (A : ℕ → ℕ → ℝ) (z : ℕ → ℝ) : T2 n (fun a b => x * A a b) z = x * T2 n A z := by
  unfold T2; simp only [mul_sum, mul_assoc]
/-- division with rounding towards zero -/
theorem dv_err (x : ℤ) {m : ℕ} (hm : 0 < m) : |(dv x m : ℝ) - (x : ℝ) / m| ≤ 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have nat : ∀ n : ℕ, |((n / m : ℕ) : ℝ) - (n : ℝ) / m| ≤ 1 := fun n => by
    have h1 := Nat.div_mul_le_self n m
    have h2 := Nat.lt_div_mul_add (a := n) hm
    have h1 : ((n / m : ℕ) : ℝ) * m ≤ n := by exact_mod_cast h1
    have h2 : (n : ℝ) < ((n / m : ℕ) : ℝ) * m + m := by exact_mod_cast h2
    rw [abs_le]
    constructor
    · have : (n : ℝ) / m ≤ ((n / m : ℕ) : ℝ) + 1 := by rw [div_le_iff₀ hm']; linarith
      linarith
    · have : ((n / m : ℕ) : ℝ) ≤ (n : ℝ) / m := by rw [le_div_iff₀ hm']; exact h1
      linarith
  cases x with
  | ofNat n => exact nat n
  | negSucc n =>
    show |((nn (Nat.div (Nat.succ n) m) : ℤ) : ℝ) - ((Int.negSucc n : ℤ) : ℝ) / m| ≤ 1
    have a := nat (n + 1)
    have e : ((nn (Nat.div (Nat.succ n) m) : ℤ) : ℝ) = -(((n + 1) / m : ℕ) : ℝ) := by rw [nn_eq]; push_cast; rfl
    have e2 : ((Int.negSucc n : ℤ) : ℝ) = -((n + 1 : ℕ) : ℝ) := by rw [Int.negSucc_eq]; push_cast; ring
    rw [e, e2, show -(((n + 1) / m : ℕ) : ℝ) - -((n + 1 : ℕ) : ℝ) / m = -((((n + 1) / m : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) / m) by ring, abs_neg]
    exact a
end CAP.Quartic
