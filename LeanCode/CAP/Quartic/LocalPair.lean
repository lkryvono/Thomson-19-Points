module

public import CAP.Quartic.CoreKernel
public import CAP.Quartic.VecPairSound
public import CAP.Quartic.Conds
public import Mathlib.Tactic.FieldSimp

/-!
# A pair of points in a chart

`InChart D Y`: the configuration `Y` is aligned with the centre of the chart `D`, close to it, and its inner products are in the ranges of the chart. `pair_bound`: the polynomial of a pair lies below
three times the energy of the pair, up to a small error.
-/

@[expose] public section
namespace CAP.Quartic.V
open Finset CAP CAP.Slab.K CAP.Quartic.K CAP.Quartic
open CAP.Slab (V)
open scoped RealInnerProductSpace

/-- the centre of the chart -/
noncomputable def ctr (D : Chart) (i k : ℕ) : ℝ := fr D i 2 k
/-- the square of the radius -/
noncomputable def r2 (D : Chart) : ℝ := (D.R : ℝ) / 16384
structure InChart (D : Chart) (Y : ℕ → V) : Prop where
  unit : ∀ i < 19, ‖Y i‖ = 1
  size : ∑ i ∈ range 19, 2 * (1 - zt D Y i 2) ≤ r2 D
  al : ∀ k l : Fin 3, ∑ i ∈ range 19, Y i k * ctr D i l = ∑ i ∈ range 19, Y i l * ctr D i k
  rg : ∀ i j, i < j → j < 19 → (tl D i j : ℝ) / 16384 ≤ ⟪Y i, Y j⟫ ∧ ⟪Y i, Y j⟫ ≤ (th D i j : ℝ) / 16384
/-- the numbers of the chart fit together -/
structure ChOk (D : Chart) : Prop where
  fr : frmK D = true
  be : (1 : ℝ) ≤ (D.be : ℝ) / 4096 * (2 - r2 D / 2)
  r1 : r2 D ≤ 1

section
variable {D : Chart} {Y : ℕ → V}
theorem zt_le_one (hD : ChOk D) (h : InChart D Y) {i : ℕ} (hi : i < 19) : zt D Y i 2 ≤ 1 := by
  have := norm_zt hD.fr hi (h.unit i hi)
  nlinarith [sq_nonneg (zt D Y i 0), sq_nonneg (zt D Y i 1), sq_nonneg (zt D Y i 2 - 1)]
/-- a point is close to the centre -/
theorem one_size (hD : ChOk D) (h : InChart D Y) {i : ℕ} (hi : i < 19) : 2 * (1 - zt D Y i 2) ≤ r2 D :=
  (single_le_sum (f := fun i => 2 * (1 - zt D Y i 2)) (fun j hj => by have := zt_le_one hD h (mem_range.mp hj); linarith) (mem_range.mpr hi)).trans h.size
theorem u_le (hD : ChOk D) (h : InChart D Y) {i : ℕ} (hi : i < 19) : zt D Y i 0 ^ 2 + zt D Y i 1 ^ 2 ≤ 2 * (1 - zt D Y i 2) := by
  have := norm_zt hD.fr hi (h.unit i hi); nlinarith [sq_nonneg (1 - zt D Y i 2)]
/-- **The size of the tangential coordinates.** -/
theorem u_sum (hD : ChOk D) (h : InChart D Y) : ∑ i ∈ range 19, (zt D Y i 0 ^ 2 + zt D Y i 1 ^ 2) ≤ r2 D := (sum_le_sum fun i hi => u_le hD h (mem_range.mp hi)).trans h.size
theorem u_two (hD : ChOk D) (h : InChart D Y) {i j : ℕ} (hij : i < j) (hj : j < 19) : zt D Y i 0 ^ 2 + zt D Y i 1 ^ 2 + (zt D Y j 0 ^ 2 + zt D Y j 1 ^ 2) ≤ r2 D := by
  have := sum_le_sum_of_subset_of_nonneg (s := {i, j}) (t := range 19) (f := fun i => zt D Y i 0 ^ 2 + zt D Y i 1 ^ 2) (fun x hx => by
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_range.mpr (hij.trans hj)
    · rw [mem_singleton.mp hx]; exact mem_range.mpr hj) fun _ _ _ => by positivity
  rw [sum_pair hij.ne] at this
  exact this.trans (u_sum hD h)
/-- **The heights.** -/
theorem height (hD : ChOk D) (h : InChart D Y) {i : ℕ} (hi : i < 19) : 0 ≤ zt D Y i 2 - 1 + (D.be : ℝ) / 4096 * (zt D Y i 0 ^ 2 + zt D Y i 1 ^ 2) := by
  have a := norm_zt hD.fr hi (h.unit i hi)
  have b := one_size hD h hi
  have c := zt_le_one hD h hi
  have e : zt D Y i 0 ^ 2 + zt D Y i 1 ^ 2 = (1 - zt D Y i 2) * (1 + zt D Y i 2) := by linarith [show (1 - zt D Y i 2) * (1 + zt D Y i 2) = 1 - zt D Y i 2 ^ 2 by ring]
  have p : (0 : ℝ) ≤ (D.be : ℝ) / 4096 := by positivity
  have d : (2 : ℝ) - r2 D / 2 ≤ 1 + zt D Y i 2 := by linarith
  have f : 1 ≤ (D.be : ℝ) / 4096 * (1 + zt D Y i 2) := hD.be.trans (mul_le_mul_of_nonneg_left d p)
  rw [e]
  have := mul_le_mul_of_nonneg_left f (sub_nonneg.mpr c)
  nlinarith

/-! ### The distance -/
theorem rm_eq (i j : ℕ) (x : ℤ) : (rmN D i j x : ℝ) / 2 ^ 40 = (ds D i j : ℝ) / 2 ^ 40 + (x : ℝ) / 8192 := by
  unfold rmN; rw [ia_eq, im_eq, of_eq, of_eq]; push_cast; ring
theorem ps_iff {x : ℤ} : K.ps x = true ↔ 0 ≤ x := by
  cases x with
  | ofNat n => exact ⟨fun _ => Int.natCast_nonneg n, fun _ => rfl⟩
  | negSucc n => exact ⟨fun h => absurd h Bool.false_ne_true, fun h => absurd h (by omega)⟩
theorem le_of_sq {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := by
  by_contra c
  have c := not_le.mp c
  nlinarith
/-- **The range of the distance.** -/
theorem dist_range {i j : ℕ} (hij : i < j) (hj : j < 19) (h : InChart D Y) (t : lmK D i j = true) :
    (ds D i j : ℝ) / 2 ^ 40 + (lo D i j : ℝ) / 8192 ≤ ‖Y i - Y j‖ ∧ ‖Y i - Y j‖ ≤ (ds D i j : ℝ) / 2 ^ 40 + (hi D i j : ℝ) / 8192 ∧ 0 ≤ (ds D i j : ℝ) / 2 ^ 40 + (hi D i j : ℝ) / 8192 := by
  obtain ⟨t1, t2⟩ := and_iff.mp t
  obtain ⟨a1, a2⟩ := and_iff.mp t1
  obtain ⟨b1, b2⟩ := and_iff.mp t2
  have a1 := ps_iff.mp a1
  have b1 := ps_iff.mp b1
  have a2 := ps_iff.mp a2
  have b2 := ps_iff.mp b2
  rw [is_eq, im_eq, im_eq, is_eq, of_eq, of_eq] at a2 b2
  have d2 : ‖Y i - Y j‖ ^ 2 = 2 - 2 * ⟪Y i, Y j⟫ := by rw [norm_sub_sq_real, h.unit i (hij.trans hj), h.unit j hj]; ring
  obtain ⟨g1, g2⟩ := h.rg i j hij hj
  rw [← rm_eq, ← rm_eq]
  have p : (0 : ℝ) < 2 ^ 40 := by positivity
  have a1' : (0 : ℝ) ≤ (rmN D i j (lo D i j) : ℝ) / 2 ^ 40 := div_nonneg (by exact_mod_cast a1) p.le
  have b1' : (0 : ℝ) ≤ (rmN D i j (hi D i j) : ℝ) / 2 ^ 40 := div_nonneg (by exact_mod_cast b1) p.le
  have a2' : ((rmN D i j (lo D i j) : ℝ)) * rmN D i j (lo D i j) ≤ 147573952589676412928 * (16384 - th D i j) := by
    have : ((rmN D i j (lo D i j) * rmN D i j (lo D i j) : ℤ) : ℝ) ≤ ((((147573952589676412928 : ℕ) : ℤ) * (((16384 : ℕ) : ℤ) - th D i j) : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mp a2
    push_cast at this; exact this
  have b2' : 147573952589676412928 * (16384 - tl D i j) ≤ ((rmN D i j (hi D i j) : ℝ)) * rmN D i j (hi D i j) := by
    have : ((((147573952589676412928 : ℕ) : ℤ) * (((16384 : ℕ) : ℤ) - tl D i j) : ℤ) : ℝ) ≤ ((rmN D i j (hi D i j) * rmN D i j (hi D i j) : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mp b2
    push_cast at this; exact this
  refine ⟨?_, ?_, b1'⟩
  · refine le_of_sq ?_ (norm_nonneg _)
    rw [d2, div_pow, div_le_iff₀ (by positivity)]
    have : (2 - 2 * ⟪Y i, Y j⟫) * (2 ^ 40) ^ 2 ≥ (2 - 2 * ((th D i j : ℝ) / 16384)) * (2 ^ 40) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    norm_num at this ⊢; nlinarith
  · refine le_of_sq ?_ b1'
    rw [d2, div_pow, le_div_iff₀ (by positivity)]
    have : (2 - 2 * ⟪Y i, Y j⟫) * (2 ^ 40) ^ 2 ≤ (2 - 2 * ((tl D i j : ℝ) / 16384)) * (2 ^ 40) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    norm_num at this ⊢; nlinarith

/-- a rounded quotient -/
theorem quot_near {Q : ℤ} {a : ℤ} {m : ℕ} (hm : 0 < m) (h : ab (is (im Q (of m)) a) ≤ m) : |(Q : ℝ) - (a : ℝ) / m| ≤ 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [ab_eq, is_eq, im_eq, of_eq] at h
  have h : |Q * m - a| ≤ (m : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast h
  have h : |(Q : ℝ) * m - a| ≤ m := by exact_mod_cast h
  have e : (Q : ℝ) - (a : ℝ) / m = ((Q : ℝ) * m - a) / m := by field_simp
  rw [e, abs_div, abs_of_pos hm', div_le_one hm']; exact h
theorem qcT_near {Q M b e k : ℕ} {A : ℤ} (hm : 0 < b * M) (t : qcT Q M b e k A = true) : |(rd 48 off Q k : ℝ) - 3 * 2 ^ e * (A : ℝ) / (b * M)| ≤ 1 := by
  have := quot_near (Q := rd 48 off Q k) (a := im (of (Nat.mul 3 (Nat.pow 2 e))) A) hm (ble_iff.mp t)
  rw [im_eq, of_eq, show Nat.mul 3 (Nat.pow 2 e) = 3 * 2 ^ e from rfl] at this
  push_cast at this; exact this
/-- the inequality for real numbers: `x` the distance of the centre, `p`, `q` the contacts, `y` the largest distance -/
theorem quartic_real {x p q y r z Q0 Q1 Q2 Q3 Q4 : ℝ} (hp : 0 < p) (hq : 0 < q) (hy : 0 < y) (hr : 0 < r) (ry : r ≤ y) (hz : z = 8 * (r - x))
    (k0 : |Q0 - 3 * 2 ^ 40 * (2 * ((p + q) * (p * q)) * y + p * q * (p * q) + (2 * (p + q) * y + ((p + q) * (p + q) + 2 * (p * q))) * x ^ 2 + x ^ 4 -
      ((((p + q) * (p + q) + 2 * (p * q)) * y + 2 * ((p + q) * (p * q))) * x + (y + 2 * (p + q)) * x ^ 3)) / (p * q * (p * q) * y)| ≤ 1)
    (k1 : |Q1 - 3 * 2 ^ 40 * (2 * ((2 * (p + q) * y + ((p + q) * (p + q) + 2 * (p * q))) * x) + 4 * x ^ 3 -
      ((((p + q) * (p + q) + 2 * (p * q)) * y + 2 * ((p + q) * (p * q))) + 3 * ((y + 2 * (p + q)) * x ^ 2))) / (32 * (p * q * (p * q) * y))| ≤ 1)
    (k2 : |Q2 - 3 * 2 ^ 40 * ((2 * (p + q) * y + ((p + q) * (p + q) + 2 * (p * q))) + 6 * x ^ 2 - 3 * ((y + 2 * (p + q)) * x)) / (384 * (p * q * (p * q) * y))| ≤ 1)
    (k3 : |Q3 - 3 * 2 ^ 40 * (4 * x - (y + 2 * (p + q))) / (2048 * (p * q * (p * q) * y))| ≤ 1) (k4 : |Q4 - 3 * 2 ^ 40 / (4096 * (p * q * (p * q) * y))| ≤ 1) :
    (Q0 + 4 * Q1 * z + 6 * Q2 * z ^ 2 + 4 * Q3 * z ^ 3 + Q4 * z ^ 4) / 2 ^ 40 ≤ 3 / r + (1 + |z|) ^ 4 / 2 ^ 40 := by
  have near : ∀ {x y w : ℝ}, |x - y| ≤ 1 → x * w ≤ y * w + |w| := fun {x y w} q => by
    have : (x - y) * w ≤ |w| := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) q)
    linarith
  have f1 := near (w := 4 * z) k1
  have f2 := near (w := 6 * z ^ 2) k2
  have f3 := near (w := 4 * z ^ 3) k3
  have f4 := near (w := z ^ 4) k4
  have f0 := near (w := 1) k0
  clear k0 k1 k2 k3 k4
  have d1 : |4 * z| = 4 * |z| := by rw [abs_mul]; norm_num
  have d2 : |6 * z ^ 2| = 6 * |z| ^ 2 := by rw [abs_mul, abs_pow]; norm_num
  have d3 : |4 * z ^ 3| = 4 * |z| ^ 3 := by rw [abs_mul, abs_pow]; norm_num
  have d4 : |z ^ 4| = |z| ^ 4 := abs_pow _ _
  rw [d1] at f1; rw [d2] at f2; rw [d3] at f3; rw [d4] at f4; rw [abs_one] at f0
  have M0 : 0 < p * q * (p * q) * y := by positivity
  have ex : 3 * 2 ^ 40 * (2 * ((p + q) * (p * q)) * y + p * q * (p * q) + (2 * (p + q) * y + ((p + q) * (p + q) + 2 * (p * q))) * x ^ 2 + x ^ 4 -
      ((((p + q) * (p + q) + 2 * (p * q)) * y + 2 * ((p + q) * (p * q))) * x + (y + 2 * (p + q)) * x ^ 3)) / (p * q * (p * q) * y) * 1 +
      3 * 2 ^ 40 * (2 * ((2 * (p + q) * y + ((p + q) * (p + q) + 2 * (p * q))) * x) + 4 * x ^ 3 -
      ((((p + q) * (p + q) + 2 * (p * q)) * y + 2 * ((p + q) * (p * q))) + 3 * ((y + 2 * (p + q)) * x ^ 2))) / (32 * (p * q * (p * q) * y)) * (4 * z) +
      3 * 2 ^ 40 * ((2 * (p + q) * y + ((p + q) * (p + q) + 2 * (p * q))) + 6 * x ^ 2 - 3 * ((y + 2 * (p + q)) * x)) / (384 * (p * q * (p * q) * y)) * (6 * z ^ 2) +
      3 * 2 ^ 40 * (4 * x - (y + 2 * (p + q))) / (2048 * (p * q * (p * q) * y)) * (4 * z ^ 3) + 3 * 2 ^ 40 / (4096 * (p * q * (p * q) * y)) * z ^ 4 ≤ 3 / r * 2 ^ 40 := by
    rw [hz]
    have e : 3 / r * 2 ^ 40 - (3 * 2 ^ 40 * (2 * ((p + q) * (p * q)) * y + p * q * (p * q) + (2 * (p + q) * y + ((p + q) * (p + q) + 2 * (p * q))) * x ^ 2 + x ^ 4 -
      ((((p + q) * (p + q) + 2 * (p * q)) * y + 2 * ((p + q) * (p * q))) * x + (y + 2 * (p + q)) * x ^ 3)) / (p * q * (p * q) * y) * 1 +
      3 * 2 ^ 40 * (2 * ((2 * (p + q) * y + ((p + q) * (p + q) + 2 * (p * q))) * x) + 4 * x ^ 3 -
      ((((p + q) * (p + q) + 2 * (p * q)) * y + 2 * ((p + q) * (p * q))) + 3 * ((y + 2 * (p + q)) * x ^ 2))) / (32 * (p * q * (p * q) * y)) * (4 * (8 * (r - x))) +
      3 * 2 ^ 40 * ((2 * (p + q) * y + ((p + q) * (p + q) + 2 * (p * q))) + 6 * x ^ 2 - 3 * ((y + 2 * (p + q)) * x)) / (384 * (p * q * (p * q) * y)) * (6 * (8 * (r - x)) ^ 2) +
      3 * 2 ^ 40 * (4 * x - (y + 2 * (p + q))) / (2048 * (p * q * (p * q) * y)) * (4 * (8 * (r - x)) ^ 3) + 3 * 2 ^ 40 / (4096 * (p * q * (p * q) * y)) * (8 * (r - x)) ^ 4) =
        3 * 2 ^ 40 * ((r - p) * (r - q)) ^ 2 * (y - r) / (p * q * (p * q) * y * r) := by field_simp; ring
    have : 0 ≤ 3 * 2 ^ 40 * ((r - p) * (r - q)) ^ 2 * (y - r) / (p * q * (p * q) * y * r) := div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ry)) (by positivity)
    linarith
  have p40 : (0 : ℝ) < 2 ^ 40 := by positivity
  rw [div_le_iff₀ p40]
  have : (3 / r + (1 + |z|) ^ 4 / 2 ^ 40) * 2 ^ 40 = 3 / r * 2 ^ 40 + (1 + |z|) ^ 4 := by field_simp
  rw [this]
  linarith [show (1 + |z|) ^ 4 = 1 + 4 * |z| + 6 * |z| ^ 2 + 4 * |z| ^ 3 + |z| ^ 4 by ring]
/-- the unit of the integers -/
theorem un40 (v : ℝ) : v = 2 ^ 40 * (v / 2 ^ 40) := by field_simp
/-- **The polynomial in the distance lies below `3 / r`.** -/
theorem quartic_le {i j Q c : ℕ} {r : ℝ} (t : qcK D i j Q c = true) (hr : 0 < r) (h1 : r ≤ (ds D i j : ℝ) / 2 ^ 40 + (hi D i j : ℝ) / 8192) {z : ℝ} (hz : z = 8 * (r - (ds D i j : ℝ) / 2 ^ 40)) :
    ((rd 48 off Q 0 : ℝ) + 4 * rd 48 off Q 1 * z + 6 * rd 48 off Q 2 * z ^ 2 + 4 * rd 48 off Q 3 * z ^ 3 + rd 48 off Q 4 * z ^ 4) / 2 ^ 40 ≤ 3 / r + (1 + |z|) ^ 4 / 2 ^ 40 := by
  unfold qcK at t
  simp only [frc_eq] at t
  obtain ⟨m0, t⟩ := and_iff.mp t
  obtain ⟨t1, t2⟩ := and_iff.mp t
  obtain ⟨q0, q1⟩ := and_iff.mp t1
  obtain ⟨q2, t3⟩ := and_iff.mp t2
  obtain ⟨q3, q4⟩ := and_iff.mp t3
  have m0 := blt_iff.mp m0
  have me : ((ab (rmN D i j (hi D i j)) : ℕ) : ℝ) / 2 ^ 40 = (ds D i j : ℝ) / 2 ^ 40 + (hi D i j : ℝ) / 8192 := by
    have rmp : 0 < (ds D i j : ℝ) / 2 ^ 40 + (hi D i j : ℝ) / 8192 := hr.trans_le h1
    rw [← rm_eq, ab_eq]
    have p : 0 < (rmN D i j (hi D i j) : ℝ) := by
      have := rmp; rw [← rm_eq] at this
      by_contra c; have := div_nonpos_of_nonpos_of_nonneg (not_lt.mp c) (by positivity : (0 : ℝ) ≤ 2 ^ 40); linarith
    have p' : 0 ≤ rmN D i j (hi D i j) := by exact_mod_cast p.le
    rw [Nat.cast_natAbs, abs_of_nonneg p']
  rw [← me] at h1
  clear me
  generalize ds D i j = s at *
  generalize ab (rmN D i j (hi D i j)) = h at *
  generalize Nat.shiftLeft (slot 16 c 0) 28 = r1 at *
  generalize Nat.shiftLeft (slot 16 c 1) 28 = r2 at *
  have m0 : 0 < r1 * r2 * (r1 * r2) * h := m0
  have h0 : 0 < h := Nat.pos_of_ne_zero fun q => by rw [q, Nat.mul_zero] at m0; exact lt_irrefl _ m0
  have r12 : 0 < r1 * r2 := Nat.pos_of_ne_zero fun q => by rw [q] at m0; simp at m0
  have p1 : 0 < r1 := Nat.pos_of_ne_zero fun q => by rw [q] at r12; simp at r12
  have p2 : 0 < r2 := Nat.pos_of_ne_zero fun q => by rw [q] at r12; simp at r12
  have p40 : (0 : ℝ) < 2 ^ 40 := by positivity
  have w1 : (0 : ℝ) < (r1 : ℝ) / 2 ^ 40 := div_pos (Nat.cast_pos.mpr p1) p40
  have w2 : (0 : ℝ) < (r2 : ℝ) / 2 ^ 40 := div_pos (Nat.cast_pos.mpr p2) p40
  have w3 : (0 : ℝ) < (h : ℝ) / 2 ^ 40 := div_pos (Nat.cast_pos.mpr h0) p40
  have a0 := qcT_near (Nat.mul_pos (by norm_num) m0) q0
  have a1 := qcT_near (Nat.mul_pos (by norm_num) m0) q1
  have a2 := qcT_near (Nat.mul_pos (by norm_num) m0) q2
  have a3 := qcT_near (Nat.mul_pos (by norm_num) m0) q3
  have a4 := qcT_near (Nat.mul_pos (by norm_num) m0) q4
  clear t t1 t2 t3 q0 q1 q2 q3 q4 m0 r12
  rw [is_eq, of_eq, of_eq] at a0 a1 a2 a3
  rw [of_eq] at a4
  simp only [Nat.add_eq, Nat.mul_eq, Nat.pow_eq] at a0 a1 a2 a3 a4
  push_cast at a0 a1 a2 a3 a4
  refine quartic_real w1 w2 w3 hr h1 hz ?_ ?_ ?_ ?_ ?_
  · refine le_of_eq_of_le (congrArg abs (congrArg _ ?_)) a0
    rw [un40 (s : ℝ), un40 (r1 : ℝ), un40 (r2 : ℝ), un40 (h : ℝ)]
    generalize (s : ℝ) / 2 ^ 40 = x; generalize (r1 : ℝ) / 2 ^ 40 = p at w1; generalize (r2 : ℝ) / 2 ^ 40 = q at w2; generalize (h : ℝ) / 2 ^ 40 = y at w3
    clear a0 a1 a2 a3 a4; field_simp
  · refine le_of_eq_of_le (congrArg abs (congrArg _ ?_)) a1
    rw [un40 (s : ℝ), un40 (r1 : ℝ), un40 (r2 : ℝ), un40 (h : ℝ)]
    generalize (s : ℝ) / 2 ^ 40 = x; generalize (r1 : ℝ) / 2 ^ 40 = p at w1; generalize (r2 : ℝ) / 2 ^ 40 = q at w2; generalize (h : ℝ) / 2 ^ 40 = y at w3
    clear a0 a1 a2 a3 a4; field_simp
  · refine le_of_eq_of_le (congrArg abs (congrArg _ ?_)) a2
    rw [un40 (s : ℝ), un40 (r1 : ℝ), un40 (r2 : ℝ), un40 (h : ℝ)]
    generalize (s : ℝ) / 2 ^ 40 = x; generalize (r1 : ℝ) / 2 ^ 40 = p at w1; generalize (r2 : ℝ) / 2 ^ 40 = q at w2; generalize (h : ℝ) / 2 ^ 40 = y at w3
    clear a0 a1 a2 a3 a4; field_simp
  · refine le_of_eq_of_le (congrArg abs (congrArg _ ?_)) a3
    rw [un40 (s : ℝ), un40 (r1 : ℝ), un40 (r2 : ℝ), un40 (h : ℝ)]
    generalize (s : ℝ) / 2 ^ 40 = x; generalize (r1 : ℝ) / 2 ^ 40 = p at w1; generalize (r2 : ℝ) / 2 ^ 40 = q at w2; generalize (h : ℝ) / 2 ^ 40 = y at w3
    clear a0 a1 a2 a3 a4; field_simp
  · refine le_of_eq_of_le (congrArg abs (congrArg _ ?_)) a4
    rw [un40 (r1 : ℝ), un40 (r2 : ℝ), un40 (h : ℝ)]
    generalize (r1 : ℝ) / 2 ^ 40 = p at w1; generalize (r2 : ℝ) / 2 ^ 40 = q at w2; generalize (h : ℝ) / 2 ^ 40 = y at w3
    clear a0 a1 a2 a3 a4; field_simp
end
end CAP.Quartic.V
