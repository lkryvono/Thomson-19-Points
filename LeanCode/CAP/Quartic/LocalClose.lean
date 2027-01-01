module

public import CAP.Quartic.LocalCore

/-!
# A violated condition: the configuration is close to the centre of the region

`ball_close`, `inb_close`: bounds of `∑ |y_i - c_i|²` and of `|∑ c_i ⊗ (y_i - c_i)|²`.
-/

@[expose] public section
namespace CAP.Quartic.V
open Finset CAP CAP.Slab.K CAP.Quartic.K CAP.Quartic
open CAP.Slab (V)
open scoped RealInnerProductSpace

section
variable {D : Chart} {Y : ℕ → V} {T : ℕ}
/-- `(a + b)² ≤ (1 + t) a² + (1 + 1/t) b²` for sums of squares, `t = 1/1024` -/
theorem split_sq {ι : Type*} (s : Finset ι) (a b : ι → ℝ) : ∑ i ∈ s, (a i + b i) ^ 2 ≤ 1025 / 1024 * ∑ i ∈ s, a i ^ 2 + 1025 * ∑ i ∈ s, b i ^ 2 := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (a i - 1024 * b i)]
theorem ft_near (hD : ChOk D) (t : ftK D T = true) {i a l : ℕ} (hi : i < 19) (ha : a < 3) (hl : l < 3) : |fr D i a l - fR T i a l| ≤ 1 / 2 ^ 20 := by
  have n0 := (fr_orth hD.fr hi).1
  have m0 : 0 < nr D i := by exact_mod_cast n0
  have := quot_near m0 (ble_iff.mp (al_iff.mp (al_iff.mp (al_iff.mp t i hi) a ha) l hl))
  rw [im_eq, Slab.K.of_eq] at this
  have e : fr D i a l - fR T i a l = -(((ft T i a l : ℝ) - ((((1048576 : ℕ) : ℤ) * fm D i a l : ℤ) : ℝ) / nr D i) / 2 ^ 20) := by
    unfold fR fr; push_cast; field_simp; ring
  rw [e, abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 20)]
  exact div_le_div_of_nonneg_right this (by positivity)
theorem u_abs (hD : ChOk D) (h : InChart D Y) {i a : ℕ} (hi : i < 19) (ha : a < 2) : |zt D Y i a| ≤ 1 := by
  have := norm_zt hD.fr hi (h.unit i hi)
  refine abs_le_of_sq_le_sq ?_ zero_le_one
  interval_cases a <;> nlinarith [sq_nonneg (zt D Y i 0), sq_nonneg (zt D Y i 1), sq_nonneg (zt D Y i 2)]
/-- the rounding of the frames -/
theorem v_near (hD : ChOk D) (h : InChart D Y) (t : ftK D T = true) (C : ℕ) {i l : ℕ} (hi : i < 19) (hl : l < 3) : (vE D Y C i l - vR D Y T C i l) ^ 2 ≤ 9 / 2 ^ 40 := by
  have a := ft_near hD t hi (a := 2) (by norm_num) hl
  have b := ft_near hD t hi (a := 0) (by norm_num) hl
  have c := ft_near hD t hi (a := 1) (by norm_num) hl
  have u0 := u_abs hD h hi (a := 0) (by norm_num)
  have u1 := u_abs hD h hi (a := 1) (by norm_num)
  have e : vE D Y C i l - vR D Y T C i l = (fr D i 2 l - fR T i 2 l) + zt D Y i 0 * (fr D i 0 l - fR T i 0 l) + zt D Y i 1 * (fr D i 1 l - fR T i 1 l) := by unfold vE vR; ring
  have k : |vE D Y C i l - vR D Y T C i l| ≤ 3 / 2 ^ 20 := by
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have := abs_add_le (fr D i 2 l - fR T i 2 l) (zt D Y i 0 * (fr D i 0 l - fR T i 0 l))
    have m0 : |zt D Y i 0 * (fr D i 0 l - fR T i 0 l)| ≤ 1 * (1 / 2 ^ 20) := by rw [abs_mul]; exact mul_le_mul u0 b (abs_nonneg _) zero_le_one
    have m1 : |zt D Y i 1 * (fr D i 1 l - fR T i 1 l)| ≤ 1 * (1 / 2 ^ 20) := by rw [abs_mul]; exact mul_le_mul u1 c (abs_nonneg _) zero_le_one
    linarith
  calc _ = |vE D Y C i l - vR D Y T C i l| ^ 2 := (sq_abs _).symm
    _ ≤ (3 / 2 ^ 20) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) k 2
    _ = _ := by norm_num
/-- the differences `y_i - c_i` -/
noncomputable def eE (D : Chart) (Y : ℕ → V) (C i l : ℕ) : ℝ := ∑ a ∈ range 3, zt D Y i a * fr D i a l - cC' C i l
theorem eE_eq (C i l : ℕ) : eE D Y C i l = vE D Y C i l + (zt D Y i 2 - 1) * fr D i 2 l := by unfold eE vE; simp only [sum_range_succ, range_zero, sum_empty, zero_add]; ring
/-- the numbers of the region fit to the radius: `eta` bounds the norms of the centre -/
structure CoOk (D : Chart) (K : Core) (eta : ℝ) : Prop where
  e0 : 0 ≤ eta
  cn : ∀ i < 19, ∑ l ∈ range 3, cC' K.C i l ^ 2 ≤ 1 + 2 * eta
  k0 : (K.la : ℝ) / 2 ^ 12 * (((D.be : ℝ) / 4096) ^ 2 * r2 D) ≤ (K.ku : ℝ) / 2 ^ 20
theorem S_bound (hD : ChOk D) (h : InChart D Y) {K : Core} {eta : ℝ} (hK : CoOk D K eta) :
    ∑ i ∈ range 19, ∑ l ∈ range 3, eE D Y K.C i l ^ 2 ≤ ∑ i ∈ range 19, ∑ l ∈ range 3, vE D Y K.C i l ^ 2 + ((D.be : ℝ) / 4096) ^ 2 * r2 D * uu2 D Y + eta * r2 D := by
  have one : ∀ i ∈ range 19, ∑ l ∈ range 3, eE D Y K.C i l ^ 2 ≤ ∑ l ∈ range 3, vE D Y K.C i l ^ 2 + ((D.be : ℝ) / 4096) ^ 2 * r2 D * (zt D Y i 0 ^ 2 + zt D Y i 1 ^ 2) + eta * (2 * (1 - zt D Y i 2)) := fun i hi => by
    have hi := mem_range.mp hi
    obtain ⟨-, orth⟩ := fr_orth hD.fr hi
    have o22 := orth 2 (by norm_num) 2 (by norm_num)
    have o02 := orth 0 (by norm_num) 2 (by norm_num)
    have o12 := orth 1 (by norm_num) 2 (by norm_num)
    rw [if_pos rfl] at o22
    rw [if_neg (by norm_num)] at o02 o12
    have cn := hK.cn i hi
    set r := zt D Y i 2 - 1 with hr
    have r0 : r ≤ 0 := by have := zt_le_one hD h hi; linarith
    have vq : ∑ l ∈ range 3, vE D Y K.C i l * fr D i 2 l = 1 - ∑ l ∈ range 3, cC' K.C i l * fr D i 2 l := by
      have : ∑ l ∈ range 3, vE D Y K.C i l * fr D i 2 l = ∑ l ∈ range 3, fr D i 2 l * fr D i 2 l - ∑ l ∈ range 3, cC' K.C i l * fr D i 2 l + zt D Y i 0 * ∑ l ∈ range 3, fr D i 0 l * fr D i 2 l +
          zt D Y i 1 * ∑ l ∈ range 3, fr D i 1 l * fr D i 2 l := by
        unfold vE; simp only [sum_range_succ, range_zero, sum_empty, zero_add]; ring
      rw [this, o22, o02, o12]; ring
    have cq : ∑ l ∈ range 3, cC' K.C i l * fr D i 2 l ≤ 1 + eta := by
      have : ∑ l ∈ range 3, 2 * (cC' K.C i l * fr D i 2 l) ≤ ∑ l ∈ range 3, (cC' K.C i l ^ 2 + fr D i 2 l * fr D i 2 l) := sum_le_sum fun l _ => by nlinarith [sq_nonneg (cC' K.C i l - fr D i 2 l)]
      rw [sum_add_distrib, o22, ← mul_sum] at this; linarith
    have ex : ∑ l ∈ range 3, eE D Y K.C i l ^ 2 = ∑ l ∈ range 3, vE D Y K.C i l ^ 2 + 2 * r * (1 - ∑ l ∈ range 3, cC' K.C i l * fr D i 2 l) + r ^ 2 := by
      have : ∑ l ∈ range 3, eE D Y K.C i l ^ 2 = ∑ l ∈ range 3, vE D Y K.C i l ^ 2 + 2 * r * ∑ l ∈ range 3, vE D Y K.C i l * fr D i 2 l + r ^ 2 * ∑ l ∈ range 3, fr D i 2 l * fr D i 2 l := by
        simp only [eE_eq, ← hr, sum_range_succ, range_zero, sum_empty, zero_add]; ring
      rw [this, vq, o22, mul_one]
    have he := height hD h hi
    have u0 : 0 ≤ zt D Y i 0 ^ 2 + zt D Y i 1 ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have ur : zt D Y i 0 ^ 2 + zt D Y i 1 ^ 2 ≤ r2 D := (u_le hD h hi).trans (one_size hD h hi)
    have rb : r ^ 2 ≤ ((D.be : ℝ) / 4096) ^ 2 * r2 D * (zt D Y i 0 ^ 2 + zt D Y i 1 ^ 2) := by
      have a : -r ≤ (D.be : ℝ) / 4096 * (zt D Y i 0 ^ 2 + zt D Y i 1 ^ 2) := by linarith
      have b : r ^ 2 ≤ ((D.be : ℝ) / 4096 * (zt D Y i 0 ^ 2 + zt D Y i 1 ^ 2)) ^ 2 := by
        rw [← neg_sq]; exact pow_le_pow_left₀ (by linarith) a 2
      have c := mul_le_mul_of_nonneg_left ur (mul_nonneg (sq_nonneg ((D.be : ℝ) / 4096)) u0)
      have e : ((D.be : ℝ) / 4096 * (zt D Y i 0 ^ 2 + zt D Y i 1 ^ 2)) ^ 2 = ((D.be : ℝ) / 4096) ^ 2 * (zt D Y i 0 ^ 2 + zt D Y i 1 ^ 2) * (zt D Y i 0 ^ 2 + zt D Y i 1 ^ 2) := by ring
      rw [e] at b
      linarith
    rw [ex]
    have : 2 * r * (1 - ∑ l ∈ range 3, cC' K.C i l * fr D i 2 l) ≤ eta * (2 * (1 - zt D Y i 2)) := by
      have := mul_le_mul_of_nonneg_left (show -(1 - ∑ l ∈ range 3, cC' K.C i l * fr D i 2 l) ≤ eta by linarith) (show 0 ≤ -(2 * r) by linarith)
      rw [show (1 : ℝ) - zt D Y i 2 = -r by rw [hr]; ring]; linarith
    linarith
  refine (sum_le_sum one).trans (le_of_eq_of_le ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left h.size hK.e0)))
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]; rfl
end
end CAP.Quartic.V
