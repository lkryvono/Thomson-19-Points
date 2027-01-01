import N19.Local.Moves
import CAP.Quartic.LocalClose2

/-! # The charts of the valley

`Ch X D`: every minimizer in the ball around the centre of the chart `D` is the reference configuration `X`. `chart_bound`: the energy in the ball is larger, or a condition of the certificate is
violated; then the configuration lies in a region around another centre. -/
noncomputable section
namespace N19.Near
open Finset CAP.Face CaseGeometry N19.Hull CAP.Quartic
open CAP.Quartic.K hiding dv
open CAP.Quartic.V
open CAP.Face.K (allN sl)
open CAP.Slab.K (is im ia ab of i3 rd tb sn is_eq im_eq ia_eq ab_eq i3_eq)
open scoped RealInnerProductSpace

/-- the configuration as a sequence -/
def ex (Y : Config) (i : ℕ) : V := if h : i < 19 then Y ⟨i, h⟩ else 0
theorem ex_lt (Y : Config) {i : ℕ} (h : i < 19) : ex Y i = Y ⟨i, h⟩ := dif_pos h
theorem ex_fin (Y : Config) (i : Fin 19) : ex Y i = Y i := ex_lt Y i.isLt
/-- the centre of a chart -/
def cen (D : Chart) : Config := fun i => WithLp.toLp 2 fun k : Fin 3 => CAP.Quartic.V.ctr D i k
theorem cen_apply (D : Chart) (i : Label) (k : Fin 3) : cen D i k = CAP.Quartic.V.ctr D i k := rfl
theorem sq_three (x : V) : ‖x‖ ^ 2 = ∑ k : Fin 3, x k ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; exact sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs]
theorem cen_unit {D : Chart} (hD : frmK D = true) (i : Label) : ‖cen D i‖ = 1 := by
  have h := (fr_orth hD i.isLt).2 2 (by norm_num) 2 (by norm_num)
  rw [if_pos rfl, sum_range] at h
  have : ‖cen D i‖ ^ 2 = 1 := by
    rw [sq_three, ← h]; exact sum_congr rfl fun k _ => by rw [cen_apply, sq]; rfl
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
theorem zt_two (D : Chart) (Y : Config) (i : Label) : zt D (ex Y) i 2 = ⟪Y i, cen D i⟫ := by
  unfold zt
  rw [ex_fin, PiLp.inner_apply]
  exact sum_congr rfl fun k _ => by simp only [RCLike.inner_apply, conj_trivial]; rfl
theorem unit_dist {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : ‖x - y‖ ^ 2 = 2 * (1 - ⟪x, y⟫) := by rw [norm_sub_sq_real, hx, hy]; ring

/-! ### The ranges -/
/-- The test of the ranges: `e / 2^40` bounds `√2` times the radius; `S` are the distances of the centre, rounded down. -/
def rgP (D : Chart) (e i j : ℕ) : Bool := CAP.frcN (ds D i j) fun s => CAP.frcN (Nat.mul (nr D i) (nr D j)) fun n => CAP.frcN (Nat.add (Nat.add s 1) e) fun u => CAP.frcN (Nat.sub s e) fun v =>
  and (and (and (K.ps (is (im (of (2 ^ 81)) (is (of n) (ww D i j 2 2))) (of (Nat.mul (Nat.mul s s) n))))
    (K.ps (is (of (Nat.mul (Nat.mul (Nat.add s 1) (Nat.add s 1)) n)) (im (of (2 ^ 81)) (is (of n) (ww D i j 2 2))))))
    (and (or (K.ps (is (th D i j) (of 12871))) (and (Nat.ble e s) (K.ps (is (of (Nat.mul v v)) (im (of (2 ^ 67)) (is (of 16384) (th D i j)))))))
      (or (K.ps (is (of 0) (ia (tl D i j) (of 16384)))) (K.ps (is (im (of (2 ^ 67)) (is (of 16384) (tl D i j))) (of (Nat.mul u u)))))))
    (and (Nat.ble (ab (lo D i j)) 8192) (Nat.ble (ab (hi D i j)) 8192))
def rgA (D : Chart) (e : ℕ) : Bool := allN 19 fun j => allN j fun i => rgP D e i j
theorem frcN_eq' {α : Type} (n : ℕ) (f : ℕ → α) : CAP.frcN n f = f n := by cases n <;> rfl
theorem or_iff' {a b : Bool} : or a b = true ↔ a = true ∨ b = true := Bool.or_eq_true_iff
theorem w_real {D : Chart} (hD : frmK D = true) (i j : Label) : (ww D i j 2 2 : ℝ) = (nr D i * nr D j : ℝ) * ⟪cen D i, cen D j⟫ := by
  have a := (fr_orth hD i.isLt).1
  have b := (fr_orth hD j.isLt).1
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, cen_apply]
  unfold ww CAP.Quartic.V.ctr fr
  rw [i3_eq, Fin.sum_univ_three]
  simp only [im_eq]
  push_cast
  field_simp
  simp only [show ((0 : Fin 3) : ℕ) = 0 from rfl, show ((1 : Fin 3) : ℕ) = 1 from rfl, show ((2 : Fin 3) : ℕ) = 2 from rfl]
  ring
theorem rg_sound {D : Chart} (hD : frmK D = true) {e : ℕ} {i j : Label} (t : rgP D e i j = true) {Y : Config} (un : ∀ i, ‖Y i‖ = 1) (sep : 131 / 200 ≤ ‖Y i - Y j‖)
    {R : ℝ} (dist : ‖Y i - cen D i‖ ^ 2 + ‖Y j - cen D j‖ ^ 2 ≤ R) (he : 2 * R ≤ ((e : ℝ) / 2 ^ 40) ^ 2) :
    ((tl D i j : ℝ) / 16384 ≤ ⟪Y i, Y j⟫ ∧ ⟪Y i, Y j⟫ ≤ (th D i j : ℝ) / 16384) ∧ |(lo D i j : ℝ)| ≤ 8192 ∧ |(hi D i j : ℝ)| ≤ 8192 := by
  unfold rgP at t
  simp only [frcN_eq'] at t
  rw [and_iff', and_iff', and_iff', and_iff', and_iff', or_iff', or_iff', and_iff'] at t
  obtain ⟨⟨⟨t1, t2⟩, t3, t4⟩, t5, t6⟩ := t
  have n0 : (0 : ℝ) < (nr D i : ℝ) * nr D j := mul_pos (fr_orth hD i.isLt).1 (fr_orth hD j.isLt).1
  rw [ps_iff, is_eq, im_eq, is_eq, CAP.Slab.K.of_eq, CAP.Slab.K.of_eq, CAP.Slab.K.of_eq] at t1 t2
  have t1 := sub_nonneg.mp t1
  have t2 := sub_nonneg.mp t2
  have cd : ‖cen D i - cen D j‖ ^ 2 = 2 * (1 - ⟪cen D i, cen D j⟫) := unit_dist (cen_unit hD i) (cen_unit hD j)
  set c := ‖cen D i - cen D j‖ with hc
  have c0 : 0 ≤ c := norm_nonneg _
  have wr := w_real hD i j
  have A : (((2 ^ 81 : ℕ) : ℤ) * (((Nat.mul (nr D i) (nr D j) : ℕ) : ℤ) - ww D i j 2 2) : ℤ) = ((2 ^ 80 * ((nr D i : ℝ) * nr D j) * c ^ 2 : ℝ)) := by
    push_cast
    rw [show ((Nat.mul (nr D i) (nr D j) : ℕ) : ℝ) = (nr D i : ℝ) * nr D j from Nat.cast_mul _ _, wr, cd]; ring
  have s1 : (ds D i j : ℝ) / 2 ^ 40 ≤ c := by
    refine le_of_sq ?_ c0
    have : (((Nat.mul (Nat.mul (ds D i j) (ds D i j)) (Nat.mul (nr D i) (nr D j)) : ℕ) : ℤ) : ℝ) ≤ 2 ^ 80 * ((nr D i : ℝ) * nr D j) * c ^ 2 := by rw [← A]; exact_mod_cast t1
    have e1 : (((Nat.mul (Nat.mul (ds D i j) (ds D i j)) (Nat.mul (nr D i) (nr D j)) : ℕ) : ℤ) : ℝ) = (ds D i j : ℝ) ^ 2 * ((nr D i : ℝ) * nr D j) := by
      show (((ds D i j * ds D i j * (nr D i * nr D j) : ℕ) : ℤ) : ℝ) = _; push_cast; ring
    rw [e1] at this
    rw [div_pow, div_le_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right (this.trans (le_of_eq ?_)) n0
    ring
  have s2 : c ≤ ((ds D i j : ℝ) + 1) / 2 ^ 40 := by
    refine le_of_sq ?_ (by positivity)
    have : 2 ^ 80 * ((nr D i : ℝ) * nr D j) * c ^ 2 ≤ (((Nat.mul (Nat.mul (Nat.add (ds D i j) 1) (Nat.add (ds D i j) 1)) (Nat.mul (nr D i) (nr D j)) : ℕ) : ℤ) : ℝ) := by rw [← A]; exact_mod_cast t2
    have e1 : (((Nat.mul (Nat.mul (Nat.add (ds D i j) 1) (Nat.add (ds D i j) 1)) (Nat.mul (nr D i) (nr D j)) : ℕ) : ℤ) : ℝ) = ((ds D i j : ℝ) + 1) ^ 2 * ((nr D i : ℝ) * nr D j) := by
      show ((((ds D i j + 1) * (ds D i j + 1) * (nr D i * nr D j) : ℕ) : ℤ) : ℝ) = _; push_cast; ring
    rw [e1] at this
    rw [div_pow, le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) this) n0
    ring
  -- the change of the distance
  set r := ‖Y i - Y j‖ with hr
  have r0 : 0 ≤ r := norm_nonneg _
  have rd : r ^ 2 = 2 * (1 - ⟪Y i, Y j⟫) := unit_dist (un i) (un j)
  have eb : ‖Y i - cen D i‖ + ‖Y j - cen D j‖ ≤ (e : ℝ) / 2 ^ 40 := by
    refine le_of_sq ?_ (by positivity)
    nlinarith [sq_nonneg (‖Y i - cen D i‖ - ‖Y j - cen D j‖)]
  have d1 : r ≤ c + (e : ℝ) / 2 ^ 40 := by
    have : Y i - Y j = (cen D i - cen D j) + ((Y i - cen D i) - (Y j - cen D j)) := by abel
    rw [hr, this]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sub_le _ _).trans eb))
  have d2 : c ≤ r + (e : ℝ) / 2 ^ 40 := by
    have : cen D i - cen D j = (Y i - Y j) - ((Y i - cen D i) - (Y j - cen D j)) := by abel
    rw [hc, this]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_sub_le _ _).trans eb))
  have e67 : (((2 ^ 67 : ℕ) : ℤ) : ℝ) = 2 ^ 67 := by push_cast; ring
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rcases t4 with t4 | t4
    · rw [ps_iff, is_eq, ia_eq, CAP.Slab.K.of_eq, CAP.Slab.K.of_eq] at t4
      have : (tl D i j : ℝ) ≤ -16384 := by exact_mod_cast (by omega : tl D i j ≤ -16384)
      have a := abs_real_inner_le_norm (Y i) (Y j)
      rw [un i, un j, mul_one] at a
      have := (abs_le.mp a).1
      rw [div_le_iff₀ (by norm_num)]; linarith
    · rw [ps_iff, is_eq, im_eq, is_eq, CAP.Slab.K.of_eq, CAP.Slab.K.of_eq, CAP.Slab.K.of_eq] at t4
      have t4 : (((Nat.mul (Nat.add (Nat.add (ds D i j) 1) e) (Nat.add (Nat.add (ds D i j) 1) e) : ℕ) : ℤ) : ℝ) ≤ ((((2 ^ 67 : ℕ) : ℤ) * (((16384 : ℕ) : ℤ) - tl D i j) : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mp t4
      have e1 : (((Nat.mul (Nat.add (Nat.add (ds D i j) 1) e) (Nat.add (Nat.add (ds D i j) 1) e) : ℕ) : ℤ) : ℝ) = ((ds D i j : ℝ) + 1 + e) ^ 2 := by
        show ((((ds D i j + 1 + e) * (ds D i j + 1 + e) : ℕ) : ℤ) : ℝ) = _; push_cast; ring
      rw [e1, Int.cast_mul, e67, Int.cast_sub] at t4
      have rr : r ≤ ((ds D i j : ℝ) + 1 + e) / 2 ^ 40 := by rw [add_div]; exact d1.trans (add_le_add s2 le_rfl)
      have := pow_le_pow_left₀ r0 rr 2
      rw [rd, div_pow, le_div_iff₀ (by positivity)] at this
      push_cast at t4
      rw [div_le_iff₀ (by norm_num)]
      norm_num at this t4 ⊢; linarith
  · rcases t3 with t3 | ⟨t3, t3'⟩
    · rw [ps_iff, is_eq, CAP.Slab.K.of_eq] at t3
      have : (12871 : ℝ) ≤ th D i j := by exact_mod_cast (by omega : (12871 : ℤ) ≤ th D i j)
      have a := pow_le_pow_left₀ (by norm_num) sep 2
      rw [rd] at a
      rw [le_div_iff₀ (by norm_num)]; norm_num at a; linarith
    · have t3 : e ≤ ds D i j := Nat.le_of_ble_eq_true t3
      rw [ps_iff, is_eq, im_eq, is_eq, CAP.Slab.K.of_eq, CAP.Slab.K.of_eq, CAP.Slab.K.of_eq] at t3'
      have t4 : ((((2 ^ 67 : ℕ) : ℤ) * (((16384 : ℕ) : ℤ) - th D i j) : ℤ) : ℝ) ≤ (((Nat.mul (Nat.sub (ds D i j) e) (Nat.sub (ds D i j) e) : ℕ) : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mp t3'
      have e1 : (((Nat.mul (Nat.sub (ds D i j) e) (Nat.sub (ds D i j) e) : ℕ) : ℤ) : ℝ) = ((ds D i j : ℝ) - e) ^ 2 := by
        show ((((ds D i j - e) * (ds D i j - e) : ℕ) : ℤ) : ℝ) = _; rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_sub t3]; ring
      rw [e1, Int.cast_mul, e67, Int.cast_sub] at t4
      have p : (0 : ℝ) ≤ (ds D i j : ℝ) - e := by have : (e : ℝ) ≤ ds D i j := by exact_mod_cast t3
                                                  linarith
      have rr : ((ds D i j : ℝ) - e) / 2 ^ 40 ≤ r := by rw [sub_div]; linarith
      have := pow_le_pow_left₀ (div_nonneg p (by positivity)) rr 2
      rw [rd, div_pow, div_le_iff₀ (by positivity)] at this
      push_cast at t4
      rw [le_div_iff₀ (by norm_num)]
      norm_num at this t4 ⊢; linarith
  · have := Nat.le_of_ble_eq_true t5
    rw [ab_eq] at this
    have : |lo D i j| ≤ 8192 := by rw [← Int.natCast_natAbs]; exact_mod_cast this
    exact_mod_cast this
  · have := Nat.le_of_ble_eq_true t6
    rw [ab_eq] at this
    have : |hi D i j| ≤ 8192 := by rw [← Int.natCast_natAbs]; exact_mod_cast this
    exact_mod_cast this
end N19.Near
