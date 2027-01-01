import N19.Local.ChartBound
import CAP.Quartic.Polar
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-! # The tubes of the valley

The function `∑ (δ_ij - (c G⁻¹ cᵀ)_ij) ⟪Y i, Y j⟫`, `G = cᵀ c`, is the square of the distance of the configuration `Y` from the linear images of the centre `c` of a chart. It is linear in the inner
products. `tube`: if it is small and the inner products are balanced (`∑ ⟪Y i, Y j⟫²` is close to its least value `361 / 3`), then a rotation of `Y` lies in the ball of the chart. -/
noncomputable section
namespace N19.Near
open Finset CAP.Face CaseGeometry N19.Hull CAP.Quartic
open CAP.Quartic.K hiding dv
open CAP.Quartic.V hiding dv
open CAP.Face.K (allN sl)
open CAP.Slab.K (is im ia ab of i3 si rd tb sn is_eq im_eq ia_eq ab_eq i3_eq si_eq sn_eq cond_beq)
open scoped RealInnerProductSpace
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace Matrix.frobeniusNormedRing

/-- the entries of `cᵀ c`, unit `2^-60` -/
def gG (D : Chart) (k l : ℕ) : ℤ := si 19 fun i => K.dv (im (of (2 ^ 60)) (im (fm D i 2 k) (fm D i 2 l))) (Nat.mul (nr D i) (nr D i))
/-- **The test of a tube.** `N`: an approximate inverse of `cᵀ c`, unit `2^-30`; `A`: the weights of the linear function, unit `1 / 98304`; `g2`, `n2`: bounds for the squares of the distances of the
two matrices from the multiples `19 / 3` and `3 / 19` of the identity. -/
def tuK (D : Chart) (N A g2 n2 : ℕ) : Bool :=
  and (and (allN 3 fun k => allN 3 fun l => ieq (mo N k l) (mo N l k))
    (and (Nat.ble (sn 3 fun k => sn 3 fun l => Nat.pow (ab (is (im (of 3) (gG D k l)) (cond (Nat.beq k l) (of (19 * 2 ^ 60)) (of 0)))) 2) g2)
      (Nat.ble (sn 3 fun k => sn 3 fun l => Nat.pow (ab (is (im (of 19) (mo N k l)) (cond (Nat.beq k l) (of (3 * 2 ^ 30)) (of 0)))) 2) n2)))
  (and (allN 3 fun k => allN 3 fun m => Nat.ble (ab (is (i3 fun l => im (gG D k l) (mo N l m)) (cond (Nat.beq k m) (of (2 ^ 90)) (of 0)))) (2 ^ 63))
    (allN 19 fun i => allN 19 fun j => or (Nat.beq i j) (CAP.frcN (Nat.mul (nr D i) (nr D j)) fun n =>
      Nat.ble (Nat.mul 2 (ab (ia (im (tb 19 A i j) (of (Nat.mul n (2 ^ 30)))) (im (of 98304) (i3 fun k => i3 fun l => im (im (fm D i 2 k) (mo N k l)) (fm D j 2 l)))))) (Nat.mul n (2 ^ 30 + 2 ^ 20)))))
/-- the linear function of a tube, without the diagonal -/
def tf (A : ℕ) (Y : Config) : ℝ := ∑ i : Label, ∑ j : Label, if i = j then 0 else (tb 19 A i j : ℝ) * ⟪Y i, Y j⟫
/-- the table of the inner products zero -/
def idK (T : ℕ) : Bool := allN 19 fun i => allN 19 fun j => ieq (tb 19 T i j) (cond (Nat.beq i j) (of 1048576) (of 0))

theorem natAbs_sq (x : ℤ) : ((Nat.pow (ab x) 2 : ℕ) : ℝ) = (x : ℝ) ^ 2 := by
  show (((ab x) ^ 2 : ℕ) : ℝ) = _
  rw [Nat.cast_pow, ab_eq, Nat.cast_natAbs, Int.cast_abs, sq_abs]
theorem abs_le_of_ble {x : ℤ} {n : ℕ} (h : Nat.ble (ab x) n = true) : |(x : ℝ)| ≤ n := by
  have h := Nat.le_of_ble_eq_true h
  rw [ab_eq] at h
  have : |x| ≤ (n : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast h
  exact_mod_cast this
/-- a matrix with small entries -/
theorem norm_le_entries {E : Matrix (Fin 3) (Fin 3) ℝ} {e : ℝ} (h0 : 0 ≤ e) (h : ∀ k l, |E k l| ≤ e) : ‖E‖ ≤ 3 * e := by
  refine le_of_sq ?_ (by positivity)
  rw [Polar.norm_sq]
  calc _ ≤ ∑ _k : Fin 3, ∑ _l : Fin 3, e ^ 2 := sum_le_sum fun k _ => sum_le_sum fun l _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h k l) 2
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
theorem one_apply' (k l : Fin 3) : (1 : Matrix (Fin 3) (Fin 3) ℝ) k l = if (k : ℕ) = l then 1 else 0 := by
  rw [Matrix.one_apply]; simp only [Fin.ext_iff]

/-- the exact inverse, close to the approximate one -/
theorem inverse {G Na : Matrix (Fin 3) (Fin 3) ℝ} (Gs : G.transpose = G) (h : ∀ k l, |(G * Na - 1) k l| ≤ 1 / 2 ^ 26) (n1 : ‖Na‖ ≤ 1) :
    ∃ N : Matrix (Fin 3) (Fin 3) ℝ, G * N = 1 ∧ N.transpose = N ∧ ‖N - Na‖ ≤ 1 / 2 ^ 22 := by
  set M := G * Na with hM
  have e : ∀ k l : Fin 3, |M k l - if k = l then 1 else 0| ≤ 1 / 2 ^ 26 := fun k l => by
    have := h k l
    rwa [Matrix.sub_apply, Matrix.one_apply] at this
  have det : M.det ≠ 0 := by
    refine det_ne_zero_of_sum_row_lt_diag fun k => ?_
    have a := e k k
    rw [if_pos rfl] at a
    have a := (abs_le.mp a).1
    have b : ∑ j ∈ univ.erase k, ‖M k j‖ ≤ ∑ _j ∈ univ.erase k, (1 : ℝ) / 2 ^ 26 := sum_le_sum fun j hj => by
      have := e k j
      rw [if_neg (ne_of_mem_erase hj).symm, sub_zero] at this
      rw [Real.norm_eq_abs]; exact this
    rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul] at b
    refine b.trans_lt (lt_of_lt_of_le ?_ (le_abs_self (M k k)))
    norm_num at a ⊢; linarith
  have MR : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr det)
  set R := M⁻¹ with hR
  have GN : G * (Na * R) = 1 := by rw [← Matrix.mul_assoc]; exact MR
  have sy : (Na * R).transpose = Na * R := by
    have t : (Na * R).transpose * G = 1 := by
      have := congrArg Matrix.transpose GN
      rw [Matrix.transpose_mul, Gs, Matrix.transpose_one] at this; exact this
    calc (Na * R).transpose = (Na * R).transpose * (G * (Na * R)) := by rw [GN, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, t, Matrix.one_mul]
  refine ⟨Na * R, GN, sy, ?_⟩
  have E3 : ‖M - 1‖ ≤ 3 * (1 / 2 ^ 26) := norm_le_entries (by positivity) h
  have R1 : R - 1 = -((M - 1) * R) := by rw [sub_mul, MR, Matrix.one_mul]; abel
  have o2 : ‖(1 : Matrix (Fin 3) (Fin 3) ℝ)‖ ≤ 2 := by
    refine le_of_sq ?_ (by norm_num)
    rw [Polar.norm_sq_trace, Matrix.transpose_one, Matrix.mul_one, Matrix.trace_one, Fintype.card_fin]; norm_num
  have R3 : ‖R‖ ≤ 3 := by
    have a : ‖R‖ ≤ 2 + 3 * (1 / 2 ^ 26) * ‖R‖ := by
      have : R = 1 + (R - 1) := by abel
      calc ‖R‖ = ‖1 + (R - 1)‖ := by rw [← this]
        _ ≤ ‖(1 : Matrix (Fin 3) (Fin 3) ℝ)‖ + ‖R - 1‖ := norm_add_le _ _
        _ ≤ 2 + 3 * (1 / 2 ^ 26) * ‖R‖ := add_le_add o2 (by
            rw [R1, norm_neg]; exact (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_right E3 (norm_nonneg _)))
    norm_num at a; linarith [norm_nonneg R]
  have : Na * R - Na = Na * (R - 1) := by rw [Matrix.mul_sub, Matrix.mul_one]
  rw [this, R1, Matrix.mul_neg, norm_neg]
  have b := (Matrix.frobenius_norm_mul (M - 1) R).trans (mul_le_mul E3 R3 (norm_nonneg _) (by positivity))
  have c := (Matrix.frobenius_norm_mul Na ((M - 1) * R)).trans (mul_le_mul n1 b (norm_nonneg _) zero_le_one)
  refine c.trans ?_; norm_num

/-- the matrix of a configuration -/
def mt (Y : Config) : Matrix (Fin 19) (Fin 3) ℝ := fun i k => Y i k
theorem mt_gram (Y : Config) (i j : Label) : (mt Y * (mt Y).transpose) i j = ⟪Y i, Y j⟫ := by
  rw [Matrix.mul_apply, PiLp.inner_apply]
  exact sum_congr rfl fun k _ => by simp only [Matrix.transpose_apply, mt, RCLike.inner_apply, conj_trivial]; ring
theorem mt_dist (Y X : Config) : ‖mt Y - mt X‖ ^ 2 = ∑ i, ‖Y i - X i‖ ^ 2 := by
  rw [Polar.norm_sq]; exact sum_congr rfl fun i _ => by rw [sq_three]; rfl
theorem mt_trace {Y : Config} (un : ∀ i, ‖Y i‖ = 1) : Matrix.trace ((mt Y).transpose * mt Y) = 19 := by
  rw [Matrix.trace_mul_comm, Matrix.trace]
  have : ∀ i : Label, Matrix.diag (mt Y * (mt Y).transpose) i = 1 := fun i => by rw [Matrix.diag_apply, mt_gram, real_inner_self_eq_norm_sq, un]; norm_num
  rw [sum_congr rfl fun i _ => this i]; simp
/-- the distance of `Yᵀ Y` from the multiple of the identity -/
theorem mt_bal {Y : Config} (un : ∀ i, ‖Y i‖ = 1) : ‖(mt Y).transpose * mt Y - (19 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)‖ ^ 2 = ∑ i, ∑ j, ⟪Y i, Y j⟫ ^ 2 - 361 / 3 := by
  set W := (mt Y).transpose * mt Y with hW
  have Ws : W.transpose = W := by rw [hW, Matrix.transpose_mul, Matrix.transpose_transpose]
  have a : Matrix.trace (W * W) = ∑ i, ∑ j, ⟪Y i, Y j⟫ ^ 2 := by
    have : Matrix.trace (W * W) = Matrix.trace ((mt Y * (mt Y).transpose).transpose * (mt Y * (mt Y).transpose)) := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, hW]
      have : (mt Y).transpose * mt Y * ((mt Y).transpose * mt Y) = (mt Y).transpose * (mt Y * (mt Y).transpose * mt Y) := by simp only [Matrix.mul_assoc]
      rw [this, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [this, ← Polar.norm_sq_trace, Polar.norm_sq]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mt_gram]
  have t := mt_trace un
  rw [← hW] at t
  rw [Polar.norm_sq_trace, Matrix.transpose_sub, Ws, Matrix.transpose_smul, Matrix.transpose_one, sub_mul, mul_sub, mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, a]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.trace_smul, t, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  push_cast; ring

theorem split3 (P S T : Matrix (Fin 3) (Fin 3) ℝ) : P * T * P + P * ((S - T) * P) = P * S * P := by
  rw [Matrix.sub_mul, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc]; abel
set_option maxHeartbeats 2000000 in
/-- **The theorem of a tube.** -/
theorem tube {X : Config} {D : Chart} (hD : frmK D = true) (cD : Ch X D) {N A g2 n2 : ℕ} (t : tuK D N A g2 n2 = true) {T0 RB k0 : ℕ} (h0 : idK T0 = true) {ga nu dY dF b x x1 x2 : ℝ}
    (q1 : (g2 : ℝ) / (3 * 2 ^ 60) ^ 2 ≤ (ga - 1 / 2 ^ 50) ^ 2) (q1' : 0 ≤ ga - 1 / 2 ^ 50) (q1'' : ga ≤ 1) (q2 : (n2 : ℝ) / (19 * 2 ^ 30) ^ 2 ≤ (nu - 1 / 2 ^ 22) ^ 2) (q2' : 0 ≤ nu - 1 / 2 ^ 22) (q2'' : nu ≤ 1 / 2)
    (q3 : (RB : ℝ) / 2 ^ 40 + 19 - 361 / 3 ≤ dY ^ 2) (q3' : 0 ≤ dY) (q4 : 16 - (k0 : ℝ) / (3 * 2 ^ 39) + 342 * ((1 / 2 + 1 / 2 ^ 11) / 98304) + 1 / 2 ^ 13 ≤ dF)
    (hb : dY + dF + ga ≤ b) (h1 : 0 < 1 - ga / (19 / 3) - 31 * nu) (hx : b ≤ x * (1 - ga / (19 / 3) - 31 * nu)) (h2 : 0 < 2 - ((19 / 3)⁻¹ + nu) * x) (hx1 : b ≤ x1 * (2 - ((19 / 3)⁻¹ + nu) * x))
    (h3 : 0 < 2 - ((19 / 3)⁻¹ + nu) * x1) (hx2 : b ≤ x2 * (2 - ((19 / 3)⁻¹ + nu) * x1)) (fin : dF + ((19 / 3)⁻¹ + nu) * x2 ^ 2 ≤ r2 D)
    {Y : Config} (m : Min X Y) (bal : InB T0 RB Y) (h : tf A Y < -(k0 : ℝ) / 2 ^ 24) : Good X Y := by
  unfold tuK at t
  rw [and_iff', and_iff', and_iff', and_iff'] at t
  obtain ⟨⟨t1, t2, t3⟩, t4, t5⟩ := t
  -- the alignment
  obtain ⟨U, hU, hs, hp, -⟩ := CAP.Slab.Align.exists_align (fun i => (Y i).ofLp) (fun i => (cen D i).ofLp)
  let Q := CAP.Slab.Align.orthEquiv hU
  let Z : Config := fun i => Q (Y i)
  have mZ : Min X Z := m.map Q
  have in_eq : ∀ i j, ⟪Z i, Z j⟫ = ⟪Y i, Y j⟫ := fun i j => Q.inner_map_map _ _
  set C := mt (cen D) with hC
  set Zm := mt Z with hZ
  have cu : ∀ i, ‖cen D i‖ = 1 := cen_unit hD
  set P := C.transpose * Zm with hP
  have Pe : ∀ k l, P k l = CAP.Slab.Align.alignS (fun i => (Y i).ofLp) (fun i => (cen D i).ofLp) U l k := fun k l => by
    rw [hP, Matrix.mul_apply]
    unfold CAP.Slab.Align.alignS
    exact sum_congr rfl fun i _ => by rw [Matrix.transpose_apply, mul_comm]; rfl
  have Ps : P.transpose = P := by ext k l; rw [Matrix.transpose_apply, Pe, Pe]; exact hs _ _
  have Pp : ∀ u : Fin 3 → ℝ, 0 ≤ ∑ k, ∑ l, u k * u l * P k l := fun u => by
    refine (hp u).trans (le_of_eq (sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_)); rw [Pe]; rw [hs]
  set G := C.transpose * C with hG
  have Gs : G.transpose = G := by rw [hG, Matrix.transpose_mul, Matrix.transpose_transpose]
  have tG : Matrix.trace G = 19 := mt_trace cu
  have tW : Matrix.trace (Zm.transpose * Zm) = 19 := mt_trace mZ.unit
  -- the matrix `G`
  have Ge : ∀ k l : Fin 3, |G k l - (gG D k l : ℝ) / 2 ^ 60| ≤ 19 / 2 ^ 60 := fun k l => by
    have e1 : G k l = ∑ i : Label, (fm D i 2 k : ℝ) * fm D i 2 l / (nr D i * nr D i) := by
      rw [hG, Matrix.mul_apply]
      exact sum_congr rfl fun i _ => by
        show CAP.Quartic.V.ctr D i k * CAP.Quartic.V.ctr D i l = _
        unfold CAP.Quartic.V.ctr fr; field_simp
    have e2 : (gG D k l : ℝ) = ∑ i : Label, (K.dv (im (of (2 ^ 60)) (im (fm D i 2 k) (fm D i 2 l))) (Nat.mul (nr D i) (nr D i)) : ℝ) := by
      unfold gG; rw [si_eq, Int.cast_sum, sum_range]
    rw [e1, e2, sum_div, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _i : Label, (1 : ℝ) / 2 ^ 60 := sum_le_sum fun i _ => by
          have n0 : 0 < nr D i := by exact_mod_cast (fr_orth hD i.isLt).1
          have n0' : (0 : ℝ) < nr D i := by exact_mod_cast n0
          have := dv_err (im (of (2 ^ 60)) (im (fm D i 2 k) (fm D i 2 l))) (m := Nat.mul (nr D i) (nr D i)) (Nat.mul_pos n0 n0)
          rw [im_eq, im_eq, CAP.Slab.K.of_eq, show ((Nat.mul (nr D i) (nr D i) : ℕ) : ℝ) = (nr D i : ℝ) * nr D i from Nat.cast_mul _ _] at this
          have e : (fm D i 2 k : ℝ) * fm D i 2 l / (nr D i * nr D i) - (K.dv ((((2 ^ 60 : ℕ) : ℤ)) * (fm D i 2 k * fm D i 2 l)) (Nat.mul (nr D i) (nr D i)) : ℝ) / 2 ^ 60 =
              -(((K.dv ((((2 ^ 60 : ℕ) : ℤ)) * (fm D i 2 k * fm D i 2 l)) (Nat.mul (nr D i) (nr D i)) : ℝ) - ((((((2 ^ 60 : ℕ) : ℤ)) * (fm D i 2 k * fm D i 2 l) : ℤ)) : ℝ) / (nr D i * nr D i)) / 2 ^ 60) := by
            push_cast; field_simp; ring
          rw [im_eq, im_eq, CAP.Slab.K.of_eq, e, abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 60)]
          exact div_le_div_of_nonneg_right this (by positivity)
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  let Ga : Matrix (Fin 3) (Fin 3) ℝ := fun k l => (gG D k l : ℝ) / 2 ^ 60
  have Gd : ‖G - Ga‖ ≤ 1 / 2 ^ 50 := (norm_le_entries (by positivity) fun k l => Ge k l).trans (by norm_num)
  have Gg : ‖G - (19 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)‖ ≤ ga := by
    have a : ‖Ga - (19 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)‖ ≤ ga - 1 / 2 ^ 50 := by
      refine le_of_sq (le_trans ?_ q1) q1'
      have t2 : ((sn 3 fun k => sn 3 fun l => Nat.pow (ab (is (im (of 3) (gG D k l)) (cond (Nat.beq k l) (of (19 * 2 ^ 60)) (of 0)))) 2 : ℕ) : ℝ) ≤ g2 := by exact_mod_cast Nat.le_of_ble_eq_true t2
      rw [le_div_iff₀ (by positivity)]
      refine le_trans (le_of_eq ?_) t2
      rw [Polar.norm_sq, sn_eq, Nat.cast_sum, sum_range, sum_mul]
      refine sum_congr rfl fun k _ => ?_
      rw [sn_eq, Nat.cast_sum, sum_range, sum_mul]
      refine sum_congr rfl fun l _ => ?_
      rw [natAbs_sq, is_eq, im_eq, cond_beq, Matrix.sub_apply, Matrix.smul_apply, one_apply', smul_eq_mul]
      simp only [Ga, CAP.Slab.K.of_eq]
      split_ifs <;> push_cast <;> ring
    have : G - (19 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = (G - Ga) + (Ga - (19 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by abel
    rw [this]; exact (norm_add_le _ _).trans (by linarith)
  -- the inverse
  let Na : Matrix (Fin 3) (Fin 3) ℝ := fun k l => (mo N k l : ℝ) / 2 ^ 30
  have Nn : ‖Na - (19 / 3 : ℝ)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ)‖ ≤ nu - 1 / 2 ^ 22 := by
    refine le_of_sq (le_trans ?_ q2) q2'
    have t3 : ((sn 3 fun k => sn 3 fun l => Nat.pow (ab (is (im (of 19) (mo N k l)) (cond (Nat.beq k l) (of (3 * 2 ^ 30)) (of 0)))) 2 : ℕ) : ℝ) ≤ n2 := by exact_mod_cast Nat.le_of_ble_eq_true t3
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) t3
    rw [Polar.norm_sq, sn_eq, Nat.cast_sum, sum_range, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [sn_eq, Nat.cast_sum, sum_range, sum_mul]
    refine sum_congr rfl fun l _ => ?_
    rw [natAbs_sq, is_eq, im_eq, cond_beq, Matrix.sub_apply, Matrix.smul_apply, one_apply', smul_eq_mul]
    simp only [Na, CAP.Slab.K.of_eq]
    split_ifs <;> push_cast <;> ring
  have o2 : ‖(19 / 3 : ℝ)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ)‖ ≤ 1 / 2 := by
    refine le_of_sq ?_ (by norm_num)
    rw [Polar.norm_sq_trace, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]; norm_num
  have N1 : ‖Na‖ ≤ 1 := by
    have : Na = (Na - (19 / 3 : ℝ)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) + (19 / 3 : ℝ)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by abel
    rw [this]; refine (norm_add_le _ _).trans ?_
    have : (0 : ℝ) < 1 / 2 ^ 22 := by positivity
    linarith
  have Ne : ∀ k l, |Na k l| ≤ 1 := fun k l => by
    refine le_trans ?_ N1
    refine le_of_sq ?_ (norm_nonneg _)
    rw [sq_abs, Polar.norm_sq]
    exact (single_le_sum (f := fun l => Na k l ^ 2) (fun l _ => sq_nonneg _) (mem_univ l)).trans (single_le_sum (f := fun k => ∑ l, Na k l ^ 2) (fun k _ => sum_nonneg fun l _ => sq_nonneg _) (mem_univ k))
  have GN : ∀ k l, |(G * Na - 1) k l| ≤ 1 / 2 ^ 26 := fun k l => by
    have t4 := abs_le_of_ble (allN_iff.mp (allN_iff.mp t4 k k.isLt) l l.isLt)
    rw [is_eq, i3_eq, cond_beq] at t4
    simp only [im_eq, CAP.Slab.K.of_eq] at t4
    have e : (G * Na - 1) k l = (((gG D k 0 * mo N 0 l + gG D k 1 * mo N 1 l + gG D k 2 * mo N 2 l - (if (k : ℕ) = l then ((2 ^ 90 : ℕ) : ℤ) else ((0 : ℕ) : ℤ)) : ℤ)) : ℝ) / 2 ^ 90 + ∑ j, (G k j - Ga k j) * Na j l := by
      rw [Matrix.sub_apply, Matrix.mul_apply, one_apply', Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [Ga, Na, show ((0 : Fin 3) : ℕ) = 0 from rfl, show ((1 : Fin 3) : ℕ) = 1 from rfl, show ((2 : Fin 3) : ℕ) = 2 from rfl]
      split_ifs <;> push_cast <;> ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have a : |∑ j, (G k j - Ga k j) * Na j l| ≤ 57 / 2 ^ 60 := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ _j : Fin 3, (19 : ℝ) / 2 ^ 60 := sum_le_sum fun j _ => by rw [abs_mul]; exact (mul_le_mul (Ge k j) (Ne j l) (abs_nonneg _) (by positivity)).trans (by rw [mul_one])
        _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
    have c := div_le_div_of_nonneg_right t4 (by positivity : (0 : ℝ) ≤ 2 ^ 90)
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 90)]
    refine (add_le_add c a).trans ?_
    push_cast; norm_num
  obtain ⟨Nx, Nx1, Nxs, Nxd⟩ := inverse Gs GN N1
  have Nxn : ‖Nx - (19 / 3 : ℝ)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ)‖ ≤ nu := by
    have : Nx - (19 / 3 : ℝ)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) = (Nx - Na) + (Na - (19 / 3 : ℝ)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by abel
    rw [this]; exact (norm_add_le _ _).trans (by linarith)
  -- the balance
  have hW : ‖Zm.transpose * Zm - (19 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)‖ ≤ dY := by
    refine le_of_sq (le_trans ?_ q3) q3'
    rw [hZ, mt_bal mZ.unit]
    have b1 : ∑ i : Label, ∑ j : Label, (⟪Y i, Y j⟫ - (tb 19 T0 i j : ℝ) / 2 ^ 20) ^ 2 ≤ (RB : ℝ) / 2 ^ 40 := bal
    have b2 : ∀ i j : Label, ⟪Z i, Z j⟫ ^ 2 = (⟪Y i, Y j⟫ - (tb 19 T0 i j : ℝ) / 2 ^ 20) ^ 2 + if i = j then 1 else 0 := fun i j => by
      have := ieq_iff.mp (allN_iff.mp (allN_iff.mp h0 i i.isLt) j j.isLt)
      rw [cond_beq] at this
      rw [in_eq, this]
      by_cases q : i = j
      · subst q; rw [if_pos rfl, if_pos rfl, real_inner_self_eq_norm_sq, m.unit, CAP.Slab.K.of_eq]; norm_num
      · rw [if_neg fun h => q (Fin.ext h), if_neg q, CAP.Slab.K.of_eq]; norm_num
    have b3 : ∑ i : Label, ∑ j : Label, ⟪Z i, Z j⟫ ^ 2 = ∑ i : Label, ∑ j : Label, (⟪Y i, Y j⟫ - (tb 19 T0 i j : ℝ) / 2 ^ 20) ^ 2 + 19 := by
      simp only [b2, sum_add_distrib, sum_ite_eq, mem_univ, if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
    rw [b3]; linarith
  -- the linear function
  have hF : 19 - Matrix.trace (P * Nx * P) ≤ dF := by
    have PN : ‖P‖ ≤ 19 := by
      have c1 : ‖C‖ ^ 2 = 19 := by rw [Polar.norm_sq_trace, ← hG, tG]
      have c2 : ‖Zm‖ ^ 2 = 19 := by rw [Polar.norm_sq_trace, tW]
      refine (Matrix.frobenius_norm_mul _ _).trans ?_
      rw [Matrix.frobenius_norm_transpose]
      linarith [show ‖C‖ * ‖Zm‖ = (‖C‖ ^ 2 + ‖Zm‖ ^ 2 - (‖C‖ - ‖Zm‖) ^ 2) / 2 by ring, sq_nonneg (‖C‖ - ‖Zm‖)]
    have e1 : Matrix.trace (P * Nx * P) = Matrix.trace (P * Na * P) + Matrix.trace (P * ((Nx - Na) * P)) := by
      rw [← Matrix.trace_add, split3]
    have e2 : |Matrix.trace (P * ((Nx - Na) * P))| ≤ 361 / 2 ^ 22 := by
      have := Polar.trace_le P ((Nx - Na) * P)
      rw [Ps] at this
      refine this.trans ?_
      have c := (Matrix.frobenius_norm_mul (Nx - Na) P).trans (mul_le_mul Nxd PN (norm_nonneg _) (by positivity))
      refine (mul_le_mul PN c (norm_nonneg _) (by norm_num)).trans (le_of_eq (by ring))
    let q : Matrix Label Label ℝ := C * Na * C.transpose
    have e3 : Matrix.trace (P * Na * P) = ∑ i, ∑ j, q i j * ⟪Y i, Y j⟫ := by
      have a : P * Na * P = Zm.transpose * (q * Zm) := by
        nth_rewrite 1 [← Ps]
        rw [hP, Matrix.transpose_mul, Matrix.transpose_transpose]
        simp only [q, Matrix.mul_assoc]
      rw [a, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.trace]
      refine sum_congr rfl fun i _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
      exact sum_congr rfl fun j _ => by rw [mt_gram, in_eq, real_inner_comm]
    have e4 : ∑ i, q i i = 3 + ∑ k, (G * Na - 1) k k := by
      have : ∑ i, q i i = Matrix.trace (G * Na) := by
        show Matrix.trace q = _
        simp only [q]; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← hG]
      rw [this, Matrix.trace]
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, sum_sub_distrib, Matrix.diag_apply, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
    have e5 : -(3 / 2 ^ 26) ≤ ∑ k, (G * Na - 1) k k := by
      have := (abs_sum_le_sum_abs (fun k => (G * Na - 1) k k) univ).trans (sum_le_sum fun k _ => GN k k)
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      have := (abs_le.mp this).1
      push_cast at this; linarith
    have e6 : ∀ i j : Label, i ≠ j → |q i j + (tb 19 A i j : ℝ) / 98304| ≤ (1 / 2 + 1 / 2 ^ 11) / 98304 := fun i j ne => by
      have t5 := allN_iff.mp (allN_iff.mp t5 i i.isLt) j j.isLt
      rw [or_iff'] at t5
      rcases t5 with t5 | t5
      · exact absurd (Fin.ext (Nat.eq_of_beq_eq_true t5)) ne
      rw [frcN_eq'] at t5
      have t5 := Nat.le_of_ble_eq_true t5
      have n1 : (0 : ℝ) < nr D i := (fr_orth hD i.isLt).1
      have n2 : (0 : ℝ) < nr D j := (fr_orth hD j.isLt).1
      set z : ℤ := ia (im (tb 19 A i j) (of (Nat.mul (Nat.mul (nr D i) (nr D j)) (2 ^ 30)))) (im (of 98304) (i3 fun k => i3 fun l => im (im (fm D i 2 k) (mo N k l)) (fm D j 2 l))) with hz
      have zr : (z : ℝ) = (q i j + (tb 19 A i j : ℝ) / 98304) * (98304 * (nr D i * nr D j * 2 ^ 30)) := by
        have qe : q i j = ∑ l : Fin 3, (∑ k : Fin 3, (fm D i 2 k : ℝ) / nr D i * ((mo N k l : ℝ) / 2 ^ 30)) * ((fm D j 2 l : ℝ) / nr D j) := by
          simp only [q]; rw [Matrix.mul_apply]
          refine sum_congr rfl fun l _ => ?_
          rw [Matrix.mul_apply]; rfl
        rw [qe, hz, ia_eq, im_eq, im_eq, i3_eq]
        simp only [i3_eq, im_eq, CAP.Slab.K.of_eq, Fin.sum_univ_three, show ((0 : Fin 3) : ℕ) = 0 from rfl, show ((1 : Fin 3) : ℕ) = 1 from rfl, show ((2 : Fin 3) : ℕ) = 2 from rfl]
        rw [show (Nat.mul (Nat.mul (nr D i) (nr D j)) (2 ^ 30)) = nr D i * nr D j * 2 ^ 30 from rfl]
        push_cast
        field_simp
        ring
      have t5 : 2 * |(z : ℝ)| ≤ (nr D i : ℝ) * nr D j * (2 ^ 30 + 2 ^ 20) := by
        have : ((Nat.mul 2 (ab z) : ℕ) : ℝ) ≤ ((Nat.mul (Nat.mul (nr D i) (nr D j)) (2 ^ 30 + 2 ^ 20) : ℕ) : ℝ) := by exact_mod_cast t5
        rw [show Nat.mul 2 (ab z) = 2 * ab z from rfl, show Nat.mul (Nat.mul (nr D i) (nr D j)) (2 ^ 30 + 2 ^ 20) = nr D i * nr D j * (2 ^ 30 + 2 ^ 20) from rfl, Nat.cast_mul, ab_eq, Nat.cast_natAbs, Int.cast_abs] at this
        push_cast at this; norm_num at this ⊢; exact this
      rw [zr, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 98304 * (nr D i * nr D j * 2 ^ 30))] at t5
      rw [le_div_iff₀ (by norm_num)]
      have np : (0 : ℝ) < nr D i * nr D j := mul_pos n1 n2
      refine le_of_mul_le_mul_right ?_ np
      norm_num at t5 ⊢; nlinarith
    have e7 : -(tf A Y / 98304) - 342 * ((1 / 2 + 1 / 2 ^ 11) / 98304) + (3 - 3 / 2 ^ 26) ≤ ∑ i, ∑ j, q i j * ⟪Y i, Y j⟫ := by
      have a : ∀ i j : Label, (if i = j then q i i else 0) - (if i = j then 0 else (tb 19 A i j : ℝ) * ⟪Y i, Y j⟫) / 98304 - (if i = j then 0 else (1 / 2 + 1 / 2 ^ 11) / 98304) ≤ q i j * ⟪Y i, Y j⟫ := fun i j => by
        by_cases c : i = j
        · subst c; rw [if_pos rfl, if_pos rfl, if_pos rfl, real_inner_self_eq_norm_sq, m.unit]; norm_num
        · rw [if_neg c, if_neg c, if_neg c]
          have a1 := e6 i j c
          have a2 := abs_real_inner_le_norm (Y i) (Y j)
          rw [m.unit, m.unit, mul_one] at a2
          have a3 : |(q i j + (tb 19 A i j : ℝ) / 98304) * ⟪Y i, Y j⟫| ≤ (1 / 2 + 1 / 2 ^ 11) / 98304 := by
            rw [abs_mul]; exact (mul_le_mul a1 a2 (abs_nonneg _) (by positivity)).trans (by rw [mul_one])
          have a4 := (abs_le.mp a3).1
          linarith [show (q i j + (tb 19 A i j : ℝ) / 98304) * ⟪Y i, Y j⟫ = q i j * ⟪Y i, Y j⟫ + (tb 19 A i j : ℝ) * ⟪Y i, Y j⟫ / 98304 by ring]
      refine le_trans ?_ (sum_le_sum fun i _ => sum_le_sum fun j _ => a i j)
      simp only [sum_sub_distrib, sum_ite_eq, mem_univ, if_true, ← sum_div]
      have s1 : ∑ i : Label, ∑ j : Label, (if i = j then (0 : ℝ) else (1 / 2 + 1 / 2 ^ 11) / 98304) = 342 * ((1 / 2 + 1 / 2 ^ 11) / 98304) := by
        have : ∀ i j : Label, (if i = j then (0 : ℝ) else (1 / 2 + 1 / 2 ^ 11) / 98304) = (1 / 2 + 1 / 2 ^ 11) / 98304 - if i = j then (1 / 2 + 1 / 2 ^ 11) / 98304 else 0 := fun i j => by split_ifs <;> ring
        simp only [this, sum_sub_distrib, sum_ite_eq, mem_univ, if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
      rw [s1, e4]
      unfold tf; linarith
    rw [e1, e3]
    have e8 := (abs_le.mp e2).1
    have e9 : tf A Y / 98304 ≤ -((k0 : ℝ) / (3 * 2 ^ 39)) := by
      have := div_le_div_of_nonneg_right h.le (by norm_num : (0 : ℝ) ≤ 98304)
      refine this.trans (le_of_eq ?_); ring
    have e10 : (361 : ℝ) / 2 ^ 22 + 3 / 2 ^ 26 ≤ 1 / 2 ^ 13 := by norm_num
    linarith
  have key := Polar.polar (g := 19 / 3) (by norm_num) Nx1 Nxs Ps Pp tG tW hW hF Gg Nxn hb h1 ?_ hx h2 hx1 h3 hx2
  · rw [hZ, hC, mt_dist] at key
    exact (cD Z mZ (key.trans fin)).of_map
  · have : G = (G - (19 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) + (19 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by abel
    show ‖G‖ ≤ 12
    rw [this]; refine (norm_add_le _ _).trans ?_
    have o3 : ‖(19 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)‖ ≤ 11 := by
      refine le_of_sq ?_ (by norm_num)
      rw [Polar.norm_sq_trace, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]; norm_num
    linarith
end N19.Near
