import N19.Local.Chart

/-! # The local theorem of a chart -/
noncomputable section
namespace N19.Near
open Finset CAP.Face CaseGeometry N19.Hull CAP.Quartic
open CAP.Quartic.K hiding dv
open CAP.Quartic.V
open CAP.Face.K (allN sl)
open CAP.Slab.K (is im ia ab of i3 rd tb sn is_eq im_eq ia_eq ab_eq i3_eq)
open scoped RealInnerProductSpace

/-- **The chart `D` is treated**: every minimizer in the ball around its centre is the reference configuration. -/
def Ch (X : Config) (D : Chart) : Prop := ∀ Y, Min X Y → ∑ i, ‖Y i - cen D i‖ ^ 2 ≤ r2 D → Good X Y
theorem Good.of_map {X Y : Config} (Q : V ≃ₗᵢ[ℝ] V) (h : Good X fun i => Q (Y i)) : Good X Y := by
  obtain ⟨π, R, h⟩ := h
  exact ⟨π, Q.trans R, h⟩

theorem size_eq {D : Chart} (hD : frmK D = true) {Y : Config} (un : ∀ i, ‖Y i‖ = 1) : ∑ i ∈ range 19, 2 * (1 - zt D (ex Y) i 2) = ∑ i, ‖Y i - cen D i‖ ^ 2 := by
  rw [sum_range]
  exact sum_congr rfl fun i _ => by rw [zt_two, unit_dist (un i) (cen_unit hD i)]
/-- **A configuration near the centre is in the chart.** -/
theorem chart_in {D : Chart} (hD : ChOk D) {e : ℕ} (he : 2 * r2 D ≤ ((e : ℝ) / 2 ^ 40) ^ 2) (t : rgA D e = true) {Y : Config} (un : ∀ i, ‖Y i‖ = 1) (sep : ∀ i j, i ≠ j → 131 / 200 ≤ ‖Y i - Y j‖)
    (al : ∀ k l : Fin 3, ∑ i, (Y i - cen D i) k * cen D i l = ∑ i, (Y i - cen D i) l * cen D i k) (dist : ∑ i, ‖Y i - cen D i‖ ^ 2 ≤ r2 D) :
    InChart D (ex Y) ∧ ∀ i j, i < j → j < 19 → |(lo D i j : ℝ)| ≤ 8192 ∧ |(hi D i j : ℝ)| ≤ 8192 := by
  have two : ∀ i j : Label, i ≠ j → ‖Y i - cen D i‖ ^ 2 + ‖Y j - cen D j‖ ^ 2 ≤ r2 D := fun i j ne => by
    refine le_trans ?_ dist
    rw [← sum_pair (f := fun i => ‖Y i - cen D i‖ ^ 2) ne]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have rg := fun (i j : ℕ) (h1 : i < j) (h2 : j < 19) =>
    have ne : (⟨i, h1.trans h2⟩ : Label) ≠ ⟨j, h2⟩ := fun e => absurd (congrArg Fin.val e) h1.ne
    rg_sound (i := ⟨i, h1.trans h2⟩) (j := ⟨j, h2⟩) hD.fr (allN_iff.mp (allN_iff.mp t j h2) i h1) un (sep _ _ ne) (two _ _ ne) he
  refine ⟨⟨fun i hi => by rw [ex_lt _ hi]; exact un _, (size_eq hD.fr un).trans_le dist, fun k l => ?_, fun i j h1 h2 => ?_⟩, fun i j h1 h2 => (rg i j h1 h2).2⟩
  · rw [sum_range, sum_range]
    simp only [ex_fin]
    have := al k l
    simp only [PiLp.sub_apply, cen_apply, sub_mul, sum_sub_distrib] at this
    have e : ∑ i : Fin 19, CAP.Quartic.V.ctr D i k * CAP.Quartic.V.ctr D i l = ∑ i : Fin 19, CAP.Quartic.V.ctr D i l * CAP.Quartic.V.ctr D i k := sum_congr rfl fun i _ => mul_comm _ _
    linarith
  · rw [ex_lt _ (h1.trans h2), ex_lt _ h2]; exact (rg i j h1 h2).1

theorem sum_pairs (f : ℕ → ℕ → ℝ) : ∑ j ∈ range 19, ∑ i ∈ range j, f i j = ∑ i : Fin 19, ∑ j : Fin 19, if i < j then f i j else 0 := by
  rw [sum_comm, sum_range]
  refine sum_congr rfl fun j _ => ?_
  have : ∑ i : Fin 19, (if i < j then f i j else 0) = ∑ i ∈ range 19, if i < j then f i j else 0 := (sum_range fun i => if i < j then f i j else 0).symm
  rw [this, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext i; have := j.isLt; simp only [mem_range, mem_filter]; omega
theorem en_three (Y : Config) : ∑ j ∈ range 19, ∑ i ∈ range j, 3 / ‖ex Y i - ex Y j‖ = 3 * CAP.Slab.en Y := by
  rw [sum_pairs (fun i j => 3 / ‖ex Y i - ex Y j‖), en_eq]
  unfold energy
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [ex_fin, ex_fin]
  split_ifs
  · rw [div_eq_mul_inv]
  · rw [mul_zero]

/-- **The energy in a chart**: a minimizer violates a condition of the certificate. -/
theorem chart_bound {X Y : Config} (m : Min X Y) {D : Chart} (hD : ChOk D) (h : InChart D (ex Y)) (hlh : ∀ i j, i < j → j < 19 → |(lo D i j : ℝ)| ≤ 8192 ∧ |(hi D i j : ℝ)| ≤ 8192)
    {G : Gn} {U : Ug} {Up : Un} (hG : GOk U) (hp : UOk Up) (hc : Cv G U 0 39) (ts : sizK D U.uX G.X = true) (tl : lnK D U.uA G.A = true) {w : ℕ}
    (hP : ∀ i j, i < j → j < 19 → ∃ (P : Pn) (c : ℕ), P.P = pn G.P i j ∧ pairA D Up w c i j P = true) {s s' W W' : ℝ} (hs : s ^ 2 = 1 / (2 ^ 40 * 2 ^ U.e)) (hs' : s' ^ 2 = 1 / (2 ^ 40 * 2 ^ Up.e))
    (hW1 : 1 ≤ W) (hW : 608 * r2 D ≤ (W - 1) ^ 2) (hW1' : 0 ≤ W' - 9 - 4 * r2 D) (hW' : 64 * r2 D ≤ (W' - 9 - 4 * r2 D) ^ 2) {en0 : ℝ} (hX : CAP.Slab.en X ≤ en0)
    (num : 3 * en0 < (G.E : ℝ) / 2 ^ 40 - (2 ^ U.t * s ^ 2 + 12 * s ^ 2 * 2 ^ (U.uC - 1)) * W ^ 4 - 171 * ((1 / 2 ^ 40 + 2 ^ Up.t * s' ^ 2 + 12 * s' ^ 2 * 2 ^ Up.s6 * 2 ^ w) * W' ^ 4)) :
    ∃ k, 1 ≤ k ∧ k < G.nc ∧ qz 39 (CAP.Quartic.V.dv 39 U.uX G.X k) (zg D (ex Y)) < 0 := by
  by_contra no
  push Not at no
  have hr : ∀ i j, i < j → j < 19 → 0 < ‖ex Y i - ex Y j‖ := fun i j h1 h2 => by
    rw [ex_lt _ (h1.trans h2), ex_lt _ h2]
    have := m.sep ⟨i, h1.trans h2⟩ ⟨j, h2⟩ fun e => absurd (congrArg Fin.val e) h1.ne
    linarith
  have := all_bound hD h hG hp hc ts tl hP hr no hlh hs hs' hW1 hW hW1' hW'
  rw [en_three] at this
  linarith [m.le]
/-- **The local theorem of a chart.** `core`: what follows if the condition `k` is violated. -/
theorem ch_of {X : Config} {D : Chart} (hD : ChOk D) {e : ℕ} (he : 2 * r2 D ≤ ((e : ℝ) / 2 ^ 40) ^ 2) (t : rgA D e = true)
    {G : Gn} {U : Ug} {Up : Un} (hG : GOk U) (hp : UOk Up) (hc : Cv G U 0 39) (ts : sizK D U.uX G.X = true) (tl : lnK D U.uA G.A = true) {w : ℕ}
    (hP : ∀ i j, i < j → j < 19 → ∃ (P : Pn) (c : ℕ), P.P = pn G.P i j ∧ pairA D Up w c i j P = true) {s s' W W' : ℝ} (hs : s ^ 2 = 1 / (2 ^ 40 * 2 ^ U.e)) (hs' : s' ^ 2 = 1 / (2 ^ 40 * 2 ^ Up.e))
    (hW1 : 1 ≤ W) (hW : 608 * r2 D ≤ (W - 1) ^ 2) (hW1' : 0 ≤ W' - 9 - 4 * r2 D) (hW' : 64 * r2 D ≤ (W' - 9 - 4 * r2 D) ^ 2) {en0 : ℝ} (hX : CAP.Slab.en X ≤ en0)
    (num : 3 * en0 < (G.E : ℝ) / 2 ^ 40 - (2 ^ U.t * s ^ 2 + 12 * s ^ 2 * 2 ^ (U.uC - 1)) * W ^ 4 - 171 * ((1 / 2 ^ 40 + 2 ^ Up.t * s' ^ 2 + 12 * s' ^ 2 * 2 ^ Up.s6 * 2 ^ w) * W' ^ 4))
    (core : ∀ Y, Min X Y → InChart D (ex Y) → ∑ a ∈ range 39, |zg D (ex Y) a| ≤ W → ∀ k, 1 ≤ k → k < G.nc → qz 39 (CAP.Quartic.V.dv 39 U.uX G.X k) (zg D (ex Y)) < 0 → Good X Y) : Ch X D := fun Y m d => by
  obtain ⟨Q, al, ds⟩ := CAP.Slab.Align.align_near (cen D) Y
  have m' := m.map Q
  obtain ⟨hin, hlh⟩ := chart_in hD he t m'.unit m'.sep al (ds.trans d)
  obtain ⟨k, k1, k2, neg⟩ := chart_bound m' hD hin hlh hG hp hc ts tl hP hs hs' hW1 hW hW1' hW' hX num
  exact (core _ m' hin (zg_sum hD hin hW1 hW) k k1 k2 neg).of_map

/-! ### A core around the centre of another chart -/
/-- a matrix: lanes of 64 bits, offset `2^63` -/
def mo (M a k : ℕ) : ℤ := rd 64 9223372036854775808 M (Nat.add (Nat.mul 3 a) k)
/-- **The test of a core**: its centre `C` is the image of the centre of the chart `A` (decimals `TA`) under the orthogonal matrix `M / n`, with the relabelling `g`; `h` is the inverse of `g`. -/
def coT (C TA M n : ℕ) (g h : List ℕ) : Bool :=
  and (and (Nat.blt 0 n) (allN 3 fun a => allN 3 fun b => ieq (i3 fun k => im (mo M a k) (mo M b k)) (cond (Nat.beq a b) (of (Nat.mul n n)) (of 0))))
    (and (allN 19 fun i => and (and (Nat.blt (sl g i) 19) (Nat.blt (sl h i) 19)) (and (Nat.beq (sl g (sl h i)) i) (Nat.beq (sl h (sl g i)) i)))
      (allN 19 fun i => allN 3 fun l => Nat.ble (ab (is (im (cT C i l) (of n)) (i3 fun k => im (mo M l k) (ft TA (sl g i) 2 k)))) (Nat.mul 8 n)))
theorem eE_ex {D : Chart} (hD : frmK D = true) (Y : Config) (C : ℕ) (i : Label) (l : Fin 3) : eE D (ex Y) C i l = Y i l - cC' C i l := by
  unfold eE
  rw [← zt_back hD i.isLt l, ex_fin]
theorem eE_sum {D : Chart} (hD : frmK D = true) (Y : Config) (C : ℕ) : ∑ i ∈ range 19, ∑ l ∈ range 3, eE D (ex Y) C i l ^ 2 = ∑ i : Label, ∑ l : Fin 3, (Y i l - cC' C i l) ^ 2 := by
  rw [sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_range]
  exact sum_congr rfl fun l _ => by rw [eE_ex hD]
theorem core_move {C TA M n : ℕ} {g h : List ℕ} (t : coT C TA M n g h = true) {A : Chart} (hA : ChOk A) (tA : ftK A TA = true) {Y : Config} {S : ℝ}
    (hS : ∑ i : Label, ∑ l : Fin 3, (Y i l - cC' C i l) ^ 2 ≤ S) (num : 1025 / 1024 * S + 1025 * (57 * (11 / 2 ^ 20) ^ 2) ≤ r2 A) :
    ∃ (π : Equiv.Perm Label) (Q : V ≃ₗᵢ[ℝ] V), ∑ a, ‖Q (Y (π a)) - cen A a‖ ^ 2 ≤ r2 A := by
  unfold coT at t
  rw [and_iff', and_iff', and_iff'] at t
  obtain ⟨⟨t0, t1⟩, t2, t3⟩ := t
  have n0 : 0 < n := Nat.le_of_ble_eq_true t0
  have n0' : (0 : ℝ) < n := by exact_mod_cast n0
  have h1 : ∀ i < 19, sl g i < 19 ∧ sl h i < 19 ∧ sl g (sl h i) = i ∧ sl h (sl g i) = i := fun i hi => by
    have := allN_iff.mp t2 i hi
    simp only [and_iff'] at this
    exact ⟨Nat.le_of_ble_eq_true this.1.1, Nat.le_of_ble_eq_true this.1.2, Nat.eq_of_beq_eq_true this.2.1, Nat.eq_of_beq_eq_true this.2.2⟩
  let O : Matrix (Fin 3) (Fin 3) ℝ := fun a k => (mo M a k : ℝ) / n
  have row : ∀ a b : Fin 3, ∑ k, O a k * O b k = if a = b then 1 else 0 := fun a b => by
    have t := ieq_iff.mp (allN_iff.mp (allN_iff.mp t1 a a.isLt) b b.isLt)
    rw [i3_eq, CAP.Slab.K.cond_beq] at t
    simp only [im_eq, CAP.Slab.K.of_eq] at t
    have t' : (mo M a 0 : ℝ) * mo M b 0 + mo M a 1 * mo M b 1 + mo M a 2 * mo M b 2 = if (a : ℕ) = b then (n : ℝ) * n else 0 := by
      have := congrArg (fun x : ℤ => (x : ℝ)) t
      push_cast at this
      rw [this]; split_ifs
      · rw [show Nat.mul n n = n * n from rfl]; push_cast; rfl
      · push_cast; rfl
    rw [Fin.sum_univ_three]
    have e : O a 0 * O b 0 + O a 1 * O b 1 + O a 2 * O b 2 = ((mo M a 0 : ℝ) * mo M b 0 + mo M a 1 * mo M b 1 + mo M a 2 * mo M b 2) / (n * n) := by
      show (mo M a 0 : ℝ) / n * ((mo M b 0 : ℝ) / n) + (mo M a 1 : ℝ) / n * ((mo M b 1 : ℝ) / n) + (mo M a 2 : ℝ) / n * ((mo M b 2 : ℝ) / n) = _
      field_simp
    rw [e, t']
    simp only [Fin.ext_iff]
    split_ifs
    · exact div_self (by positivity)
    · exact zero_div _
  have OO : O * O.transpose = 1 := by
    ext a b; rw [Matrix.mul_apply, Matrix.one_apply]; exact row a b
  have hO : O.transpose ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]; exact mul_eq_one_comm.mp OO
  have col : ∀ k l : Fin 3, ∑ a, O a k * O a l = if k = l then 1 else 0 := fun k l => by
    have c := mul_eq_one_comm.mp OO
    have := congrFun (congrFun c k) l
    rw [Matrix.mul_apply, Matrix.one_apply] at this; exact this
  let Q := CAP.Slab.Align.orthEquiv hO
  have Qa : ∀ (y : V) (k : Fin 3), Q y k = ∑ l, O l k * y l := fun y k => rfl
  let π : Equiv.Perm Label :=
    { toFun := fun a => ⟨sl h a.val, (h1 _ a.isLt).2.1⟩
      invFun := fun i => ⟨sl g i.val, (h1 _ i.isLt).1⟩
      left_inv := fun a => Fin.ext (h1 _ a.isLt).2.2.1
      right_inv := fun i => Fin.ext (h1 _ i.isLt).2.2.2 }
  refine ⟨π, Q, ?_⟩
  have key : ∀ (y : V) (c : Fin 3 → ℝ), ∑ k, (Q y k - c k) ^ 2 = ∑ l, (y l - ∑ k, O l k * c k) ^ 2 := fun y c => by
    have c00 := col 0 0
    have c01 := col 0 1
    have c02 := col 0 2
    have c11 := col 1 1
    have c12 := col 1 2
    have c22 := col 2 2
    have r00 := row 0 0
    have r01 := row 0 1
    have r02 := row 0 2
    have r11 := row 1 1
    have r12 := row 1 2
    have r22 := row 2 2
    simp only [Fin.sum_univ_three, Fin.isValue, if_true, show ((0 : Fin 3) = 1) = False by decide, show ((0 : Fin 3) = 2) = False by decide, show ((1 : Fin 3) = 2) = False by decide, if_false] at c00 c01 c02 c11 c12 c22 r00 r01 r02 r11 r12 r22
    simp only [Qa, Fin.sum_univ_three]
    linear_combination (y 0 ^ 2) * r00 + (y 1 ^ 2) * r11 + (y 2 ^ 2) * r22 + (2 * y 0 * y 1) * r01 + (2 * y 0 * y 2) * r02 + (2 * y 1 * y 2) * r12 - (c 0 ^ 2) * c00 - (c 1 ^ 2) * c11 - (c 2 ^ 2) * c22 -
      (2 * c 0 * c 1) * c01 - (2 * c 0 * c 2) * c02 - (2 * c 1 * c 2) * c12
  have small : ∀ (i : Label) (l : Fin 3), |cC' C i l - ∑ k, O l k * cen A (π.symm i) k| ≤ 11 / 2 ^ 20 := fun i l => by
    have t := Nat.le_of_ble_eq_true (allN_iff.mp (allN_iff.mp t3 i i.isLt) l l.isLt)
    have gi := (h1 _ i.isLt).1
    rw [ab_eq, is_eq, im_eq, CAP.Slab.K.of_eq, i3_eq] at t
    simp only [im_eq] at t
    have t : |cT C i l * (n : ℤ) - (mo M l 0 * ft TA (sl g i) 2 0 + mo M l 1 * ft TA (sl g i) 2 1 + mo M l 2 * ft TA (sl g i) 2 2)| ≤ ((8 * n : ℕ) : ℤ) := by
      rw [← Int.natCast_natAbs]; exact_mod_cast t
    have t : |(cT C i l : ℝ) * n - (mo M l 0 * ft TA (sl g i) 2 0 + mo M l 1 * ft TA (sl g i) 2 1 + mo M l 2 * ft TA (sl g i) 2 2)| ≤ 8 * n := by exact_mod_cast t
    have near : ∀ k : Fin 3, |CAP.Quartic.V.ctr A (sl g i) k - fR TA (sl g i) 2 k| ≤ 1 / 2 ^ 20 := fun k => ft_near hA tA gi (by norm_num) k.isLt
    have one : ∀ k : Fin 3, |O l k| ≤ 1 := fun k => by
      have r := row l l
      rw [if_pos rfl] at r
      have := single_le_sum (f := fun k => O l k * O l k) (fun k _ => mul_self_nonneg _) (mem_univ k)
      rw [r] at this
      exact abs_le_of_sq_le_sq (by nlinarith) zero_le_one
    have a : cC' C i l - ∑ k, O l k * cen A (π.symm i) k = ((cT C i l : ℝ) * n - (mo M l 0 * ft TA (sl g i) 2 0 + mo M l 1 * ft TA (sl g i) 2 1 + mo M l 2 * ft TA (sl g i) 2 2)) / (n * 2 ^ 20) -
        ∑ k, O l k * (CAP.Quartic.V.ctr A (sl g i) k - fR TA (sl g i) 2 k) := by
      have : ∀ k, cen A (π.symm i) k = CAP.Quartic.V.ctr A (sl g i) k := fun k => rfl
      simp only [this, Fin.sum_univ_three]
      unfold cC' fR
      simp only [O]
      field_simp
      simp only [show ((0 : Fin 3) : ℕ) = 0 from rfl, show ((1 : Fin 3) : ℕ) = 1 from rfl, show ((2 : Fin 3) : ℕ) = 2 from rfl]
      ring
    rw [a]
    refine (abs_sub _ _).trans ?_
    have b1 : |((cT C i l : ℝ) * n - (mo M l 0 * ft TA (sl g i) 2 0 + mo M l 1 * ft TA (sl g i) 2 1 + mo M l 2 * ft TA (sl g i) 2 2)) / (n * 2 ^ 20)| ≤ 8 / 2 ^ 20 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < n * 2 ^ 20), div_le_div_iff₀ (by positivity) (by positivity)]
      calc _ ≤ 8 * (n : ℝ) * 2 ^ 20 := mul_le_mul_of_nonneg_right t (by positivity)
        _ = _ := by ring
    have b2 : |∑ k, O l k * (CAP.Quartic.V.ctr A (sl g i) k - fR TA (sl g i) 2 k)| ≤ 3 / 2 ^ 20 := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ _k : Fin 3, (1 : ℝ) / 2 ^ 20 := sum_le_sum fun k _ => by rw [abs_mul]; exact (mul_le_mul (one k) (near k) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
        _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
    linarith [show (11 : ℝ) / 2 ^ 20 = 8 / 2 ^ 20 + 3 / 2 ^ 20 by norm_num]
  have e1 : ∑ a, ‖Q (Y (π a)) - cen A a‖ ^ 2 = ∑ i : Label, ∑ l : Fin 3, ((Y i l - cC' C i l) + (cC' C i l - ∑ k, O l k * cen A (π.symm i) k)) ^ 2 := by
    rw [← Equiv.sum_comp π fun i : Label => ∑ l : Fin 3, ((Y i l - cC' C i l) + (cC' C i l - ∑ k, O l k * cen A (π.symm i) k)) ^ 2]
    refine sum_congr rfl fun a _ => ?_
    rw [sq_three, Equiv.symm_apply_apply]
    simp only [PiLp.sub_apply, sub_add_sub_cancel]
    exact key (Y (π a)) fun k => cen A a k
  rw [e1]
  refine le_trans ?_ num
  have sp := split_sq (univ : Finset (Label × Fin 3)) (fun x => Y x.1 x.2 - cC' C x.1 x.2) fun x => cC' C x.1 x.2 - ∑ k, O x.2 k * cen A (π.symm x.1) k
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at sp
  refine sp.trans (add_le_add (mul_le_mul_of_nonneg_left hS (by norm_num)) (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  calc _ ≤ ∑ _i : Label, ∑ _l : Fin 3, ((11 : ℝ) / 2 ^ 20) ^ 2 := sum_le_sum fun i _ => sum_le_sum fun l _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (small i l) 2
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
/-- **A violated condition around the centre of a treated chart.** -/
theorem core_ball {X : Config} {D : Chart} (hD : ChOk D) {T : ℕ} (tT : ftK D T = true) {K : Core} {eta : ℝ} (hK : CoOk D K eta) (l1 : K.la = 4096) (e1 : K.e1 = 0) {u XX k : ℕ} (tc : coreK T K u XX k = true)
    {W : ℝ} {A : Chart} (hA : ChOk A) {TA : ℕ} (tA : ftK A TA = true) {M n : ℕ} {g h : List ℕ} (t : coT K.C TA M n g h = true) (cA : Ch X A)
    (num : 1025 / 1024 * (1025 / 1024 * ((K.rb : ℝ) / 2 ^ 30 + W ^ 2 / 2 ^ 24) + 1025 * (513 / 2 ^ 40) + eta * r2 D) + 1025 * (57 * (11 / 2 ^ 20) ^ 2) ≤ r2 A)
    {Y : Config} (m : Min X Y) (hin : InChart D (ex Y)) (hW : ∑ a ∈ range 39, |zg D (ex Y) a| ≤ W) (neg : qz 39 (CAP.Quartic.V.dv 39 u XX k) (zg D (ex Y)) < 0) : Good X Y := by
  have b := ball_close hD hin tT hK l1 e1 tc neg hW
  rw [eE_sum hD.fr] at b
  obtain ⟨π, Q, d⟩ := core_move t hA tA b num
  exact ((cA _ ((m.perm π).map Q) d).of_map (Y := fun a => Y (π a))).of_perm
end N19.Near
