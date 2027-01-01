import N19.Local.ChartBound
import CAP.Quartic.Polar

/-! # A core that is a region of the inner products -/
noncomputable section
namespace N19.Near
open Finset CAP.Face CaseGeometry N19.Hull CAP.Quartic
open CAP.Quartic.K hiding dv
open CAP.Quartic.V
open CAP.Face.K (allN sl)
open CAP.Slab.K (is im ia ab of i3 rd tb sn is_eq im_eq ia_eq ab_eq i3_eq)
open scoped RealInnerProductSpace
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

/-- the entries of `cᵀ c`, unit `2^-40` -/
def qC (C k l : ℕ) : ℤ := CAP.Slab.K.si 19 fun i => im (cT C i k) (cT C i l)
/-- twice the largest sum of a row is at most `la / 2^12` -/
def gsK (C la : ℕ) : Bool := allN 3 fun k => Nat.ble (Nat.mul 2 (sn 3 fun l => ab (qC C k l))) (Nat.mul la 268435456)
/-- the squares of the differences between the products of the centre and the table, unit `2^-80` -/
def tauK (C T t : ℕ) : Bool := Nat.ble (sn 19 fun i => sn 19 fun j => Nat.pow (ab (is (i3 fun k => im (cT C i k) (cT C j k)) (im (tb 19 T i j) (of 1048576)))) 2) t
theorem abs_ab (x : ℤ) : ((ab x : ℕ) : ℝ) = |(x : ℝ)| := by rw [ab_eq, Nat.cast_natAbs, Int.cast_abs]
/-- the triangle inequality for three matrices -/
theorem three_sq {A B' C' : Label → Label → ℝ} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h1 : ∑ i, ∑ j, A i j ^ 2 ≤ a ^ 2) (h2 : ∑ i, ∑ j, B' i j ^ 2 ≤ b ^ 2)
    (h3 : ∑ i, ∑ j, C' i j ^ 2 ≤ c ^ 2) : ∑ i, ∑ j, (A i j + B' i j + C' i j) ^ 2 ≤ (a + b + c) ^ 2 := by
  let A₁ : Matrix Label Label ℝ := A
  let B₁ : Matrix Label Label ℝ := B'
  let C₁ : Matrix Label Label ℝ := C'
  have n1 : ‖A₁‖ ≤ a := le_of_sq ((Polar.norm_sq A₁).trans_le h1) ha
  have n2 : ‖B₁‖ ≤ b := le_of_sq ((Polar.norm_sq B₁).trans_le h2) hb
  have n3 : ‖C₁‖ ≤ c := le_of_sq ((Polar.norm_sq C₁).trans_le h3) hc
  have := (norm_add_le (A₁ + B₁) C₁).trans (add_le_add ((norm_add_le A₁ B₁).trans (add_le_add n1 n2)) n3)
  have := pow_le_pow_left₀ (norm_nonneg _) this 2
  rw [Polar.norm_sq] at this
  exact this

section
variable {C : ℕ}
theorem qC_real (k l : ℕ) : (qC C k l : ℝ) = 2 ^ 40 * ∑ i : Label, cC' C i k * cC' C i l := by
  unfold qC
  rw [CAP.Slab.K.si_eq, Int.cast_sum, sum_range, mul_sum]
  exact sum_congr rfl fun i _ => by rw [im_eq]; unfold cC'; push_cast; ring
/-- the largest eigenvalue of `cᵀ c`, by the sums of the rows -/
theorem gs_sound {la : ℕ} (t : gsK C la = true) (v : Fin 3 → ℝ) : 2 * ∑ i : Label, (∑ k : Fin 3, cC' C i k * v k) ^ 2 ≤ (la : ℝ) / 2 ^ 12 * ∑ k, v k ^ 2 := by
  let q : Fin 3 → Fin 3 → ℝ := fun k l => ∑ i : Label, cC' C i k * cC' C i l
  have sy : ∀ k l, q k l = q l k := fun k l => sum_congr rfl fun i _ => mul_comm _ _
  have row : ∀ k : Fin 3, 2 * ∑ l, |q k l| ≤ (la : ℝ) / 2 ^ 12 := fun k => by
    have t := Nat.le_of_ble_eq_true (allN_iff.mp t k k.isLt)
    have t : ((2 * (sn 3 fun l => ab (qC C k l)) : ℕ) : ℝ) ≤ ((la * 268435456 : ℕ) : ℝ) := by exact_mod_cast t
    rw [CAP.Slab.K.sn_eq, Nat.cast_mul, Nat.cast_sum, sum_range] at t
    simp only [abs_ab, qC_real, abs_mul] at t
    rw [← mul_sum] at t
    push_cast at t
    rw [abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 40)] at t
    rw [le_div_iff₀ (by positivity)]
    have t : 2 * (2 ^ 40 * ∑ l, |q k l|) ≤ (la : ℝ) * 268435456 := t
    norm_num at t ⊢; linarith
  have e : ∑ i : Label, (∑ k : Fin 3, cC' C i k * v k) ^ 2 = ∑ k, ∑ l, v k * v l * q k l := by
    have e1 : ∀ k l, v k * v l * q k l = ∑ i : Label, cC' C i k * v k * (cC' C i l * v l) := fun k l => by
      simp only [q]; rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    simp only [e1]
    rw [sum_congr rfl fun k _ => sum_comm, sum_comm]
    exact sum_congr rfl fun i _ => by rw [sq, sum_mul_sum]
  rw [e]
  have b : ∑ k, ∑ l, v k * v l * q k l ≤ ∑ k, ∑ l, (v k ^ 2 + v l ^ 2) / 2 * |q k l| := sum_le_sum fun k _ => sum_le_sum fun l _ => by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_mul]; nlinarith [sq_nonneg (|v k| - |v l|), sq_abs (v k), sq_abs (v l)]
  have c : ∑ k, ∑ l, (v k ^ 2 + v l ^ 2) / 2 * |q k l| = ∑ k, v k ^ 2 * ∑ l, |q k l| := by
    have s1 : ∑ k, ∑ l, (v k ^ 2 + v l ^ 2) / 2 * |q k l| = ∑ k, ∑ l, v k ^ 2 / 2 * |q k l| + ∑ k, ∑ l, v l ^ 2 / 2 * |q k l| := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun k _ => ?_; rw [← sum_add_distrib]; exact sum_congr rfl fun l _ => by ring
    have s2 : ∑ k, ∑ l, v l ^ 2 / 2 * |q k l| = ∑ k, ∑ l, v k ^ 2 / 2 * |q k l| := by
      rw [sum_comm]; exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [sy]
    rw [s1, s2, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_add_distrib, mul_sum]; exact sum_congr rfl fun l _ => by ring
  have d : 2 * ∑ k, v k ^ 2 * ∑ l, |q k l| ≤ (la : ℝ) / 2 ^ 12 * ∑ k, v k ^ 2 := by
    rw [mul_sum, mul_sum]
    exact sum_le_sum fun k _ => by have := mul_le_mul_of_nonneg_left (row k) (sq_nonneg (v k)); linarith
  linarith
/-- **From the bound of the certificate to the region**: `S = ∑ |y_i - c_i|²`. -/
theorem inb_in {K : Core} {T RB t : ℕ} (tg : gsK K.C K.la = true) (tt : tauK K.C T t = true) {D : Chart} (hD : frmK D = true) {Y : Config} {β a b c : ℝ}
    (h : (K.la : ℝ) / 2 ^ 12 * ∑ i ∈ range 19, ∑ l ∈ range 3, eE D (ex Y) K.C i l ^ 2 + 2 * pE D (ex Y) K.C ≤ β) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c) (ha : β ≤ a ^ 2)
    (l0 : 0 < K.la) (hb : β ≤ (K.la : ℝ) / 2 ^ 12 * b) (hc : (t : ℝ) / 2 ^ 80 ≤ c ^ 2) (num : (a + b + c) ^ 2 ≤ (RB : ℝ) / 2 ^ 40) : InB T RB Y := by
  let e : Label → Fin 3 → ℝ := fun i l => Y i l - cC' K.C i l
  let x : Label → Label → ℝ := fun i j => ∑ l : Fin 3, cC' K.C i l * e j l
  let L : Fin 3 → Fin 3 → ℝ := fun k l => ∑ i : Label, cC' K.C i k * e i l
  have hS := eE_sum hD Y K.C
  have hP : pE D (ex Y) K.C = ∑ k, ∑ l, L k l ^ 2 := by
    unfold pE
    rw [sum_range]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_range]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_range]
    exact congrArg (· ^ 2) (sum_congr rfl fun i _ => by rw [eE_ex hD])
  rw [hS, hP] at h
  set S := ∑ i : Label, ∑ l : Fin 3, (Y i l - cC' K.C i l) ^ 2 with hSd
  set Pq := ∑ k, ∑ l, L k l ^ 2 with hPq
  have P0 : 0 ≤ Pq := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have S0 : 0 ≤ S := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have la0 : (0 : ℝ) < (K.la : ℝ) / 2 ^ 12 := div_pos (by exact_mod_cast l0) (by positivity)
  have Sb : S ≤ b := le_of_mul_le_mul_left (by linarith) la0
  have x1 : 2 * ∑ i, ∑ j, x i j ^ 2 ≤ (K.la : ℝ) / 2 ^ 12 * S := by
    rw [sum_comm, mul_sum, hSd, mul_sum]
    exact sum_le_sum fun j _ => gs_sound tg (e j)
  have x2 : ∑ i, ∑ j, x i j * x j i = ∑ k, ∑ l, L k l * L l k := by
    have e1 : ∀ i j, x i j * x j i = ∑ k : Fin 3, ∑ l : Fin 3, cC' K.C i k * e i l * (cC' K.C j l * e j k) := fun i j => by
      simp only [x]; rw [sum_mul_sum]; exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
    have e2 : ∀ k l, L k l * L l k = ∑ i : Label, ∑ j : Label, cC' K.C i k * e i l * (cC' K.C j l * e j k) := fun k l => by simp only [L]; rw [sum_mul_sum]
    simp only [e1, e2]
    calc _ = ∑ i : Label, ∑ k : Fin 3, ∑ j : Label, ∑ l : Fin 3, cC' K.C i k * e i l * (cC' K.C j l * e j k) := sum_congr rfl fun i _ => sum_comm
      _ = ∑ i : Label, ∑ k : Fin 3, ∑ l : Fin 3, ∑ j : Label, cC' K.C i k * e i l * (cC' K.C j l * e j k) := sum_congr rfl fun i _ => sum_congr rfl fun k _ => sum_comm
      _ = ∑ k : Fin 3, ∑ i : Label, ∑ l : Fin 3, ∑ j : Label, cC' K.C i k * e i l * (cC' K.C j l * e j k) := sum_comm
      _ = _ := sum_congr rfl fun k _ => sum_comm
  have x3 : ∑ k, ∑ l, L k l * L l k ≤ Pq := by
    have : ∑ k, ∑ l, L k l * L l k ≤ ∑ k, ∑ l, (L k l ^ 2 + L l k ^ 2) / 2 := sum_le_sum fun k _ => sum_le_sum fun l _ => by nlinarith [sq_nonneg (L k l - L l k)]
    refine this.trans (le_of_eq ?_)
    have s1 : ∑ k, ∑ l, (L k l ^ 2 + L l k ^ 2) / 2 = (∑ k, ∑ l, L k l ^ 2) / 2 + (∑ k, ∑ l, L l k ^ 2) / 2 := by
      simp only [sum_div]
      rw [← sum_add_distrib]; refine sum_congr rfl fun k _ => ?_; rw [← sum_add_distrib]; exact sum_congr rfl fun l _ => by ring
    rw [s1, sum_comm (f := fun k l => L l k ^ 2), hPq]; ring
  have h1 : ∑ i, ∑ j, (x i j + x j i) ^ 2 ≤ a ^ 2 := by
    have : ∑ i, ∑ j, (x i j + x j i) ^ 2 = 2 * ∑ i, ∑ j, x i j ^ 2 + 2 * ∑ i, ∑ j, x i j * x j i := by
      have s1 : ∑ i, ∑ j, (x i j + x j i) ^ 2 = ∑ i, ∑ j, x i j ^ 2 + ∑ i, ∑ j, x j i ^ 2 + 2 * ∑ i, ∑ j, x i j * x j i := by
        rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
      rw [s1, sum_comm (f := fun i j => x j i ^ 2)]; ring
    rw [this, x2]; linarith
  have h2 : ∑ i, ∑ j, (∑ l, e i l * e j l) ^ 2 ≤ b ^ 2 := by
    refine le_trans ?_ (pow_le_pow_left₀ S0 Sb 2)
    calc _ ≤ ∑ i, ∑ j, (∑ l, e i l ^ 2) * ∑ l, e j l ^ 2 := sum_le_sum fun i _ => sum_le_sum fun j _ => sum_mul_sq_le_sq_mul_sq _ _ _
      _ = _ := by rw [sq, sum_mul_sum]
  have h3 : ∑ i : Label, ∑ j : Label, (∑ l : Fin 3, cC' K.C i l * cC' K.C j l - (tb 19 T i j : ℝ) / 2 ^ 20) ^ 2 ≤ c ^ 2 := by
    refine le_trans ?_ hc
    have tt : ((sn 19 fun i => sn 19 fun j => Nat.pow (ab (is (i3 fun k => im (cT K.C i k) (cT K.C j k)) (im (tb 19 T i j) (of 1048576)))) 2 : ℕ) : ℝ) ≤ t := by exact_mod_cast Nat.le_of_ble_eq_true tt
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) tt
    rw [CAP.Slab.K.sn_eq, Nat.cast_sum, sum_range, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [CAP.Slab.K.sn_eq, Nat.cast_sum, sum_range, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [show ∀ n : ℕ, Nat.pow n 2 = n ^ 2 from fun _ => rfl, Nat.cast_pow, abs_ab, sq_abs, is_eq, im_eq, i3_eq, CAP.Slab.K.of_eq, Fin.sum_univ_three]
    simp only [im_eq]
    unfold cC'
    push_cast
    simp only [show ((0 : Fin 3) : ℕ) = 0 from rfl, show ((1 : Fin 3) : ℕ) = 1 from rfl, show ((2 : Fin 3) : ℕ) = 2 from rfl]
    ring
  have h := three_sq a0 b0 c0 h1 h2 h3
  refine le_trans (le_of_eq ?_) (h.trans num)
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  congr 1
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, x, e, Fin.sum_univ_three]
  ring
/-- **A violated condition around the minimizer.** -/
theorem core_inb {X : Config} {D : Chart} (hD : ChOk D) {T : ℕ} (tT : ftK D T = true) {K : Core} {eta ep : ℝ} (hK : CoOk D K eta) (h0 : 0 < ep) (e1 : 2 * (1 + ep) ≤ (K.e1 : ℝ) / 2 ^ 12)
    (k2 : ((K.la : ℝ) / 2 ^ 12 + 2 * (1 + 1 / ep) * (1 + 2 * eta)) * (((D.be : ℝ) / 4096) ^ 2 * r2 D) ≤ (K.ku : ℝ) / 2 ^ 20) {u XX k : ℕ} (tc : coreK T K u XX k = true)
    {W : ℝ} {TV RB t : ℕ} (dn : Done X TV RB) (tg : gsK K.C K.la = true) (tt : tauK K.C TV t = true) {β a b c : ℝ}
    (hβ : 1025 / 1024 * ((K.rb : ℝ) / 2 ^ 30 + W ^ 2 / 2 ^ 24) + ((K.la : ℝ) / 2 ^ 12 * (1025 * (513 / 2 ^ 40) + eta * r2 D) + 2 * (1 + ep) * (1025 * (19 * (1 + 2 * eta) * (513 / 2 ^ 40)))) ≤ β)
    (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c) (ha : β ≤ a ^ 2) (l0 : 0 < K.la) (hb : β ≤ (K.la : ℝ) / 2 ^ 12 * b) (hc : (t : ℝ) / 2 ^ 80 ≤ c ^ 2) (num : (a + b + c) ^ 2 ≤ (RB : ℝ) / 2 ^ 40)
    {Y : Config} (m : Min X Y) (hin : InChart D (ex Y)) (hW : ∑ a ∈ range 39, |zg D (ex Y) a| ≤ W) (neg : qz 39 (CAP.Quartic.V.dv 39 u XX k) (zg D (ex Y)) < 0) : Good X Y :=
  dn Y m (inb_in tg tt hD.fr ((inb_close hD hin tT hK h0 e1 k2 tc neg hW).trans hβ) a0 b0 c0 ha l0 hb hc num)
end
end N19.Near
