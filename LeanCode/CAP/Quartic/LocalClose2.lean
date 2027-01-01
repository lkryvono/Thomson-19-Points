module

public import CAP.Quartic.LocalClose
public import Mathlib.Analysis.Real.Sqrt

/-! # The two forms of a region -/

@[expose] public section
namespace CAP.Quartic.V
open Finset CAP CAP.Slab.K CAP.Quartic.K CAP.Quartic
open CAP.Slab (V)
open scoped RealInnerProductSpace

section
variable {D : Chart} {Y : ℕ → V} {T : ℕ}
/-- the error of the frames in `∑ |v_i|²` -/
theorem V_round (hD : ChOk D) (h : InChart D Y) (t : ftK D T = true) (C : ℕ) :
    ∑ i ∈ range 19, ∑ l ∈ range 3, vE D Y C i l ^ 2 ≤ 1025 / 1024 * ∑ i ∈ range 19, ∑ l ∈ range 3, vR D Y T C i l ^ 2 + 1025 * (513 / 2 ^ 40) := by
  have a := split_sq (range 19 ×ˢ range 3) (fun x => vR D Y T C x.1 x.2) fun x => vE D Y C x.1 x.2 - vR D Y T C x.1 x.2
  simp only [add_sub_cancel] at a
  rw [sum_product, sum_product] at a
  refine a.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  calc _ ≤ ∑ _x ∈ range 19 ×ˢ range 3, (9 : ℝ) / 2 ^ 40 := sum_le_sum fun x hx => by
        obtain ⟨h1, h2⟩ := mem_product.mp hx
        exact v_near hD h t C (mem_range.mp h1) (mem_range.mp h2)
    _ = _ := by rw [sum_const, card_product, card_range, card_range, nsmul_eq_mul]; norm_num
theorem norms_sum {K : Core} {eta : ℝ} (hK : CoOk D K eta) : ∑ i ∈ range 19, ∑ l ∈ range 3, cC' K.C i l ^ 2 ≤ 19 * (1 + 2 * eta) :=
  (sum_le_sum fun i hi => hK.cn i (mem_range.mp hi)).trans (le_of_eq (by rw [sum_const, card_range, nsmul_eq_mul]; norm_num))
theorem L_round (hD : ChOk D) (h : InChart D Y) (t : ftK D T = true) {K : Core} {eta : ℝ} (hK : CoOk D K eta) :
    ∑ k ∈ range 3, ∑ l ∈ range 3, (∑ i ∈ range 19, cC' K.C i k * vE D Y K.C i l) ^ 2 ≤
      1025 / 1024 * ∑ k ∈ range 3, ∑ l ∈ range 3, (∑ i ∈ range 19, cC' K.C i k * vR D Y T K.C i l) ^ 2 + 1025 * (19 * (1 + 2 * eta) * (513 / 2 ^ 40)) := by
  have a := split_sq (range 3 ×ˢ range 3) (fun x => ∑ i ∈ range 19, cC' K.C i x.1 * vR D Y T K.C i x.2) fun x => ∑ i ∈ range 19, cC' K.C i x.1 * (vE D Y K.C i x.2 - vR D Y T K.C i x.2)
  have e : ∀ x : ℕ × ℕ, (∑ i ∈ range 19, cC' K.C i x.1 * vR D Y T K.C i x.2) + ∑ i ∈ range 19, cC' K.C i x.1 * (vE D Y K.C i x.2 - vR D Y T K.C i x.2) = ∑ i ∈ range 19, cC' K.C i x.1 * vE D Y K.C i x.2 := fun x => by
    rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  simp only [e] at a
  rw [sum_product, sum_product] at a
  refine a.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  have cs : ∀ x : ℕ × ℕ, (∑ i ∈ range 19, cC' K.C i x.1 * (vE D Y K.C i x.2 - vR D Y T K.C i x.2)) ^ 2 ≤ (∑ i ∈ range 19, cC' K.C i x.1 ^ 2) * ∑ i ∈ range 19, (vE D Y K.C i x.2 - vR D Y T K.C i x.2) ^ 2 :=
    fun x => sum_mul_sq_le_sq_mul_sq _ _ _
  have dl : ∑ l ∈ range 3, ∑ i ∈ range 19, (vE D Y K.C i l - vR D Y T K.C i l) ^ 2 ≤ 513 / 2 ^ 40 := by
    calc _ ≤ ∑ _l ∈ range 3, ∑ _i ∈ range 19, (9 : ℝ) / 2 ^ 40 := sum_le_sum fun l hl => sum_le_sum fun i hi => v_near hD h t K.C (mem_range.mp hi) (mem_range.mp hl)
      _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]; norm_num
  have cn := norms_sum hK
  rw [sum_comm] at cn
  calc _ ≤ ∑ x ∈ range 3 ×ˢ range 3, (∑ i ∈ range 19, cC' K.C i x.1 ^ 2) * ∑ i ∈ range 19, (vE D Y K.C i x.2 - vR D Y T K.C i x.2) ^ 2 := sum_le_sum fun x _ => cs x
    _ = (∑ k ∈ range 3, ∑ i ∈ range 19, cC' K.C i k ^ 2) * ∑ l ∈ range 3, ∑ i ∈ range 19, (vE D Y K.C i l - vR D Y T K.C i l) ^ 2 := by rw [sum_product, sum_mul_sum]
    _ ≤ _ := mul_le_mul cn dl (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by have := hK.e0; positivity)
/-- the part of the heights in the second form -/
theorem N_bound (hD : ChOk D) (h : InChart D Y) {K : Core} {eta : ℝ} (hK : CoOk D K eta) :
    ∑ k ∈ range 3, ∑ l ∈ range 3, (∑ i ∈ range 19, cC' K.C i k * ((zt D Y i 2 - 1) * fr D i 2 l)) ^ 2 ≤ (1 + 2 * eta) * (((D.be : ℝ) / 4096) ^ 2 * r2 D * uu2 D Y) := by
  set r : ℕ → ℝ := fun i => 1 - zt D Y i 2 with hr
  have r0 : ∀ i ∈ range 19, 0 ≤ r i := fun i hi => by have := zt_le_one hD h (mem_range.mp hi); show 0 ≤ 1 - _; linarith
  have R0 : 0 ≤ ∑ i ∈ range 19, r i := sum_nonneg r0
  have cs : ∀ k l : ℕ, (∑ i ∈ range 19, cC' K.C i k * ((zt D Y i 2 - 1) * fr D i 2 l)) ^ 2 ≤ (∑ i ∈ range 19, r i) * ∑ i ∈ range 19, r i * (cC' K.C i k ^ 2 * fr D i 2 l ^ 2) := fun k l => by
    have := sum_mul_sq_le_sq_mul_sq (range 19) (fun i => √(r i)) fun i => √(r i) * (cC' K.C i k * fr D i 2 l)
    have e1 : ∑ i ∈ range 19, √(r i) ^ 2 = ∑ i ∈ range 19, r i := sum_congr rfl fun i hi => Real.sq_sqrt (r0 i hi)
    have e2 : ∑ i ∈ range 19, (√(r i) * (cC' K.C i k * fr D i 2 l)) ^ 2 = ∑ i ∈ range 19, r i * (cC' K.C i k ^ 2 * fr D i 2 l ^ 2) := sum_congr rfl fun i hi => by rw [mul_pow, Real.sq_sqrt (r0 i hi), mul_pow]
    have e3 : (∑ i ∈ range 19, √(r i) * (√(r i) * (cC' K.C i k * fr D i 2 l))) ^ 2 = (∑ i ∈ range 19, cC' K.C i k * ((zt D Y i 2 - 1) * fr D i 2 l)) ^ 2 := by
      rw [← neg_sq (∑ i ∈ range 19, cC' K.C i k * ((zt D Y i 2 - 1) * fr D i 2 l)), ← sum_neg_distrib]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (r0 i hi)]; show (1 - zt D Y i 2) * _ = _; ring
    rw [e1, e2, e3] at this; exact this
  have total : ∑ k ∈ range 3, ∑ l ∈ range 3, ∑ i ∈ range 19, r i * (cC' K.C i k ^ 2 * fr D i 2 l ^ 2) ≤ (1 + 2 * eta) * ∑ i ∈ range 19, r i := by
    have e : ∑ k ∈ range 3, ∑ l ∈ range 3, ∑ i ∈ range 19, r i * (cC' K.C i k ^ 2 * fr D i 2 l ^ 2) = ∑ i ∈ range 19, r i * ((∑ k ∈ range 3, cC' K.C i k ^ 2) * ∑ l ∈ range 3, fr D i 2 l * fr D i 2 l) := by
      have : ∀ k ∈ range 3, ∑ l ∈ range 3, ∑ i ∈ range 19, r i * (cC' K.C i k ^ 2 * fr D i 2 l ^ 2) = ∑ i ∈ range 19, ∑ l ∈ range 3, r i * (cC' K.C i k ^ 2 * fr D i 2 l ^ 2) := fun k _ => sum_comm
      rw [sum_congr rfl this, sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_mul_sum, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
    rw [e, mul_sum]
    refine sum_le_sum fun i hi => ?_
    have o := (fr_orth hD.fr (mem_range.mp hi)).2 2 (by norm_num) 2 (by norm_num)
    rw [if_pos rfl] at o
    rw [o, mul_one, mul_comm (1 + 2 * eta)]
    exact mul_le_mul_of_nonneg_left (hK.cn i (mem_range.mp hi)) (r0 i hi)
  have rs : ∑ i ∈ range 19, r i ≤ (D.be : ℝ) / 4096 * uu2 D Y := by
    unfold uu2; rw [mul_sum]
    exact sum_le_sum fun i hi => by have := height hD h (mem_range.mp hi); show 1 - _ ≤ _; linarith
  have U0 : 0 ≤ uu2 D Y := sum_nonneg fun _ _ => by positivity
  have Ur : uu2 D Y ≤ r2 D := u_sum hD h
  have e1 : 0 ≤ 1 + 2 * eta := by have := hK.e0; linarith
  calc _ ≤ ∑ k ∈ range 3, ∑ l ∈ range 3, (∑ i ∈ range 19, r i) * ∑ i ∈ range 19, r i * (cC' K.C i k ^ 2 * fr D i 2 l ^ 2) := sum_le_sum fun k _ => sum_le_sum fun l _ => cs k l
    _ = (∑ i ∈ range 19, r i) * ∑ k ∈ range 3, ∑ l ∈ range 3, ∑ i ∈ range 19, r i * (cC' K.C i k ^ 2 * fr D i 2 l ^ 2) := by simp only [mul_sum]
    _ ≤ (∑ i ∈ range 19, r i) * ((1 + 2 * eta) * ∑ i ∈ range 19, r i) := mul_le_mul_of_nonneg_left total R0
    _ = (1 + 2 * eta) * (∑ i ∈ range 19, r i) ^ 2 := by ring
    _ ≤ (1 + 2 * eta) * ((D.be : ℝ) / 4096 * uu2 D Y) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ R0 rs 2) e1
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ e1
      have := mul_le_mul_of_nonneg_left Ur (by positivity : 0 ≤ ((D.be : ℝ) / 4096) ^ 2 * uu2 D Y)
      nlinarith
/-- `|∑ c_i ⊗ e_i|²` -/
noncomputable def pE (D : Chart) (Y : ℕ → V) (C : ℕ) : ℝ := ∑ k ∈ range 3, ∑ l ∈ range 3, (∑ i ∈ range 19, cC' C i k * eE D Y C i l) ^ 2
theorem P_bound (hD : ChOk D) (h : InChart D Y) {K : Core} {eta ep : ℝ} (hK : CoOk D K eta) (h0 : 0 < ep) :
    pE D Y K.C ≤ (1 + ep) * ∑ k ∈ range 3, ∑ l ∈ range 3, (∑ i ∈ range 19, cC' K.C i k * vE D Y K.C i l) ^ 2 + (1 + 1 / ep) * ((1 + 2 * eta) * (((D.be : ℝ) / 4096) ^ 2 * r2 D * uu2 D Y)) := by
  have N := N_bound hD h hK
  have p : 0 ≤ 1 + 1 / ep := by positivity
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left N p))
  unfold pE
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun l _ => ?_
  have e : ∑ i ∈ range 19, cC' K.C i k * eE D Y K.C i l = ∑ i ∈ range 19, cC' K.C i k * vE D Y K.C i l + ∑ i ∈ range 19, cC' K.C i k * ((zt D Y i 2 - 1) * fr D i 2 l) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by rw [eE_eq]; ring
  rw [e]
  generalize ∑ i ∈ range 19, cC' K.C i k * vE D Y K.C i l = a
  generalize ∑ i ∈ range 19, cC' K.C i k * ((zt D Y i 2 - 1) * fr D i 2 l) = b
  have : 0 ≤ (ep * a - b) ^ 2 / ep := by positivity
  have e : (1 + ep) * a ^ 2 + (1 + 1 / ep) * b ^ 2 - (a + b) ^ 2 = (ep * a - b) ^ 2 / ep := by field_simp; ring
  linarith
/-- **A violated condition: the case of a ball.** -/
theorem ball_close (hD : ChOk D) (h : InChart D Y) (t : ftK D T = true) {K : Core} {eta : ℝ} (hK : CoOk D K eta) (l1 : K.la = 4096) (e1 : K.e1 = 0) {u X k : ℕ} (tc : coreK T K u X k = true)
    (neg : qz 39 (dv 39 u X k) (zg D Y) < 0) {W : ℝ} (hW : ∑ a ∈ range 39, |zg D Y a| ≤ W) :
    ∑ i ∈ range 19, ∑ l ∈ range 3, eE D Y K.C i l ^ 2 ≤ 1025 / 1024 * ((K.rb : ℝ) / 2 ^ 30 + W ^ 2 / 2 ^ 24) + 1025 * (513 / 2 ^ 40) + eta * r2 D := by
  have f := core_forms tc neg
  have s := S_bound hD h hK
  have v := V_round hD h t K.C
  have k0 := hK.k0
  rw [l1] at f k0
  rw [e1] at f
  have U0 : 0 ≤ uu2 D Y := sum_nonneg fun _ _ => by positivity
  have k0 := mul_le_mul_of_nonneg_right k0 U0
  have W2 : (∑ a ∈ range 39, |zg D Y a|) ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) hW 2
  have W2 := div_le_div_of_nonneg_right W2 (by positivity : (0 : ℝ) ≤ 2 ^ 24)
  have ku0 : 0 ≤ (K.ku : ℝ) / 2 ^ 20 * uu2 D Y := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) U0
  have la : (((4096 : ℕ) : ℝ)) / 2 ^ 12 = 1 := by norm_num
  have e0 : (((0 : ℕ) : ℝ)) / 2 ^ 12 = 0 := by norm_num
  rw [la] at f k0
  rw [e0] at f
  linarith
/-- **A violated condition: the case of the regions of the inner products.** -/
theorem inb_close (hD : ChOk D) (h : InChart D Y) (t : ftK D T = true) {K : Core} {eta ep : ℝ} (hK : CoOk D K eta) (h0 : 0 < ep) (e1 : 2 * (1 + ep) ≤ (K.e1 : ℝ) / 2 ^ 12)
    (k2 : ((K.la : ℝ) / 2 ^ 12 + 2 * (1 + 1 / ep) * (1 + 2 * eta)) * (((D.be : ℝ) / 4096) ^ 2 * r2 D) ≤ (K.ku : ℝ) / 2 ^ 20) {u X k : ℕ} (tc : coreK T K u X k = true)
    (neg : qz 39 (dv 39 u X k) (zg D Y) < 0) {W : ℝ} (hW : ∑ a ∈ range 39, |zg D Y a| ≤ W) :
    (K.la : ℝ) / 2 ^ 12 * ∑ i ∈ range 19, ∑ l ∈ range 3, eE D Y K.C i l ^ 2 + 2 * pE D Y K.C ≤ 1025 / 1024 * ((K.rb : ℝ) / 2 ^ 30 + W ^ 2 / 2 ^ 24) +
      ((K.la : ℝ) / 2 ^ 12 * (1025 * (513 / 2 ^ 40) + eta * r2 D) + 2 * (1 + ep) * (1025 * (19 * (1 + 2 * eta) * (513 / 2 ^ 40)))) := by
  have f := core_forms tc neg
  have s := S_bound hD h hK
  have v := V_round hD h t K.C
  have p := P_bound hD h hK h0
  have l := L_round hD h t hK
  set S := ∑ i ∈ range 19, ∑ l ∈ range 3, eE D Y K.C i l ^ 2
  set Ve := ∑ i ∈ range 19, ∑ l ∈ range 3, vE D Y K.C i l ^ 2
  set Vr := ∑ i ∈ range 19, ∑ l ∈ range 3, vR D Y T K.C i l ^ 2
  set Le := ∑ k ∈ range 3, ∑ l ∈ range 3, (∑ i ∈ range 19, cC' K.C i k * vE D Y K.C i l) ^ 2
  set Lr := ∑ k ∈ range 3, ∑ l ∈ range 3, (∑ i ∈ range 19, cC' K.C i k * vR D Y T K.C i l) ^ 2 with hLr
  have Lr0 : 0 ≤ Lr := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have la0 : 0 ≤ (K.la : ℝ) / 2 ^ 12 := by positivity
  have U0 : 0 ≤ uu2 D Y := sum_nonneg fun _ _ => by positivity
  have W2 : (∑ a ∈ range 39, |zg D Y a|) ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) hW 2
  have W2 := div_le_div_of_nonneg_right W2 (by positivity : (0 : ℝ) ≤ 2 ^ 24)
  have k2 := mul_le_mul_of_nonneg_right k2 U0
  have a1 := mul_le_mul_of_nonneg_left s la0
  have a2 := mul_le_mul_of_nonneg_left v la0
  have a3 := mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ 2 * (1 + ep))
  have a4 := mul_le_mul_of_nonneg_right e1 Lr0
  have ku0 : 0 ≤ (K.ku : ℝ) / 2 ^ 20 * uu2 D Y := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) U0
  generalize (K.la : ℝ) / 2 ^ 12 = la at *
  generalize (K.e1 : ℝ) / 2 ^ 12 = ee at *
  generalize (K.ku : ℝ) / 2 ^ 20 * uu2 D Y = kk at *
  generalize ((D.be : ℝ) / 4096) ^ 2 * r2 D = bb at *
  have b1 : la * S + 2 * pE D Y K.C ≤ la * Ve + 2 * ((1 + ep) * Le) + (la + 2 * (1 + 1 / ep) * (1 + 2 * eta)) * bb * uu2 D Y + la * (eta * r2 D) := by
    have : (la + 2 * (1 + 1 / ep) * (1 + 2 * eta)) * bb * uu2 D Y = la * (bb * uu2 D Y) + 2 * ((1 + 1 / ep) * ((1 + 2 * eta) * (bb * uu2 D Y))) := by ring
    rw [this]; linarith
  have b2 : la * Ve + 2 * ((1 + ep) * Le) ≤ 1025 / 1024 * (la * Vr + ee * Lr) + (la * (1025 * (513 / 2 ^ 40)) + 2 * (1 + ep) * (1025 * (19 * (1 + 2 * eta) * (513 / 2 ^ 40)))) := by linarith
  have b3 := mul_le_mul_of_nonneg_left f (by norm_num : (0 : ℝ) ≤ 1025 / 1024)
  linarith
end
end CAP.Quartic.V
