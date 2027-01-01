module

public import CAP.Face.Cube

/-! # A face with a bounded circumradius lies in a live cell -/

@[expose] public noncomputable section
namespace CAP.Face
open Real K

/-- The bound of the circumradius for a face: `a` is the square of a side, `s` the sum of the squares of the two others,
`κ = 4 (1 - h^2)` for a plane at the height `h`. -/
def Circ (κ a s : ℝ) : Prop := κ * (a - s) ^ 2 ≤ s ^ 2 * (κ - a)

theorem circ_out {κ a s a0 τ : ℝ} (hκ : 0 ≤ κ) (h : Circ κ a s) (hs : 0 ≤ s) (h0 : a0 ≤ a) (h1 : τ < a0) (h2 : a0 ≤ κ)
    (h3 : τ ^ 2 * (κ - a0) < κ * (a0 - τ) ^ 2) : τ < s := by
  by_contra! le
  unfold Circ at h
  have d : (a0 - τ) ^ 2 ≤ (a - s) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have d := mul_le_mul_of_nonneg_left d hκ
  rcases le_or_gt a κ with c | c
  · have : s ^ 2 * (κ - a) ≤ τ ^ 2 * (κ - a0) := mul_le_mul (pow_le_pow_left₀ hs le 2) (by linarith) (by linarith) (sq_nonneg _)
    linarith
  · have : s ^ 2 * (κ - a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
    have := mul_nonneg (sq_nonneg τ) (sub_nonneg.mpr h2)
    linarith

theorem thrOK_iff {K s t : ℕ} (h : thrOK K s t = true) : t < s ∧ 100000000 * s ≤ K * 8192 ∧
    (t * t) * (K * 8192 - 100000000 * s) < (K * 8192) * ((s - t) * (s - t)) := by
  unfold thrOK at h
  simp only [Bool.and_eq_true] at h
  exact ⟨Nat.le_of_ble_eq_true h.1, Nat.le_of_ble_eq_true h.2.1, Nat.le_of_ble_eq_true h.2.2⟩

section
variable {K n X E S T : ℕ} {L : List Nd} (P : AxP K n X E S T L)
include P

theorem AxP.sq_le {i : ℕ} (hi : i + 1 < n) {x : ℝ} (hx : x ∈ Set.Icc (pt L i) (pt L (i+1))) :
    2 - 2 * x ≤ (ln S (i + 1) : ℕ) / 8192 ∧ ((16384 - ln X (i + 1) : ℕ) : ℝ) / 8192 ≤ 2 - 2 * x := by
  have q := P.sq i (by omega)
  have q' := P.sq (i + 1) hi
  have h1 := hx.1
  have h2 := hx.2
  unfold pt at h1 h2
  rw [P.x i (by omega)] at h1
  rw [P.x (i + 1) hi] at h2
  rw [q.1, Nat.cast_sub q.2.le, Nat.cast_sub q'.2.le]
  constructor
  · rw [le_div_iff₀ (by norm_num)]; rw [div_le_iff₀ (by norm_num)] at h1; push_cast; linarith
  · rw [div_le_iff₀ (by norm_num)]; rw [le_div_iff₀ (by norm_num)] at h2; push_cast; linarith

theorem AxP.live1 {i j k : ℕ} (hi : i + 1 < n) (hj : j + 1 < n) (hk : k + 1 < n) {x y z : ℝ} (hx : x ∈ Set.Icc (pt L i) (pt L (i+1)))
    (hy : y ∈ Set.Icc (pt L j) (pt L (j+1))) (hz : z ∈ Set.Icc (pt L k) (pt L (k+1))) (y1 : y < 1) (z1 : z < 1)
    (c : Circ ((K : ℝ) / 100000000) (2 - 2 * x) ((2 - 2 * y) + (2 - 2 * z))) : ln T (i + 1) < ln S (j + 1) + ln S (k + 1) := by
  have a := (P.sq_le hi hx).2
  have b1 := (P.sq_le hj hy).1
  have b2 := (P.sq_le hk hz).1
  have qj := P.sq j (by omega)
  rcases P.thr i hi with th | th
  · obtain ⟨t1, t2, t3⟩ := thrOK_iff th
    generalize 16384 - ln X (i + 1) = s at *
    generalize ln T (i + 1) = t at *
    have t1' : (t : ℝ) < s := by exact_mod_cast t1
    have t2' : (100000000 : ℝ) * s ≤ K * 8192 := by exact_mod_cast t2
    have t3' : ((t : ℝ) * t) * (K * 8192 - 100000000 * s) < (K * 8192) * ((s - t) * (s - t)) := by
      have := (Nat.cast_lt (α := ℝ)).mpr t3
      push_cast [Nat.cast_sub t2, Nat.cast_sub t1.le] at this
      exact this
    have out := circ_out (a0 := s / 8192) (τ := t / 8192) (by positivity) c (by linarith) a (div_lt_div_of_pos_right t1' (by norm_num))
      (by rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith) (by
        have e1 : (t / 8192 : ℝ) ^ 2 * (K / 100000000 - s / 8192) = ((t : ℝ) * t) * (K * 8192 - 100000000 * s) / (8192 ^ 3 * 100000000) := by ring
        have e2 : (K : ℝ) / 100000000 * (s / 8192 - t / 8192) ^ 2 = (K * 8192) * ((s - t) * (s - t)) / (8192 ^ 3 * 100000000) := by ring
        rw [e1, e2]; exact div_lt_div_of_pos_right t3' (by norm_num))
    have : (t : ℝ) / 8192 < ((ln S (j + 1) + ln S (k + 1) : ℕ) : ℝ) / 8192 := by push_cast; rw [add_div]; linarith
    rw [div_lt_div_iff_of_pos_right (by norm_num)] at this
    exact_mod_cast this
  · rw [th, qj.1]; omega

/-- **The cell of a face is live.** -/
theorem AxP.live {i j k : ℕ} (hi : i + 1 < n) (hj : j + 1 < n) (hk : k + 1 < n) {x y z : ℝ} (hx : x ∈ Set.Icc (pt L i) (pt L (i+1)))
    (hy : y ∈ Set.Icc (pt L j) (pt L (j+1))) (hz : z ∈ Set.Icc (pt L k) (pt L (k+1))) (x1 : x < 1) (y1 : y < 1) (z1 : z < 1)
    (c1 : Circ ((K : ℝ) / 100000000) (2 - 2 * x) ((2 - 2 * y) + (2 - 2 * z))) (c2 : Circ ((K : ℝ) / 100000000) (2 - 2 * y) ((2 - 2 * x) + (2 - 2 * z)))
    (c3 : Circ ((K : ℝ) / 100000000) (2 - 2 * z) ((2 - 2 * x) + (2 - 2 * y))) : lv S T (i + 1) (j + 1) (k + 1) = true :=
  lv_iff.mpr ⟨P.live1 hk hi hj hz hx hy x1 y1 c3, P.live1 hi hj hk hx hy hz y1 z1 c1, P.live1 hj hi hk hy hx hz x1 z1 c2⟩
end
end CAP.Face
