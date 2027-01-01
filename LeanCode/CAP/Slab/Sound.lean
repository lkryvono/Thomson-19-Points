module

public import CAP.Slab.Rows

/-!
# Soundness of the test of a slab

`slab_sound`: a stationary configuration of unit vectors whose displacement from the centre is small, without a rotation, and small in the direction of the linear function has an
energy above `ET / 2^60`. The hypotheses are the tests of the kernel and the cells of the loss table.
-/

@[expose] public section

namespace CAP.Slab.K
open Finset CAP
open scoped RealInnerProductSpace

variable {D : Dat}

/-! ### The rows -/
/-- the weights of the rows -/
noncomputable def wR (D : Dat) (i j : ℕ) : ℝ := (pw D i j : ℝ)
theorem pw_pos (i j : ℕ) : 0 < pw D i j := Nat.succ_pos _
theorem rw_eq (i j : ℕ) : rowp D.n (fm (cR D) (aR D) (bR D)) (nR D) (wR D) i j = (rw D i j : ℝ) / 2 ^ 124 := by
  unfold rowp rw
  rw [cond_blt]
  split
  · rw [sn_eq, show Nat.succ D.n = D.n + 1 from rfl]
    push_cast
    rw [sum_div]
    refine sum_congr rfl fun l _ => ?_
    rw [tr_eq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 124), nmul, ab_eq]
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs]
    unfold wR; ring
  · simp
theorem rowK_sound {lo hi : ℕ} (h : rowK D lo hi = true) {i j : ℕ} (h1 : lo ≤ i) (h2 : i < hi) (hij : i < j) (hj : j < D.n + 1) :
    2 * (rw D i j + rw D j i) ≤ D.Ga * pw D i j := by
  have a := al_iff.mp h (i - lo) (show i - lo < hi - lo by omega)
  rw [frc_eq, show Nat.add lo (i - lo) = i from by show lo + (i - lo) = i; omega] at a
  have b := al_iff.mp a (j - i - 1) (show j - i - 1 < D.n - i by omega)
  rw [frc_eq, show Nat.succ (Nat.add i (j - i - 1)) = j from by show i + (j - i - 1) + 1 = j; omega] at b
  exact ble_iff.mp b
theorem trp_diag (A N : ℕ → ℕ → ℕ → ℕ → ℝ) (i l : ℕ) : trp A N i i l = 0 := by
  unfold trp
  exact sum_eq_zero fun g _ => sum_eq_zero fun e _ => sum_eq_zero fun f _ => by ring
/-- all pairs -/
theorem rows_all (h : ∀ i j, i < j → j < D.n + 1 → 2 * (rw D i j + rw D j i) ≤ D.Ga * pw D i j) (i : ℕ) (hi : i < D.n + 1) (j : ℕ) (hj : j < D.n + 1) :
    2 * (rowp D.n (fm (cR D) (aR D) (bR D)) (nR D) (wR D) i j + rowp D.n (fm (cR D) (aR D) (bR D)) (nR D) (wR D) j i) ≤ (D.Ga / 2 ^ 124 : ℝ) * wR D i j := by
  have g : ∀ i j, i < j → j < D.n + 1 → 2 * (rowp D.n (fm (cR D) (aR D) (bR D)) (nR D) (wR D) i j + rowp D.n (fm (cR D) (aR D) (bR D)) (nR D) (wR D) j i) ≤ (D.Ga / 2 ^ 124 : ℝ) * wR D i j := by
    intro i j a b
    have c : (2 * (rw D i j + rw D j i) : ℝ) ≤ D.Ga * pw D i j := by exact_mod_cast h i j a b
    rw [rw_eq, rw_eq, ← add_div, ← mul_div_assoc, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right c (by positivity)
  rcases lt_trichotomy i j with q | rfl | q
  · exact g i j q hj
  · have z : rowp D.n (fm (cR D) (aR D) (bR D)) (nR D) (wR D) i i = 0 := by
      unfold rowp; split
      · exact sum_eq_zero fun l _ => by rw [trp_diag, abs_zero, zero_mul]
      · rfl
    rw [z]
    have : 0 ≤ (D.Ga / 2 ^ 124 : ℝ) * wR D i i := by unfold wR; positivity
    linarith
  · have := g j i q hi
    rw [add_comm]
    unfold wR at this ⊢
    rw [pw_comm]; exact this

/-- **The data of the lifting lemma.** -/
theorem lift_sound {P : PSD.Direct.Par} (h : blkK D P = true) (g : 1 ≤ D.Ga) (r : ∀ i j, i < j → j < D.n + 1 → 2 * (rw D i j + rw D j i) ≤ D.Ga * pw D i j) :
    Lift D.n (fm (cR D) (aR D) (bR D)) (nR D) (kR D) (wR D) D.Cl (D.Ga / 2 ^ 124) where
  hC := by
    have h' := h
    unfold blkK at h'
    simp only [and_iff] at h'
    have := ble_iff.mp h'.1.2.2.2.2
    exact_mod_cast this
  hΓ := by have : (0 : ℝ) < D.Ga := by exact_mod_cast g
           positivity
  N0 e k f := by unfold nR; rw [(mN_zero e k f).1]; norm_num
  N1 i e f := by unfold nR; rw [(mN_zero f i e).2]; norm_num
  Ns i e k f := by unfold nR; rw [mN_comm]
  w0 i j := by unfold wR; exact_mod_cast pw_pos i j
  ws i j := by unfold wR; rw [pw_comm]
  hN := blk_sound h
  hw := rows_all r

/-! ### The pairs -/
/-- the inequality of a row of the loss table -/
def RowOk (k0 : ℕ) (r0 : ℝ) (q : LRow) : Prop :=
  LossCell (k0 / 2 ^ 12) r0 (q.s1 / 2 ^ 12) (q.s2 / 2 ^ 12) (q.al / 2 ^ 8) (q.be / 2 ^ 10) (q.t / 2 ^ 16) ∧ 1 ≤ q.al ∧ q.al ≤ 576 ∧ 1 ≤ q.be ∧ q.be ≤ 4 * q.al

theorem nr_iff {x a k : ℕ} : nr x a k = true ↔ (a - 1) ^ 4 * 2 ^ k ≤ x ∧ x ≤ (a + 1) ^ 4 * 2 ^ k := by
  unfold nr; rw [and_iff, ble_iff, ble_iff, sh_eq, sh_eq]; rfl

theorem s2_real (i j : ℕ) : (s2 D i j : ℝ) = 2 ^ 40 * ip (df (cR D) i j) (df (cR D) i j) := by
  unfold s2
  rw [i3_eq, im_eq, im_eq, im_eq, ab_eq]
  have p : (0 : ℤ) ≤ xx D i j 0 * xx D i j 0 + xx D i j 1 * xx D i j 1 + xx D i j 2 * xx D i j 2 := by
    have := mul_self_nonneg (xx D i j 0); have := mul_self_nonneg (xx D i j 1); have := mul_self_nonneg (xx D i j 2); omega
  have e : (((xx D i j 0 * xx D i j 0 + xx D i j 1 * xx D i j 1 + xx D i j 2 * xx D i j 2).natAbs : ℕ) : ℤ) = xx D i j 0 * xx D i j 0 + xx D i j 1 * xx D i j 1 + xx D i j 2 * xx D i j 2 := Int.natAbs_of_nonneg p
  have e' := congrArg (fun z : ℤ => (z : ℝ)) e
  simp only [Int.cast_natCast] at e'
  rw [e']
  push_cast
  unfold ip; rw [df_x, df_x, df_x]; ring

theorem near_one {x ε : ℝ} (x0 : 0 ≤ x) (e0 : 0 ≤ ε) (h1 : x ^ 2 ≤ 1 + ε) (h2 : 1 - ε ≤ x ^ 2) : |x - 1| ≤ ε := by
  rw [abs_le]
  constructor
  · by_contra c
    have c := not_le.mp c
    nlinarith
  · by_contra c
    have c := not_le.mp c
    nlinarith

set_option exponentiation.threshold 1000 in
/-- the test of a pair, in real numbers -/
theorem prT_sound {S U a b t : ℕ} {q : LRow} (h : prT S U a b t q = true) {k0 : ℕ} {r0 : ℝ} (hq : RowOk k0 r0 q) {s : ℝ} (hs : 0 ≤ s) (e : (S : ℝ) = 2 ^ 40 * s ^ 2) :
    13 / 20 ≤ s ∧ |(U : ℝ) / 2 ^ 44 * s - 1| ≤ 1 / 2 ^ 42 ∧
      ∀ r k p D : ℝ, 0 ≤ k → k ≤ k0 / 2 ^ 12 → r0 ≤ r → |r - s| ≤ k → r ^ 2 = s ^ 2 + 2 * p + k ^ 2 → |p| ≤ s * k → k ^ 2 ≤ 2 * D →
        loss s r k D ≤ 4 * ((a : ℝ) / 2 ^ 22 * p ^ 2 - (b : ℝ) / 2 ^ 22 * k ^ 2) ^ 2 + 2 * ((t : ℝ) / 2 ^ 20) * D ^ 2 := by
  unfold prT at h
  simp only [and_iff, nr_iff] at h
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, ⟨a1, a2⟩, ⟨b1, b2⟩, h6⟩ := h
  have h1 : 185817465094144 ≤ 400 * S := ble_iff.mp h1
  have h2 : U * U * S ≤ 2 ^ 128 + 2 ^ 86 := ble_iff.mp h2
  have h3 : 2 ^ 128 ≤ U * U * S + 2 ^ 86 := ble_iff.mp h3
  have h4 : q.s1 * q.s1 * 2 ^ 16 ≤ S := by have := ble_iff.mp h4; rwa [sh_eq] at this
  have h5 : S ≤ q.s2 * q.s2 * 2 ^ 16 := by have := ble_iff.mp h5; rwa [sh_eq] at this
  have h6 : (q.t + 80) ^ 2 * 2 ^ 208 ≤ t ^ 2 * S ^ 5 := by have := ble_iff.mp h6; rwa [sh_eq] at this
  obtain ⟨C, q1, q2, q3, q4⟩ := hq
  have r1 : (185817465094144 : ℝ) ≤ 400 * S := by exact_mod_cast h1
  have s1 : 13 / 20 ≤ s := by
    rw [e] at r1
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) hs ?_
    norm_num at r1 ⊢; linarith
  have s0 : 0 < s := by linarith
  refine ⟨s1, ?_, ?_⟩
  · have r2 : (U * U * S : ℝ) ≤ 2 ^ 128 + 2 ^ 86 := by have := (Nat.cast_le (α := ℝ)).mpr h2; push_cast at this; norm_num at this ⊢; exact this
    have r3 : (2 ^ 128 : ℝ) ≤ U * U * S + 2 ^ 86 := by have := (Nat.cast_le (α := ℝ)).mpr h3; push_cast at this; norm_num at this ⊢; exact this
    rw [e] at r2 r3
    set x := (U : ℝ) / 2 ^ 44 * s with hx
    have x0 : 0 ≤ x := by positivity
    have ex : (U : ℝ) * U * (2 ^ 40 * s ^ 2) = x ^ 2 * 2 ^ 128 := by rw [hx]; ring
    rw [ex] at r2 r3
    have y1 : x ^ 2 ≤ 1 + 1 / 2 ^ 42 := by norm_num at r2 ⊢; linarith
    have y2 : 1 - 1 / 2 ^ 42 ≤ x ^ 2 := by norm_num at r3 ⊢; linarith
    exact near_one x0 (by positivity) y1 y2
  · intro r k p E hk hK hr hu hp hc hD
    have t1 : (q.s1 : ℝ) / 2 ^ 12 ≤ s := by
      have : (q.s1 * q.s1 * 2 ^ 16 : ℝ) ≤ S := by exact_mod_cast h4
      rw [e] at this
      refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) hs ?_
      rw [div_pow]; norm_num at this ⊢; linarith
    have t2 : s ≤ (q.s2 : ℝ) / 2 ^ 12 := by
      have : (S : ℝ) ≤ q.s2 * q.s2 * 2 ^ 16 := by exact_mod_cast h5
      rw [e] at this
      refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
      rw [div_pow]; norm_num at this ⊢; linarith
    have sS : s ^ 2 = S / 2 ^ 40 := by rw [e]; field_simp
    have nal : 1 ≤ 256 * q.al := by omega
    have nbe : 1 ≤ 64 * q.be := by omega
    have a1 : ((256 * q.al - 1 : ℕ) : ℝ) ^ 4 * 2 ^ 384 ≤ a ^ 4 * S ^ 9 := by exact_mod_cast a1
    have a2 : (a ^ 4 * S ^ 9 : ℝ) ≤ (256 * q.al + 1) ^ 4 * 2 ^ 384 := by exact_mod_cast a2
    have b1 : ((64 * q.be - 1 : ℕ) : ℝ) ^ 4 * 2 ^ 224 ≤ b ^ 4 * S ^ 5 := by exact_mod_cast b1
    have b2 : (b ^ 4 * S ^ 5 : ℝ) ≤ (64 * q.be + 1) ^ 4 * 2 ^ 224 := by exact_mod_cast b2
    rw [Nat.cast_sub nal] at a1
    rw [Nat.cast_sub nbe] at b1
    push_cast at a1 b1
    have q1' : (1 : ℝ) ≤ q.al := by exact_mod_cast q1
    have q2' : (q.al : ℝ) ≤ 576 := by exact_mod_cast q2
    have q3' : (1 : ℝ) ≤ q.be := by exact_mod_cast q3
    have q4' : (q.be : ℝ) ≤ 4 * q.al := by exact_mod_cast q4
    refine pair_loss C s0 t1 t2 hk hK hr hu hp hc hD (by positivity) (by positivity) (δ := 1 / 2 ^ 16) (by positivity) (by norm_num) (by positivity) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [le_div_iff₀ (by positivity)]; norm_num; linarith
    · rw [div_le_iff₀ (by positivity)]; norm_num; linarith
    · rw [le_div_iff₀ (by positivity)]; norm_num; linarith
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num; linarith
    · rw [sS, show (q.al : ℝ) / 2 ^ 8 - 1 / 2 ^ 16 = (256 * q.al - 1) / 2 ^ 16 by ring, div_pow, div_pow, div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      calc _ = ((256 * q.al - 1) ^ 4 * 2 ^ 384) * (2 ^ 64 : ℝ) := by ring
        _ ≤ (a ^ 4 * S ^ 9) * 2 ^ 64 := mul_le_mul_of_nonneg_right a1 (by positivity)
        _ = _ := by ring
    · rw [sS, show (q.al : ℝ) / 2 ^ 8 + 1 / 2 ^ 16 = (256 * q.al + 1) / 2 ^ 16 by ring, div_pow, div_pow, div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      calc _ = (a ^ 4 * S ^ 9) * (2 ^ 64 : ℝ) := by ring
        _ ≤ ((256 * q.al + 1) ^ 4 * 2 ^ 384) * 2 ^ 64 := mul_le_mul_of_nonneg_right a2 (by positivity)
        _ = _ := by ring
    · rw [sS, show (q.be : ℝ) / 2 ^ 10 - 1 / 2 ^ 16 = (64 * q.be - 1) / 2 ^ 16 by ring, div_pow, div_pow, div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      calc _ = ((64 * q.be - 1) ^ 4 * 2 ^ 224) * (2 ^ 64 : ℝ) := by ring
        _ ≤ (b ^ 4 * S ^ 5) * 2 ^ 64 := mul_le_mul_of_nonneg_right b1 (by positivity)
        _ = _ := by ring
    · rw [sS, show (q.be : ℝ) / 2 ^ 10 + 1 / 2 ^ 16 = (64 * q.be + 1) / 2 ^ 16 by ring, div_pow, div_pow, div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      calc _ = (b ^ 4 * S ^ 5) * (2 ^ 64 : ℝ) := by ring
        _ ≤ ((64 * q.be + 1) ^ 4 * 2 ^ 224) * 2 ^ 64 := mul_le_mul_of_nonneg_right b2 (by positivity)
        _ = _ := by ring
    · have h6 : ((q.t + 80) ^ 2 * 2 ^ 208 : ℝ) ≤ t ^ 2 * S ^ 5 := by exact_mod_cast h6
      refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
      rw [show ((t : ℝ) / 2 ^ 20 * s ^ 5) ^ 2 = (t / 2 ^ 20) ^ 2 * (s ^ 2) ^ 5 by ring, sS, show (q.t : ℝ) / 2 ^ 16 + 80 * (1 / 2 ^ 16) = (q.t + 80) / 2 ^ 16 by ring, div_pow, div_pow, div_pow,
        div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      calc _ = ((q.t + 80) ^ 2 * 2 ^ 208) * (2 ^ 32 : ℝ) := by ring
        _ ≤ (t ^ 2 * S ^ 5) * 2 ^ 32 := mul_le_mul_of_nonneg_right h6 (by positivity)
        _ = _ := by ring

/-! ### The centre -/
theorem cR_zero (a : ℕ) : cR D D.n a = 0 := by
  unfold cR cc
  rw [cond_blt, if_neg (lt_irrefl _)]; norm_num [of]
theorem eR_zero (a : ℕ) : eR D D.n a = 0 := by
  unfold eR ev
  rw [cond_blt, if_neg (lt_irrefl _)]; norm_num [of]
theorem ep_real (i : ℕ) : (i3 fun a => im (cc D i a) (cc D i a) : ℤ) = (2 ^ 40 * (1 - ep (cR D) i) : ℝ) := by
  rw [i3_eq, im_eq, im_eq, im_eq]
  push_cast
  unfold ep ip cR; ring
theorem pt_sound (h : ptK D = true) {i : ℕ} (hi : i < D.n) : (0 ≤ ep (cR D) i ∧ ep (cR D) i ≤ 1 / 2 ^ 20) ∧ (en D i : ℝ) = 2 ^ 40 * ep (cR D) i ∧ aa D i D.n = 0 ∧
    D.MU * 2 ^ 34 + (∑ j ∈ range D.n, if i = j then 0 else ta D i j) * 2 ^ 24 ≤ be D i D.n * be D i D.n ∧ be D i D.n * be D i D.n ≤ 2 ^ 47 := by
  have a := al_iff.mp h i hi
  simp only [and_iff] at a
  obtain ⟨⟨a1, a2⟩, a3, a4, a5⟩ := a
  have a4 := ble_iff.mp a4
  rw [nadd, sh_eq, sh_eq, sn_eq] at a4
  simp only [cond_beq] at a4
  have e := ep_real (D := D) i
  have p : (0 : ℤ) ≤ i3 fun a => im (cc D i a) (cc D i a) := by
    rw [i3_eq, im_eq, im_eq, im_eq]
    have := mul_self_nonneg (cc D i 0); have := mul_self_nonneg (cc D i 1); have := mul_self_nonneg (cc D i 2); omega
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (i3 fun a => im (cc D i a) (cc D i a)) = (m : ℤ) := ⟨_, (Int.toNat_of_nonneg p).symm⟩
  have b1 : m ≤ 1099511627776 := by have := ble_iff.mp a1; rw [hm, ab_eq] at this; exact this
  have b2 : 1099511627776 ≤ m + 1048576 := by have := ble_iff.mp a2; rw [hm, ab_eq] at this; exact this
  rw [hm] at e
  have b1' : (m : ℝ) ≤ 1099511627776 := by exact_mod_cast b1
  have b2' : (1099511627776 : ℝ) ≤ m + 1048576 := by exact_mod_cast b2
  have e : (m : ℝ) = 2 ^ 40 * (1 - ep (cR D) i) := by exact_mod_cast e
  refine ⟨⟨?_, ?_⟩, ?_, beq_iff.mp a3, a4, ble_iff.mp a5⟩
  · rw [e] at b1'; norm_num at b1'; linarith
  · rw [e] at b2'; norm_num at b2' ⊢; linarith
  · have : en D i = 1099511627776 - m := by unfold en; rw [hm, ab_eq]; rfl
    rw [this, Nat.cast_sub b1, e]; push_cast; norm_num; ring

/-- the approximations of the powers of `1 / s` -/
theorem shr_apx (x k : ℕ) : |((x >>> k : ℕ) : ℝ) - x / 2 ^ k| ≤ 1 := by
  rw [Nat.shiftRight_eq_div_pow]
  have p : (0 : ℝ) < 2 ^ k := by positivity
  have a : ((x / 2 ^ k : ℕ) : ℝ) * 2 ^ k ≤ x := by exact_mod_cast Nat.div_mul_le_self x (2 ^ k)
  have b : (x : ℝ) < ((x / 2 ^ k : ℕ) + 1) * 2 ^ k := by
    have := Nat.lt_div_mul_add (a := x) (Nat.two_pow_pos k)
    have : (x : ℝ) < (x / 2 ^ k : ℕ) * 2 ^ k + 2 ^ k := by exact_mod_cast this
    linarith
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add, div_le_iff₀ p]; exact b.le
  · have := (le_div_iff₀ p).mpr a; linarith

/-- **The properties of the numbers of a centre.** -/
theorem cen_sound {T : List LRow} {k0 : ℕ} {r0 : ℝ} (h : prK D T = true) (hp : ptK D = true) (hT : ∀ q ∈ T, RowOk k0 r0 q) :
    Cen D.n (k0 / 2 ^ 12) r0 (cR D) (uR D) (v3R D) (v5R D) (v8R D) (aR D) (bR D) (tR D) (D.MU / 2 ^ 10) := by
  have pr : ∀ i < D.n, ∀ j < D.n, i ≠ j → 13 / 20 ≤ √(ip (df (cR D) i j) (df (cR D) i j)) ∧ |uR D i j * √(ip (df (cR D) i j) (df (cR D) i j)) - 1| ≤ 1 / 2 ^ 42 ∧
      ∀ r k p E : ℝ, 0 ≤ k → k ≤ k0 / 2 ^ 12 → r0 ≤ r → |r - √(ip (df (cR D) i j) (df (cR D) i j))| ≤ k → r ^ 2 = √(ip (df (cR D) i j) (df (cR D) i j)) ^ 2 + 2 * p + k ^ 2 →
        |p| ≤ √(ip (df (cR D) i j) (df (cR D) i j)) * k → k ^ 2 ≤ 2 * E → loss (√(ip (df (cR D) i j) (df (cR D) i j))) r k E ≤ 4 * (aR D i j * p ^ 2 - bR D i j * k ^ 2) ^ 2 + 2 * tR D i j * E ^ 2 := by
    intro i hi j hj hij
    have a := al_iff.mp (al_iff.mp h i hi) j hj
    rw [cond_beq, if_neg hij] at a
    obtain ⟨a1, a2⟩ := and_iff.mp a
    have a1 : slot 8 D.I (sy D.n i j) < T.length := blt_iff.mp a1
    have mem : List.getD T (slot 8 D.I (sy D.n i j)) ⟨0, 0, 0, 0, 0⟩ ∈ T := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem a1]; exact List.getElem_mem a1
    have nn : 0 ≤ ip (df (cR D) i j) (df (cR D) i j) := by
      unfold ip; have := mul_self_nonneg (df (cR D) i j 0); have := mul_self_nonneg (df (cR D) i j 1); have := mul_self_nonneg (df (cR D) i j 2); linarith
    exact prT_sound a2 (hT _ mem) (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt nn]; exact s2_real i j)
  have sc : ∀ x y : ℝ, |x - y| ≤ 1 → |x / 2 ^ 60 - y / 2 ^ 60| ≤ 1 / 2 ^ 58 := fun x y h => by
    rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 60), div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num; linarith [abs_nonneg (x - y)]
  constructor
  · exact cR_zero
  · exact fun i hi => (pt_sound hp hi).1
  · exact fun i hi j hj hij => (pr i hi j hj hij).1
  · exact fun i hi j hj hij => (pr i hi j hj hij).2.1
  · intro i _ j _ _
    have a := sc _ _ (shr_apx (uu D i j ^ 3) 72)
    have e : ((uu D i j ^ 3 : ℕ) : ℝ) / 2 ^ 72 / 2 ^ 60 = uR D i j ^ 3 := by unfold uR; push_cast; ring
    rw [e] at a; exact a
  · intro i _ j _ _
    have a := sc _ _ (shr_apx (uu D i j ^ 5) 160)
    have e : ((uu D i j ^ 5 : ℕ) : ℝ) / 2 ^ 160 / 2 ^ 60 = uR D i j ^ 5 := by unfold uR; push_cast; ring
    rw [e] at a; exact a
  · intro i hi j hj _
    obtain ⟨⟨_, i1⟩, i2, _⟩ := pt_sound hp hi
    obtain ⟨⟨_, j1⟩, j2, _⟩ := pt_sound hp hj
    have a := shr_apx ((en D i + en D j) * v3 D i j) 39
    have ei : en D i ≤ 1048576 := by
      have : (en D i : ℝ) ≤ 1048576 := by rw [i2]; norm_num at i1 ⊢; linarith
      exact_mod_cast this
    have ej : en D j ≤ 1048576 := by
      have : (en D j : ℝ) ≤ 1048576 := by rw [j2]; norm_num at j1 ⊢; linarith
      exact_mod_cast this
    have le : ((en D i + en D j) * v3 D i j) >>> 39 ≤ 8 * v3 D i j := by
      rw [Nat.shiftRight_eq_div_pow]
      refine Nat.div_le_of_le_mul ?_
      calc (en D i + en D j) * v3 D i j ≤ 2097152 * v3 D i j := Nat.mul_le_mul_right _ (by omega)
        _ ≤ 2 ^ 39 * (8 * v3 D i j) := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by norm_num)
    have e : (v8 D i j : ℝ) = 8 * v3 D i j - ((((en D i + en D j) * v3 D i j) >>> 39 : ℕ) : ℝ) := by
      have : v8 D i j = 8 * v3 D i j - ((en D i + en D j) * v3 D i j) >>> 39 := rfl
      rw [this, Nat.cast_sub le]; push_cast; ring
    have b := sc (v8 D i j) (8 * v3 D i j - ((en D i + en D j) * v3 D i j : ℕ) / 2 ^ 39) (by
      rw [e, abs_sub_comm]
      calc _ = |((((en D i + en D j) * v3 D i j) >>> 39 : ℕ) : ℝ) - ((en D i + en D j) * v3 D i j : ℕ) / 2 ^ 39| := by congr 1; ring
        _ ≤ 1 := a)
    have f : (8 * (v3 D i j : ℝ) - ((en D i + en D j) * v3 D i j : ℕ) / 2 ^ 39) / 2 ^ 60 = (8 - 2 * (ep (cR D) i + ep (cR D) j)) * v3R D i j := by
      push_cast; rw [i2, j2]; unfold v3R; ring
    rw [f] at b; exact b
  · exact fun i hi j hj hij => (pr i hi j hj hij).2.2
  · exact fun i j => by unfold tR; positivity
  · exact fun i j => by unfold tR; rw [ta_comm]
  · positivity
  · intro i hi
    have a := (pt_sound hp hi).2.2.1
    unfold aR
    rw [aa_comm D D.n i, a]; norm_num
  · exact fun i _ => by unfold bR; rw [be_comm]
  · intro i hi
    obtain ⟨_, _, _, a, b⟩ := pt_sound hp hi
    have a' : (D.MU * 2 ^ 34 + (∑ j ∈ range D.n, if i = j then (0 : ℝ) else ta D i j) * 2 ^ 24 : ℝ) ≤ be D i D.n * be D i D.n := by
      have := (Nat.cast_le (α := ℝ)).mpr a
      push_cast at this; norm_num at this ⊢; exact this
    have b' : (be D i D.n * be D i D.n : ℝ) ≤ 2 ^ 47 := by
      have := (Nat.cast_le (α := ℝ)).mpr b
      push_cast at this; norm_num at this ⊢; exact this
    have e : ∑ j ∈ range D.n, (if i = j then 0 else tR D i j) = (∑ j ∈ range D.n, if i = j then (0 : ℝ) else ta D i j) / 2 ^ 20 := by
      rw [sum_div]; exact sum_congr rfl fun j _ => by unfold tR; split <;> simp
    have f : bR D i D.n ^ 2 = (be D i D.n * be D i D.n : ℝ) / 2 ^ 44 := by unfold bR; ring
    rw [e, f]
    constructor
    · rw [le_div_iff₀ (by positivity)]; norm_num at a' ⊢; linarith
    · rw [div_le_iff₀ (by positivity)]; norm_num at b' ⊢; linarith

/-- **The theorem of a slab.** -/
theorem slab_sound {T : List LRow} {k0 : ℕ} {r0 : ℝ} {P1 P2 : PSD.Direct.Par} (hT : ∀ q ∈ T, RowOk k0 r0 q) (h1 : prK D T = true) (h2 : ptK D = true) (h3 : ctK D k0 = true)
    (h4 : finP D P1 = true) (h5 : blkK D P2 = true) (h6 : ∀ r s, r ≤ s → s < 3 * D.n + 2 → (slot D.w1 D.M1 ((3 * D.n + 2) * r + s) : ℤ) - 2 ^ D.z1 = mf D r s)
    (h7 : ∀ i j, i < j → j < D.n + 1 → 2 * (rw D i j + rw D j i) ≤ D.Ga * pw D i j) {Y : Fin D.n → V} (hY : ∀ i, ‖Y i‖ = 1) (sy : Stat Y) (r1 : 0 < r0)
    (sep : ∀ i j, i ≠ j → r0 ≤ ‖Y i - Y j‖) {d : ℕ → ℕ → ℝ} (H : Disp Y (cR D) d) (hd : dt D.n d d ≤ D.R2 / 2 ^ 40) (hl : |dt D.n (lR D) d| ≤ D.LM / 2 ^ 40 * dt D.n (lR D) (eR D))
    (g1 : ga D.n (cR D) d 0 1 = 0) (g2 : ga D.n (cR D) d 1 2 = 0) (g3 : ga D.n (cR D) d 2 0 = 0) (hk : kdR D * dt D.n d d + D.KC / 2 ^ 50 ≤ 0) : (D.ET : ℝ) / 2 ^ 60 < CAP.Slab.en Y := by
  have C := cen_sound h1 h2 hT
  unfold ctK at h3
  simp only [and_iff, ble_iff, sh_eq, nmul, nadd] at h3
  obtain ⟨⟨c1, c2, c3, c4⟩, c5, c6, c7, c8, c9⟩ := h3
  have L := lift_sound h5 c1 h7
  have lE := le_eq D
  have LM0 : (0 : ℝ) < D.LM := by exact_mod_cast c7
  have q0 : 0 < dt D.n (lR D) (eR D) := by
    have a : 0 ≤ dt D.n (lR D) (eR D) := by
      by_contra c
      have := mul_neg_of_pos_of_neg (show (0 : ℝ) < D.LM / 2 ^ 40 by positivity) (not_le.mp c)
      linarith [abs_nonneg (dt D.n (lR D) d)]
    refine lt_of_le_of_ne a fun c => ?_
    rw [← lE] at c
    have : le D = 0 := by exact_mod_cast c.symm
    rw [this] at c6; exact absurd c6 (by decide)
  have l0 : 0 < dt D.n (lR D) (lR D) := by
    refine lt_of_le_of_ne (dt_nonneg _ _) fun c => ?_
    have := dt_cs D.n (lR D) (eR D)
    rw [← c, zero_mul] at this
    nlinarith
  -- the three sums as natural numbers
  have sq : ∀ f : ℕ → ℕ → ℤ, ((ab (s3 D fun i a => im (f i a) (f i a)) : ℕ) : ℝ) = dt D.n (fun i a => (f i a : ℝ)) (fun i a => (f i a : ℝ)) := fun f => by
    have p : (0 : ℤ) ≤ s3 D fun i a => im (f i a) (f i a) := by
      rw [s3_eq]; exact sum_nonneg fun i _ => sum_nonneg fun a _ => by rw [im_eq]; exact mul_self_nonneg _
    rw [ab_eq, Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast p), s3_eq]
    unfold dt
    push_cast
    exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => by rw [im_eq]; push_cast; rfl
  have e1 : ((ab (s3 D fun i a => im (lv' D i a) (lv' D i a)) : ℕ) : ℝ) = dt D.n (lR D) (lR D) := sq _
  have e2 : ((ab (s3 D fun i a => im (ev D i a) (ev D i a)) : ℕ) : ℝ) = dt D.n (eR D) (eR D) := sq _
  have e3 : ((ab (le D) : ℕ) : ℝ) = dt D.n (lR D) (eR D) := by rw [ab_eq, Nat.cast_natAbs, Int.cast_abs, lE, abs_of_pos q0]
  have c8 := (Nat.cast_le (α := ℝ)).mpr c8
  have c9 := (Nat.cast_le (α := ℝ)).mpr c9
  have c5 := (Nat.cast_le (α := ℝ)).mpr c5
  push_cast at c5 c8 c9
  rw [e1, e2, e3] at c8
  have dp : (0 : ℝ) < D.dp := by exact_mod_cast c2
  have dq : (0 : ℝ) < D.dq := by exact_mod_cast c3
  refine slab_real hY sy r1 sep C H (fun i j => by unfold aR; rw [aa_comm]) (fun i j => by unfold bR; rw [be_comm]) L eR_zero (E := eR D) (l := lR D) (R2 := D.R2 / 2 ^ 40) (δ := D.dp / D.dq)
    (ob := dt D.n (lR D) (lR D) * dt D.n (eR D) (eR D) / dt D.n (lR D) (eR D) ^ 2) (Θ := D.TH / 2 ^ 116) (B := D.CB / 2 ^ 45) (π := D.PN / 2 ^ 169) (ω := D.OM) (kd := kdR D) (kc := D.KC / 2 ^ 50)
    (t := D.T0 / 2 ^ 89) (lm := D.LM / 2 ^ 40) (by positivity) ?_ ?_ hd (by positivity) l0 q0 (le_of_eq (by field_simp)) ?_ ?_ hl g1 g2 g3 hk (by positivity)
    fun lam => qf_pos h4 h6 (fun i hi => (pt_sound h2 hi).2.1) H.dn lam
  · rw [div_pow]; norm_num at c5 ⊢; linarith
  · rw [div_le_one (by positivity)]; exact_mod_cast c4
  · generalize dt D.n (lR D) (lR D) * dt D.n (eR D) (eR D) = x at c8 ⊢
    have : 4 * (1 + (D.dp : ℝ) / D.dq) * (D.Ga / 2 ^ 124 * (x / dt D.n (lR D) (eR D) ^ 2 * (D.R2 / 2 ^ 40))) = (4 * (D.dq + D.dp) * (D.Ga * x * D.R2)) / (D.dq * dt D.n (lR D) (eR D) ^ 2 * 2 ^ 164) := by
      field_simp
    rw [this, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num at c8 ⊢; linarith
  · have : 4 * (1 + 1 / ((D.dp : ℝ) / D.dq)) * (D.LM / 2 ^ 40) ^ 2 = 4 * (D.dp + D.dq) * (D.LM * D.LM) / (D.dp * 2 ^ 80) := by field_simp
    rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num at c9 ⊢; linarith
end CAP.Slab.K
