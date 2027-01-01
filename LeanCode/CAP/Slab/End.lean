module

public import CAP.Slab.Cover
public import CAP.Slab.Tiny

/-!
# The slabs of the minimizer

The energy in the slab of the minimizer is at least a number close to the least energy plus a multiple of `|d|²`, minus a small constant. So a configuration with at most the least
energy has a small displacement (`first_sound`), and close to the critical configuration `X` it is `X` (`last_sound`).
-/

@[expose] public section

namespace CAP.Slab.K
open CAP
/-- the displacement of a configuration with a small energy is at most `R / 2^40` -/
noncomputable def enK (D : Dat) (R : Nat) : Bool := and (cond D.kd false true) (and (Nat.ble 1 D.KD) (ps (is (of (Nat.mul D.KD R)) (im D.KC (of 1024)))))
/-- the numbers of the last step: `EP / 2^30` the distance of the critical configuration from the centre, `RR / 2^40` the square of the distance of two configurations,
`TT / 2^8` the sums of the fourth powers of `1/s` -/
noncomputable def tiK (D : Dat) (R EP RR TT : Nat) : Bool :=
  and (and (cond D.kd false true) (and (Nat.beq D.T0 0) (and (Nat.ble D.MU 2048) (and (Nat.ble 1 EP) (and (Nat.ble EP 262144) (Nat.ble RR 268435456))))))
    (and (Nat.ble (Nat.add (Nat.mul (Nat.mul 2 R) 1048576) (Nat.mul (Nat.mul 2 D.n) (Nat.mul EP EP))) (Nat.mul RR 1048576))
      (and (al D.n fun i => Nat.ble (sn D.n fun j => cond (Nat.beq i j) 0 (Nat.pow (uu D i j) 4)) (sh TT 168))
        (Nat.blt (Nat.add (Nat.mul (Nat.mul 2 TT) (Nat.add (Nat.mul EP 1073741824) (Nat.mul 48 (Nat.mul RR 4096)))) (Nat.add (Nat.mul (Nat.mul 32 RR) 1048576)
          (Nat.mul (Nat.add 128 (Nat.mul 3 (Nat.mul D.OM D.n))) (Nat.mul EP EP)))) (sh D.KD 40))))

open Finset
open scoped RealInnerProductSpace
variable {D : Dat}

theorem kd_neg (h : cond D.kd false true = true) : kdR D = -(D.KD / 2 ^ 20) := by
  have : D.kd = false := by cases e : D.kd with
    | false => rfl
    | true => rw [e] at h; exact absurd h Bool.false_ne_true
  unfold kdR; rw [this]; simp only [Bool.false_eq_true, if_false]; ring

/-- **A configuration with a small energy in the slab of the minimizer.** -/
theorem first_sound {r0 : ℝ} {R : ℕ} (G : Good D r0) (h : enK D R = true) {Y : Fin D.n → V} (hY : ∀ i, ‖Y i‖ = 1) (sy : Stat Y) (sep : ∀ i j, i ≠ j → r0 ≤ ‖Y i - Y j‖)
    (hE : CAP.Slab.en Y ≤ (D.ET : ℝ) / 2 ^ 60) {d : ℕ → ℕ → ℝ} (H : Disp Y (cR D) d) (hd : dt D.n d d ≤ D.R2 / 2 ^ 40) (hl : |dt D.n (lR D) d| ≤ D.LM / 2 ^ 40 * dt D.n (lR D) (eR D))
    (g1 : ga D.n (cR D) d 0 1 = 0) (g2 : ga D.n (cR D) d 1 2 = 0) (g3 : ga D.n (cR D) d 2 0 = 0) : dt D.n d d ≤ R / 2 ^ 40 := by
  obtain ⟨h1, h2, h3⟩ := and_iff.mp h |>.imp_right and_iff.mp
  have h2 : 1 ≤ D.KD := ble_iff.mp h2
  have h3 := cast_nn (ps_iff.mp h3)
  simp only [is_eq, im_eq, of_eq, nmul] at h3
  push_cast at h3
  by_contra c
  have c := not_le.mp c
  refine absurd (G Y hY sy sep d H hd hl g1 g2 g3 ?_) (not_lt.mpr hE)
  have K : (0 : ℝ) < D.KD / 2 ^ 20 := by have : (1 : ℝ) ≤ D.KD := by exact_mod_cast h2
                                         positivity
  have a := mul_lt_mul_of_pos_left c K
  rw [kd_neg h1]
  norm_num at a h3 ⊢
  linarith

theorem sub_sq_le (a b : ℝ) : (a - b) ^ 2 ≤ 2 * (a * a) + 2 * b ^ 2 := by nlinarith [sq_nonneg (a + b)]
/-- the sums of the fourth powers -/
theorem fourth_sum {i TT : ℕ} (a : (sn D.n fun j => cond (Nat.beq i j) 0 (Nat.pow (uu D i j) 4)) ≤ sh TT 168) :
    ∑ j ∈ range D.n, (if i = j then 0 else uR D i j ^ 4) ≤ (TT : ℝ) / 2 ^ 8 := by
  rw [sn_eq, sh_eq] at a
  have a' : ((∑ j ∈ range D.n, cond (Nat.beq i j) 0 (Nat.pow (uu D i j) 4) : ℕ) : ℝ) ≤ TT * 2 ^ 168 := by
    have := (Nat.cast_le (α := ℝ)).mpr a
    rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this
  rw [Nat.cast_sum] at a'
  have e : ∑ j ∈ range D.n, (if i = j then 0 else uR D i j ^ 4) = (∑ j ∈ range D.n, ((cond (Nat.beq i j) 0 (Nat.pow (uu D i j) 4) : ℕ) : ℝ)) / 2 ^ 176 := by
    rw [sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [cond_beq]
    split
    · rw [Nat.cast_zero, zero_div]
    · rw [show ((Nat.pow (uu D i j) 4 : ℕ) : ℝ) = (uu D i j : ℝ) ^ 4 from Nat.cast_pow _ _]; unfold uR; rw [div_pow, ← pow_mul]
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ ≤ (TT : ℝ) * 2 ^ 168 * 2 ^ 8 := mul_le_mul_of_nonneg_right a' (by positivity)
    _ = _ := by rw [mul_assoc, ← pow_add]

/-- **The last step**: near the critical configuration `X` a configuration with at most the energy of `X` is `X`, up to an orthogonal map. -/
theorem last_sound {T : List LRow} {k0 : ℕ} {r0 : ℝ} {P1 P2 : PSD.Direct.Par} (hT : ∀ q ∈ T, RowOk k0 r0 q) (h1 : prK D T = true) (h2 : ptK D = true) (h3 : ctK D k0 = true)
    (h4 : finP D P1 = true) (h5 : blkK D P2 = true) (h6 : ∀ r s, r ≤ s → s < 3 * D.n + 2 → (slot D.w1 D.M1 ((3 * D.n + 2) * r + s) : ℤ) - 2 ^ D.z1 = mf D r s) {R EP RR TT : ℕ}
    (h : tiK D R EP RR TT = true) {X Y : Fin D.n → V} (hX : ∀ i, ‖X i‖ = 1) (hY : ∀ i, ‖Y i‖ = 1) (sX : Stat X) (sY : Stat Y) (sepX : ∀ i j, i ≠ j → 13 / 20 ≤ ‖X i - X j‖)
    (sepY : ∀ i j, i ≠ j → 0 < ‖Y i - Y j‖) (cl : ∀ i : Fin D.n, (X i 0 - cR D i 0) ^ 2 + (X i 1 - cR D i 1) ^ 2 + (X i 2 - cR D i 2) ^ 2 ≤ ((EP : ℝ) / 2 ^ 30) ^ 2) {d : ℕ → ℕ → ℝ}
    (H : Disp Y (cR D) d) (hd : dt D.n d d ≤ R / 2 ^ 40) (hE : CAP.Slab.en Y ≤ CAP.Slab.en X) : ∃ Q : V ≃ₗᵢ[ℝ] V, ∀ i, Q (Y i) = X i := by
  unfold tiK at h
  simp only [and_iff] at h
  obtain ⟨⟨kd, t0, mu, e1, e2, rr⟩, s1, s2, s3⟩ := h
  have t0 : D.T0 = 0 := beq_iff.mp t0
  have mu : D.MU ≤ 2048 := ble_iff.mp mu
  have e1 : 1 ≤ EP := ble_iff.mp e1
  have e2 : EP ≤ 262144 := ble_iff.mp e2
  have rr : RR ≤ 268435456 := ble_iff.mp rr
  have s1 : 2 * R * 1048576 + 2 * D.n * (EP * EP) ≤ RR * 1048576 := ble_iff.mp s1
  have s3 := blt_iff.mp s3
  rw [sh_eq] at s3
  have s3 : 2 * TT * (EP * 1073741824 + 48 * (RR * 4096)) + (32 * RR * 1048576 + (128 + 3 * (D.OM * D.n)) * (EP * EP)) < D.KD * 2 ^ 40 := s3
  have e1' : (1 : ℝ) ≤ EP := by exact_mod_cast e1
  have e2' : (EP : ℝ) ≤ 262144 := by exact_mod_cast e2
  have rr' : (RR : ℝ) ≤ 268435456 := by exact_mod_cast rr
  have mu' : (D.MU : ℝ) ≤ 2048 := by exact_mod_cast mu
  have s1' : (2 * R * 1048576 + 2 * D.n * (EP * EP) : ℝ) ≤ RR * 1048576 := by exact_mod_cast s1
  have s3' : (2 * TT * (EP * 1073741824 + 48 * (RR * 4096)) + (32 * RR * 1048576 + (128 + 3 * (D.OM * D.n)) * (EP * EP)) : ℝ) < D.KD * 2 ^ 40 := by exact_mod_cast s3
  have C := cen_sound h1 h2 hT
  -- the facts about the quadratic function
  have k0' : ∀ d, 0 ≤ qf D.n (kR D) d := fun d => by
    have := blk_sound h5 (fun _ _ => 0) d
    have z : qf D.n (nR D) (fun _ _ => 0) = 0 := by unfold qf; simp
    rw [z] at this; simpa using this
  unfold ctK at h3
  simp only [and_iff, ble_iff] at h3
  have q0 : dt D.n (lR D) (eR D) ≠ 0 := fun e => by
    rw [← le_eq] at e
    have : le D = 0 := by exact_mod_cast e
    have c6 := h3.2.2.1
    rw [this] at c6; exact absurd c6 (by decide)
  -- the alignment
  obtain ⟨Q, gX, near⟩ := Align.align_near X Y
  refine ⟨Q, fun i => ?_⟩
  have sum : ∑ i, ‖Y i - X i‖ ^ 2 ≤ RR / 2 ^ 40 := by
    have one : ∀ i : Fin D.n, ‖Y i - X i‖ ^ 2 ≤ 2 * ip (d i) (d i) + 2 * ((EP : ℝ) / 2 ^ 30) ^ 2 := fun i => by
      have c := cl i
      have a : ∀ a : Fin 3, (Y i - X i) a = d i a - (X i a - cR D i a) := fun a => by rw [PiLp.sub_apply, H.eq]; ring
      rw [nq3, a, a, a]
      unfold ip
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
      have q := sub_sq_le (d i 0) (X i 0 - cR D i 0); have q' := sub_sq_le (d i 1) (X i 1 - cR D i 1); have q'' := sub_sq_le (d i 2) (X i 2 - cR D i 2)
      linarith
    refine (sum_le_sum fun i _ => one i).trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_range (fun i => ip (d i) (d i)), ← dt_ip]
    rw [le_div_iff₀ (by positivity)] at hd ⊢
    norm_num at hd s1' ⊢
    linarith
  have key := tiny (X := X) (Y := fun i => Q (Y i)) (ε := (EP : ℝ) / 2 ^ 30) (R := RR / 2 ^ 40) (T := TT / 2 ^ 8) hX (fun i => (Q.norm_map _).trans (hY i)) sX (stat_map Q sY) sepX
    (fun i j e => by rw [← map_sub, Q.norm_map]; exact sepY i j e) C (fun i j => by unfold uR; rw [uu_comm])
    (fun d dn lam => by have := qf_pos h4 h6 (fun i hi => (pt_sound h2 hi).2.1) dn lam; rwa [t0, Nat.cast_zero, zero_div] at this)
    (by positivity) (by positivity) (Nat.cast_nonneg _) (by rw [div_le_iff₀ (by positivity)]; norm_num; linarith) k0' q0 cl (by norm_num; linarith) (by norm_num; linarith)
    (near.trans sum) (by norm_num; linarith) gX (fun i hi => ?_) ?_ (by rw [en_map]; exact hE)
  · exact congrFun key i
  · exact fourth_sum (ble_iff.mp (al_iff.mp s2 i hi))
  · rw [kd_neg kd, neg_neg]
    rw [lt_div_iff₀ (by positivity)]
    norm_num at s3' ⊢
    linarith
end CAP.Slab.K
