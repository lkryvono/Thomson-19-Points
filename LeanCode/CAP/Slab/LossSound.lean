module

public import CAP.Slab.LossKernel
public import CAP.Slab.Sound
public import CAP.Pole.CheckSound

/-! # Soundness of the test of the loss table -/

@[expose] public section

namespace CAP.Slab.K
open CAP CAP.TaylorModel CAP.Pole

variable {σ β ω : ℕ} (gd : Good2 4 2 σ β ω)
/-- the models of the orders 4, 2, 2 in three variables -/
noncomputable def pL : Pat ((ℝ × ℝ) × ℝ) := three 4 2 2 σ β ω gd
noncomputable def mL : Sem ((ℝ × ℝ) × ℝ) := (pL gd).sem
theorem mL_c : (mL gd).c = cL σ β ω := rfl

theorem var_enc {sl i j l : ℕ} (e : sl = slot3 4 2 i j l) (hi : i ≤ 4) (hj : j ≤ 2) (hl : l ≤ 2) (h0 : sl ≠ 0) (lo hi' : ℕ) :
    (mL gd).Enc (varTM (cL σ β ω) sl 4096 lo hi') (fun z => aff 4096 lo hi' (z.1.1 ^ i * z.1.2 ^ j * z.2 ^ l)) := by
  intro ok
  have h := (pL gd).varTM_sound (sl := sl) (by rw [e]; exact three_kp gd hi hj hl) h0 (by rw [e]; exact three_lt gd hi hj hl) 4096 lo hi' ok
  refine h.congr fun z _ => ?_
  have m : (pL gd).mon z sl = z.1.1 ^ i * z.1.2 ^ j * z.2 ^ l := by rw [e]; exact three_mon (Nz := 2) gd hi hj z
  rw [m]; rfl

/-- `ρ³` times the function of a cell -/
noncomputable def lossF (q : LRow) (S u z w : ℝ) : ℝ :=
  2 * (q.t / 65536) * (1 + u * z) ^ 3 - 4 * (w ^ 2 * (3 / 8 * ((1 - u ^ 2) ^ 2 * (1 + u * z) ^ 3) - u ^ 2 * (1 - u ^ 2) * (3 / 2 * (1 + u * z) ^ 2 + 1 / 2) + u ^ 2 * (2 * u ^ 2 - 1) * (1 + u * z) -
    (1 + u * z) ^ 3 * (q.al / 256 * (u - 1 / 2 * (z * (1 - u ^ 2))) ^ 2 - q.be / 1024) ^ 2)) - S / 33554432 * (w * (((1 + u * z) ^ 3 + 2 * (1 + u * z) ^ 2) * u ^ 2 - (1 + u * z) ^ 3))

theorem lossG_sound {q : LRow} {U Z W : TM} {u z w : (ℝ × ℝ) × ℝ → ℝ} (hU : (mL gd).Enc U u) (hZ : (mL gd).Enc Z z) (hW : (mL gd).Enc W w) (h : lossG (cL σ β ω) q U Z W = true) :
    ∀ x ∈ (mL gd).D, 0 < lossF q (q.s1 * q.s1) (u x) (z x) (w x) ∧ 0 < lossF q (q.s2 * q.s2) (u x) (z x) (w x) := by
  unfold lossG at h
  simp only [withTM_apply, and_iff] at h
  have R := (hU.mul hZ).oneP
  have V := hU.rmul hU
  have Q := V.oneM
  have R2 := R.rmul R
  have R3 := R2.rmul R
  have H := hU.rsub ((hZ.mul Q).ratQ 1 2)
  have H2 := H.rmul H
  have F := (H2.ratQ (Int.ofNat q.al) 256).rsub (Sem.cstQ_enc (M := mL gd) (Int.ofNat q.be) 1024)
  have F2 := F.rmul F
  have L1 := ((Q.rmul Q).mul R3).ratQ 3 8
  have K := (R2.ratQ 3 2).radd (Sem.cstQ_enc (M := mL gd) 1 2)
  have L2 := (V.rmul Q).rmul K
  have L3 := (V.rmul ((V.natM 2).rsub (Sem.cstQ_enc (M := mL gd) 1 1))).rmul R
  have Lp := (L1.rsub L2).radd L3
  have G := Lp.rsub (R3.mul F2)
  have W2 := hW.rmul hW
  have A := (R3.ratQ (Int.ofNat (Nat.mul 2 q.t)) 65536).rsub ((W2.mul G).natM 4)
  have B := hW.rmul (((R3.radd (R2.natM 2)).mul V).rsub R3)
  have T := fun S : ℕ => A.rsub (B.ratQ (Int.ofNat S) 33554432)
  have pos : ∀ {T : TM} {f : (ℝ × ℝ) × ℝ → ℝ}, (mL gd).Enc T f → pos3 (cL σ β ω) 9 45 T = true → ∀ x ∈ (mL gd).D, 0 < f x := by
    intro T f hT hp
    have ok : T.ok = true := by unfold pos3 at hp; exact (Bool.and_eq_true_iff.mp hp).1
    exact pos3_sound gd (by norm_num) (by norm_num) (by norm_num) (hT ok) hp
  intro x hx
  have a := pos (T (Nat.mul q.s1 q.s1)) h.1 x hx
  have b := pos (T (Nat.mul q.s2 q.s2)) h.2 x hx
  constructor
  · refine lt_of_lt_of_eq a ?_
    unfold lossF
    simp only [nmul, Int.ofNat_eq_natCast]; push_cast; ring
  · refine lt_of_lt_of_eq b ?_
    unfold lossF
    simp only [nmul, Int.ofNat_eq_natCast]; push_cast; ring

include gd in
/-- **The tree of a cell** at an admissible point. -/
theorem lossB_sound {q : LRow} {u z w : ℝ} (hadm : (131 / 200 : ℝ) ≤ q.s2 / 4096 * (1 + u * z)) (hz : 0 ≤ z) : ∀ (t : Bt) (u0 u1 z0 z1 w0 w1 : ℕ), u0 < u1 → z0 < z1 → w0 < w1 →
    lossB (cL σ β ω) q t u0 u1 z0 z1 w0 w1 = true → (u0 : ℝ) ≤ (u + 1) * 4096 → (u + 1) * 4096 ≤ u1 → (z0 : ℝ) ≤ z * 4096 → z * 4096 ≤ z1 → (w0 : ℝ) ≤ w * 4096 → w * 4096 ≤ w1 →
      0 < lossF q (q.s1 * q.s1) u z w ∧ 0 < lossF q (q.s2 * q.s2) u z w := by
  intro t
  induction t with
  | leaf =>
    intro u0 u1 z0 z1 w0 w1 k1 k2 k3 h a1 a2 b1 b2 c1 c2
    have h : withTM (rf (cL σ β ω) (addC (cL σ β ω) true (cL σ β ω).twoS 0 (varTM (cL σ β ω) 1 4096 u0 u1))) (fun U => withTM (varTM (cL σ β ω) 9 4096 z0 z1) fun Z => withTM (varTM (cL σ β ω) 45 4096 w0 w1) fun W => lossG (cL σ β ω) q U Z W) = true := h
    simp only [withTM_apply] at h
    obtain ⟨x, hx, ex⟩ := aff_surj (den := 4096) (by norm_num) k1 (u := u + 1) (by exact_mod_cast a1) (by exact_mod_cast a2)
    obtain ⟨y, hy, ey⟩ := aff_surj (den := 4096) (by norm_num) k2 (u := z) (by exact_mod_cast b1) (by exact_mod_cast b2)
    obtain ⟨v, hv, ev⟩ := aff_surj (den := 4096) (by norm_num) k3 (u := w) (by exact_mod_cast c1) (by exact_mod_cast c2)
    have eU := (var_enc gd (sl := 1) (i := 1) (j := 0) (l := 0) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) u0 u1).subOne
    have eZ := var_enc gd (sl := 9) (i := 0) (j := 1) (l := 0) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) z0 z1
    have eW := var_enc gd (sl := 45) (i := 0) (j := 0) (l := 1) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) w0 w1
    have key := lossG_sound gd eU eZ eW h ((x, y), v) ⟨⟨hx, hy⟩, hv⟩
    simp only [pow_one, pow_zero, mul_one, one_mul, ex, ey, ev, add_sub_cancel_right] at key
    exact key
  | out =>
    intro u0 u1 z0 z1 w0 w1 _ _ _ h _ a2 b1 _ _ _
    obtain ⟨h1, h2⟩ := and_iff.mp h
    have h1 : u1 ≤ 4096 := ble_iff.mp h1
    have h2 : 200 * q.s2 * (16777216 - (4096 - u1) * z0) < 536576 * 16777216 := blt_iff.mp h2
    exfalso
    -- the largest value of `1 + u z` on the box
    have u1' : (u1 : ℝ) ≤ 4096 := by exact_mod_cast h1
    have p : ((4096 : ℝ) - u1) * z0 ≤ 16777216 * (-(u * z)) := by
      have x1 : (4096 : ℝ) - u1 ≤ 4096 * -u := by linarith
      have x2 : 0 ≤ (4096 : ℝ) - u1 := by linarith
      have := mul_le_mul x1 b1 (Nat.cast_nonneg _) (x2.trans x1)
      linarith
    have sub : (16777216 : ℝ) - (4096 - u1) * z0 ≤ ((16777216 - (4096 - u1) * z0 : ℕ) : ℝ) := by
      have : (16777216 : ℝ) ≤ ((16777216 - (4096 - u1) * z0 : ℕ) : ℝ) + (4096 - u1 : ℕ) * z0 := by exact_mod_cast Nat.sub_le_iff_le_add.mp le_rfl
      rw [Nat.cast_sub h1] at this
      push_cast at this; linarith
    have h3 : (200 * q.s2 * (16777216 - (4096 - u1) * z0 : ℕ) : ℝ) < 536576 * 16777216 := by exact_mod_cast h2
    have q2 : (0 : ℝ) ≤ q.s2 := Nat.cast_nonneg _
    have g : (q.s2 : ℝ) * (16777216 * (1 + u * z)) ≤ q.s2 * ((16777216 - (4096 - u1) * z0 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left (by linarith) q2
    linarith
  | cu m a b ia ib =>
    intro u0 u1 z0 z1 w0 w1 k1 k2 k3 h a1 a2 b1 b2 c1 c2
    obtain ⟨h1, h2⟩ := and_iff.mp h
    obtain ⟨m1, m2⟩ := and_iff.mp h1
    obtain ⟨h3, h4⟩ := and_iff.mp h2
    rcases le_total ((u + 1) * 4096) m with g | g
    · exact ia _ _ _ _ _ _ (blt_iff.mp m1) k2 k3 h3 a1 g b1 b2 c1 c2
    · exact ib _ _ _ _ _ _ (blt_iff.mp m2) k2 k3 h4 g a2 b1 b2 c1 c2
  | cz m a b ia ib =>
    intro u0 u1 z0 z1 w0 w1 k1 k2 k3 h a1 a2 b1 b2 c1 c2
    obtain ⟨h1, h2⟩ := and_iff.mp h
    obtain ⟨m1, m2⟩ := and_iff.mp h1
    obtain ⟨h3, h4⟩ := and_iff.mp h2
    rcases le_total (z * 4096) m with g | g
    · exact ia _ _ _ _ _ _ k1 (blt_iff.mp m1) k3 h3 a1 a2 b1 g c1 c2
    · exact ib _ _ _ _ _ _ k1 (blt_iff.mp m2) k3 h4 a1 a2 g b2 c1 c2
  | cw m a b ia ib =>
    intro u0 u1 z0 z1 w0 w1 k1 k2 k3 h a1 a2 b1 b2 c1 c2
    obtain ⟨h1, h2⟩ := and_iff.mp h
    obtain ⟨m1, m2⟩ := and_iff.mp h1
    obtain ⟨h3, h4⟩ := and_iff.mp h2
    rcases le_total (w * 4096) m with g | g
    · exact ia _ _ _ _ _ _ k1 k2 (blt_iff.mp m1) h3 a1 a2 b1 b2 c1 g
    · exact ib _ _ _ _ _ _ k1 k2 (blt_iff.mp m2) h4 a1 a2 b1 b2 g c2

include gd in
/-- **Soundness of the test of a cell.** -/
theorem lossT_sound {k0 zm : ℕ} {q : LRow} {t : Bt} (h : lossT σ β ω k0 q zm t = true) : RowOk k0 (131 / 200) q := by
  unfold lossT at h
  simp only [and_iff, ble_iff, nmul] at h
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, h6, h7⟩, h8⟩ := h
  refine ⟨?_, h1, h2, h3, h4⟩
  intro s u z w s1 s2 u1 u2 z0 zK hr w0 w2
  have s0 : 0 < s := lt_of_lt_of_le (by have : (0 : ℝ) < q.s1 := by exact_mod_cast h5
                                        positivity) s1
  have ρ0 : 0 < 1 + u * z := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) hr) s0.le
  have adm : (131 / 200 : ℝ) ≤ q.s2 / 4096 * (1 + u * z) := hr.trans (mul_le_mul_of_nonneg_right (by norm_num at s2 ⊢; exact s2) ρ0.le)
  have zz : z * 4096 ≤ zm := by
    have a : (k0 * 4096 : ℝ) ≤ zm * q.s1 := by exact_mod_cast h7
    have b : z * (q.s1 / 2 ^ 12) ≤ k0 / 2 ^ 12 := (mul_le_mul_of_nonneg_left s1 z0).trans zK
    have c : (0 : ℝ) < q.s1 := by exact_mod_cast h5
    refine le_of_mul_le_mul_right ?_ c
    norm_num at b; linarith
  obtain ⟨p1, p2⟩ := lossB_sound gd adm z0 t 0 8192 0 zm 0 8192 (by norm_num) (by omega) (by norm_num) h8 (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) zz (by push_cast; linarith) (by push_cast; linarith)
  -- the function is linear in the square of the chord
  have sq1 : (q.s1 * q.s1 : ℝ) ≤ s ^ 2 * 16777216 := by
    have := mul_self_le_mul_self (by positivity) s1
    norm_num at this ⊢; linarith
  have sq2 : s ^ 2 * 16777216 ≤ (q.s2 * q.s2 : ℝ) := by
    have := mul_self_le_mul_self s0.le s2
    norm_num at this ⊢; linarith
  have lin : ∀ S : ℝ, lossF q S u z w = lossF q 0 u z w + S * (-(w * (((1 + u * z) ^ 3 + 2 * (1 + u * z) ^ 2) * u ^ 2 - (1 + u * z) ^ 3)) / 33554432) := fun S => by unfold lossF; ring
  have pos : 0 < lossF q (s ^ 2 * 16777216) u z w := by
    rw [lin] at p1 p2 ⊢
    generalize -(w * (((1 + u * z) ^ 3 + 2 * (1 + u * z) ^ 2) * u ^ 2 - (1 + u * z) ^ 3)) / 33554432 = B at p1 p2 ⊢
    rcases le_total 0 B with g | g
    · have := mul_le_mul_of_nonneg_right sq1 g; linarith
    · have := mul_le_mul_of_nonpos_right sq2 g; linarith
  have r3 : 0 < (1 + u * z) ^ 3 := by positivity
  refine le_of_mul_le_mul_right ?_ r3
  have e : 2 * ((q.t : ℝ) / 2 ^ 16) * (1 + u * z) ^ 3 - (4 * (lam u (1 + u * z) - (q.al / 2 ^ 8 * (u - z * (1 - u ^ 2) / 2) ^ 2 - q.be / 2 ^ 10) ^ 2) * w ^ 2 + s ^ 2 * kap u (1 + u * z) * w / 2) * (1 + u * z) ^ 3 =
      lossF q (s ^ 2 * 16777216) u z w := by
    unfold lossF lam kap
    field_simp
    ring
  linarith
end CAP.Slab.K
