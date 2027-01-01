module

public import CAP.Slab.Read

/-! # The data of the lifting lemma from the tests of the kernel -/

@[expose] public section

namespace CAP.Slab.K
open Finset CAP

variable {D : Dat}

theorem mN_zero (e k f : ℕ) : mN D D.n e k f = 0 ∧ mN D k f D.n e = 0 := by
  have b : Nat.blt D.n D.n = false := by rw [← Bool.not_eq_true, blt_iff]; exact lt_irrefl _
  unfold mN
  constructor
  · rw [show and (Nat.blt D.n D.n) (Nat.blt k D.n) = false from by rw [b]; rfl]; rfl
  · rw [show and (Nat.blt k D.n) (Nat.blt D.n D.n) = false from by rw [b]; exact Bool.and_false _]; rfl

/-- **The matrix of the blocks**: `2 Cl ⟨a, d⟩ ≤ N a + K2 d`. -/
theorem blk_sound {P : PSD.Direct.Par} (h : blkK D P = true) (a d : ℕ → ℕ → ℝ) :
    2 * (D.Cl : ℝ) * ∑ i ∈ range D.n, ∑ e ∈ range 3, a i e * d i e ≤ qf D.n (nR D) a + qf D.n (kR D) d := by
  unfold blkK at h
  simp only [and_iff] at h
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7⟩ := h
  have h1 : P.n = 6 * D.n := beq_iff.mp h1
  have h2 := beq_iff.mp h2
  have h3 := beq_iff.mp h3
  have h4 : D.Cl ≤ 2 ^ D.z2 := ble_iff.mp h4
  have h6 : ∀ r < 3 * D.n, ∀ s < 3 * D.n, slot D.w2 D.M2 (6 * D.n * r + (3 * D.n + s)) = if r = s then 2 ^ D.z2 - D.Cl else 2 ^ D.z2 := fun r hr s hs => by
    have := beq_iff.mp (al_iff.mp (al_iff.mp h6 r hr) s hs)
    rw [cond_beq] at this; exact this
  let v : ℕ → ℝ := fun r => if r < 3 * D.n then a (r / 3) (r % 3) else d ((r - 3 * D.n) / 3) ((r - 3 * D.n) % 3)
  have p := PSD.Direct.pd_sound h7 v
  have p0 : 0 ≤ ∑ i ∈ range P.n, ∑ j ∈ range P.n, (PSD.Direct.ent P D.M2 i j : ℝ) * v i * v j := le_trans (mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)) p
  rw [h1, show 6 * D.n = 3 * D.n + 3 * D.n by ring] at p0
  have v1 : ∀ r < 3 * D.n, v r = a (r / 3) (r % 3) := fun r hr => if_pos hr
  have v2 : ∀ r, v (3 * D.n + r) = d (r / 3) (r % 3) := fun r => by
    show (if 3 * D.n + r < 3 * D.n then _ else _) = _
    rw [if_neg (by omega), Nat.add_sub_cancel_left]
  have en : ∀ r s, PSD.Direct.ent P D.M2 r s = (slot D.w2 D.M2 (6 * D.n * min r s + max r s) : ℤ) - 2 ^ D.z2 := fun r s => by unfold PSD.Direct.ent; rw [h1, h2, h3]
  have A : ∑ r ∈ range (3 * D.n), ∑ s ∈ range (3 * D.n), (PSD.Direct.ent P D.M2 r s : ℝ) * v r * v s = qf D.n (nR D) a := by
    unfold qf
    rw [← sum3 D.n fun i e => ∑ j ∈ range D.n, ∑ f ∈ range 3, nR D i e j f * a i e * a j f]
    refine sum_congr rfl fun r hr => ?_
    rw [← sum3 D.n fun j f => nR D (r / 3) (r % 3) j f * a (r / 3) (r % 3) * a j f]
    refine sum_congr rfl fun s hs => ?_
    have hr := mem_range.mp hr
    have hs := mem_range.mp hs
    rw [v1 r hr, v1 s hs]
    have : PSD.Direct.ent P D.M2 r s = mN D (r / 3) (r % 3) (s / 3) (s % 3) := by
      unfold mN
      rw [show and (Nat.blt (r / 3) D.n) (Nat.blt (s / 3) D.n) = true from and_iff.mpr ⟨blt_iff.mpr (by omega), blt_iff.mpr (by omega)⟩]
      show _ = rd _ _ _ _
      rw [rd_eq, sy_eq, en, show Nat.add (Nat.mul 3 (r / 3)) (r % 3) = r from Nat.div_add_mod r 3, show Nat.add (Nat.mul 3 (s / 3)) (s % 3) = s from Nat.div_add_mod s 3]
      push_cast; rfl
    rw [this]; rfl
  have B : ∑ r ∈ range (3 * D.n), ∑ s ∈ range (3 * D.n), (PSD.Direct.ent P D.M2 (3 * D.n + r) (3 * D.n + s) : ℝ) * v (3 * D.n + r) * v (3 * D.n + s) = qf D.n (kR D) d := by
    unfold qf
    rw [← sum3 D.n fun i e => ∑ j ∈ range D.n, ∑ f ∈ range 3, kR D i e j f * d i e * d j f]
    refine sum_congr rfl fun r _ => ?_
    rw [← sum3 D.n fun j f => kR D (r / 3) (r % 3) j f * d (r / 3) (r % 3) * d j f]
    refine sum_congr rfl fun s _ => ?_
    rw [v2, v2]
    have : PSD.Direct.ent P D.M2 (3 * D.n + r) (3 * D.n + s) = mK D (r / 3) (r % 3) (s / 3) (s % 3) := by
      unfold mK
      rw [rd_eq, sy_eq, en, show Nat.add (Nat.mul 3 (r / 3)) (r % 3) = r from Nat.div_add_mod r 3, show Nat.add (Nat.mul 3 (s / 3)) (s % 3) = s from Nat.div_add_mod s 3]
      push_cast; rfl
    rw [this]; rfl
  have off : ∀ r < 3 * D.n, ∀ s < 3 * D.n, (PSD.Direct.ent P D.M2 r (3 * D.n + s) : ℝ) = if r = s then -(D.Cl : ℝ) else 0 := fun r hr s hs => by
    rw [en, min_eq_left (by omega), max_eq_right (by omega), h6 r hr s hs]
    split
    · rw [Nat.cast_sub h4]; push_cast; ring
    · push_cast; ring
  have O : ∑ r ∈ range (3 * D.n), ∑ s ∈ range (3 * D.n), (PSD.Direct.ent P D.M2 r (3 * D.n + s) : ℝ) * v r * v (3 * D.n + s) = -(D.Cl : ℝ) * ∑ i ∈ range D.n, ∑ e ∈ range 3, a i e * d i e := by
    rw [← sum3 D.n fun i e => a i e * d i e, mul_sum]
    refine sum_congr rfl fun r hr => ?_
    rw [sum_congr rfl fun s hs => by rw [off r (mem_range.mp hr) s (mem_range.mp hs), ite_mul, ite_mul, zero_mul, zero_mul], sum_ite_eq, if_pos hr, v1 r (mem_range.mp hr), v2]; ring
  have O' : ∑ r ∈ range (3 * D.n), ∑ s ∈ range (3 * D.n), (PSD.Direct.ent P D.M2 (3 * D.n + r) s : ℝ) * v (3 * D.n + r) * v s = -(D.Cl : ℝ) * ∑ i ∈ range D.n, ∑ e ∈ range 3, a i e * d i e := by
    rw [← O, sum_comm]
    exact sum_congr rfl fun r _ => sum_congr rfl fun s _ => by rw [en, en, min_comm, max_comm]; ring
  rw [sum_range_add] at p0
  simp only [sum_range_add, sum_add_distrib] at p0
  rw [A, B, O, O'] at p0
  linarith

/-! ### The traces -/
theorem df_x (i j a : ℕ) : df (cR D) i j a = (xx D i j a : ℝ) / 2 ^ 20 := by rw [xx_real]; unfold df cR; ring
theorem zz_eq (i j l e f : ℕ) : zz D i j l e f = mN D i e i f - mN D i e l f - mN D j e i f + mN D j e l f := by unfold zz; rw [ia_eq, is_eq, is_eq]; ring
theorem tr_eq (i j l : ℕ) : trp (fm (cR D) (aR D) (bR D)) (nR D) i j l = (tr D i j l : ℝ) / 2 ^ 124 := by
  have t : tr D i j l = aa D i j * aa D i l * (xx D i j 0 * xx D i l 0 + xx D i j 1 * xx D i l 1 + xx D i j 2 * xx D i l 2) *
        (xx D i j 0 * (zz D i j l 0 0 * xx D i l 0 + zz D i j l 0 1 * xx D i l 1 + zz D i j l 0 2 * xx D i l 2) + xx D i j 1 * (zz D i j l 1 0 * xx D i l 0 + zz D i j l 1 1 * xx D i l 1 + zz D i j l 1 2 * xx D i l 2) +
          xx D i j 2 * (zz D i j l 2 0 * xx D i l 0 + zz D i j l 2 1 * xx D i l 1 + zz D i j l 2 2 * xx D i l 2)) -
      aa D i j * (be D i l * 2 ^ 40) * (xx D i j 0 * (zz D i j l 0 0 * xx D i j 0 + zz D i j l 0 1 * xx D i j 1 + zz D i j l 0 2 * xx D i j 2) +
          xx D i j 1 * (zz D i j l 1 0 * xx D i j 0 + zz D i j l 1 1 * xx D i j 1 + zz D i j l 1 2 * xx D i j 2) + xx D i j 2 * (zz D i j l 2 0 * xx D i j 0 + zz D i j l 2 1 * xx D i j 1 + zz D i j l 2 2 * xx D i j 2)) -
      be D i j * 2 ^ 40 * aa D i l * (xx D i l 0 * (zz D i j l 0 0 * xx D i l 0 + zz D i j l 0 1 * xx D i l 1 + zz D i j l 0 2 * xx D i l 2) +
          xx D i l 1 * (zz D i j l 1 0 * xx D i l 0 + zz D i j l 1 1 * xx D i l 1 + zz D i j l 1 2 * xx D i l 2) + xx D i l 2 * (zz D i j l 2 0 * xx D i l 0 + zz D i j l 2 1 * xx D i l 1 + zz D i j l 2 2 * xx D i l 2)) +
      be D i j * 2 ^ 40 * (be D i l * 2 ^ 40) * (zz D i j l 0 0 + zz D i j l 1 1 + zz D i j l 2 2) := by
    unfold tr
    simp only [ia_eq, ng_eq, im_eq, i3_eq, of_eq, sh_eq]
    push_cast; ring
  have z : ∀ e f, (zz D i j l e f : ℝ) = nR D i e i f - nR D i e l f - nR D j e i f + nR D j e l f := fun e f => by rw [zz_eq]; push_cast; rfl
  rw [t]
  push_cast
  unfold trp fm
  simp only [← z, df_x]
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℕ → ℝ, ∀ e f, (zz D i j l e f : ℝ) = w e f := ⟨_, fun _ _ => rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℕ → ℝ, ∀ e, (xx D i j e : ℝ) = x e := ⟨_, fun _ => rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℕ → ℝ, ∀ e, (xx D i l e : ℝ) = y e := ⟨_, fun _ => rfl⟩
  simp only [hw, hx, hy, sum_range_succ, range_zero, sum_empty, zero_add, if_pos, Nat.zero_ne_one, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
    one_ne_zero, if_false]
  unfold aR bR
  ring
end CAP.Slab.K
