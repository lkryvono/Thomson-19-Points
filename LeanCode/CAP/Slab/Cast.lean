module

public import CAP.Slab.Kernel
public import CAP.Slab.Real
public import CAP.PSD.DirectSound

/-! # The integer operations of the slab test, and its sums -/

@[expose] public section

namespace CAP.Slab.K
open Finset CAP

theorem sb_eq (m n : ℕ) : sb m n = (m : ℤ) - n := by
  unfold sb
  cases h : Nat.sub n m with
  | zero => have h : n - m = 0 := h; show ((m - n : ℕ) : ℤ) = _; omega
  | succ k => have h : n - m = k + 1 := h; show Int.negSucc k = _; rw [Int.negSucc_eq]; omega
theorem nn_eq (k : ℕ) : nn k = -(k : ℤ) := by cases k with
  | zero => rfl
  | succ m => show Int.negSucc m = _; rw [Int.negSucc_eq]; push_cast; ring
theorem ng_eq (x : ℤ) : ng x = -x := by cases x with
  | ofNat m => exact nn_eq m
  | negSucc m => show ((m + 1 : ℕ) : ℤ) = _; rw [Int.negSucc_eq]; push_cast; ring
theorem ia_eq (x y : ℤ) : ia x y = x + y := by
  cases x with
  | ofNat m => cases y with
    | ofNat n => show ((m + n : ℕ) : ℤ) = _; push_cast; rfl
    | negSucc n => show sb m (n + 1) = _; rw [sb_eq, Int.negSucc_eq]; push_cast; simp only [Int.ofNat_eq_natCast]; ring
  | negSucc m => cases y with
    | ofNat n => show sb n (m + 1) = _; rw [sb_eq, Int.negSucc_eq]; push_cast; simp only [Int.ofNat_eq_natCast]; ring
    | negSucc n => show Int.negSucc (m + n + 1) = _; rw [Int.negSucc_eq, Int.negSucc_eq, Int.negSucc_eq]; push_cast; ring
theorem im_eq (x y : ℤ) : im x y = x * y := by
  cases x with
  | ofNat m => cases y with
    | ofNat n => show ((m * n : ℕ) : ℤ) = _; push_cast; rfl
    | negSucc n => show nn (m * (n + 1)) = _; rw [nn_eq, Int.negSucc_eq]; push_cast; simp only [Int.ofNat_eq_natCast]; ring
  | negSucc m => cases y with
    | ofNat n => show nn ((m + 1) * n) = _; rw [nn_eq, Int.negSucc_eq]; push_cast; simp only [Int.ofNat_eq_natCast]; ring
    | negSucc n => show (((m + 1) * (n + 1) : ℕ) : ℤ) = _; rw [Int.negSucc_eq, Int.negSucc_eq]; push_cast; ring
theorem is_eq (x y : ℤ) : is x y = x - y := by unfold is; rw [ia_eq, ng_eq]; ring
theorem ab_eq (x : ℤ) : ab x = x.natAbs := by cases x <;> rfl
theorem of_eq (n : ℕ) : of n = (n : ℤ) := rfl
theorem i3_eq (f : ℕ → ℤ) : i3 f = f 0 + f 1 + f 2 := by unfold i3; rw [ia_eq, ia_eq]
theorem si_eq (n : ℕ) (f : ℕ → ℤ) : si n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih]; exact ia_eq _ _
theorem sn_eq (n : ℕ) (f : ℕ → ℕ) : sn n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih]; rfl
theorem al_iff {n : ℕ} {f : ℕ → Bool} : al n f = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => exact ⟨fun _ i h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩
  | succ n ih =>
    show (al n f && f n) = true ↔ _
    rw [Bool.and_eq_true, ih]
    constructor
    · intro h i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl
      · exact h.1 i h'
      · exact h.2
    · exact fun h => ⟨fun i hi => h i (by omega), h n (by omega)⟩
/-- a lane of the matrix: if it is below `2^(z+1)`, then it is the number plus the offset -/
theorem lv_eq {z : ℕ} {x : ℤ} (h : lv z x < 2 ^ (z + 1)) : (lv z x : ℤ) = x + 2 ^ z := by
  unfold lv at h ⊢
  have e : ia x (Int.ofNat (Nat.pow 2 z)) = x + 2 ^ z := by rw [ia_eq]; rfl
  generalize ia x (Int.ofNat (Nat.pow 2 z)) = y at h e ⊢
  cases y with
  | ofNat m => rw [← e]; rfl
  | negSucc m => exact absurd h (lt_irrefl _)
theorem frc_eq {α : Type} (v : ℕ) (F : ℕ → α) : frcN v F = F v := PSD.Direct.frcN_eq v F
theorem rd_eq (w o X k : ℕ) : rd w o X k = (slot w X k : ℤ) - o := sb_eq _ _
theorem sy_comm (m i j : ℕ) : sy m i j = sy m j i := by
  unfold sy
  rcases lt_trichotomy i j with h | rfl | h
  · rw [show Nat.ble i j = true from Nat.ble_eq_true_of_le h.le, show Nat.ble j i = false from by rw [← Bool.not_eq_true, Nat.ble_eq]; omega]; rfl
  · rfl
  · rw [show Nat.ble j i = true from Nat.ble_eq_true_of_le h.le, show Nat.ble i j = false from by rw [← Bool.not_eq_true, Nat.ble_eq]; omega]; rfl
theorem beq_iff {a b : ℕ} : Nat.beq a b = true ↔ a = b := ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩
theorem ble_iff {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b := Iff.of_eq Nat.ble_eq
theorem blt_iff {a b : ℕ} : Nat.blt a b = true ↔ a < b := Iff.of_eq Nat.ble_eq
theorem and_iff {a b : Bool} : and a b = true ↔ a = true ∧ b = true := Bool.and_eq_true_iff
theorem cond_beq {α : Type} (a b : ℕ) (x y : α) : cond (Nat.beq a b) x y = if a = b then x else y := by
  by_cases h : a = b
  · rw [if_pos h, beq_iff.mpr h]; rfl
  · rw [if_neg h, show Nat.beq a b = false from by rw [← Bool.not_eq_true]; exact fun q => h (beq_iff.mp q)]; rfl
theorem cond_blt {α : Type} (a b : ℕ) (x y : α) : cond (Nat.blt a b) x y = if a < b then x else y := by
  by_cases h : a < b
  · rw [if_pos h, blt_iff.mpr h]; rfl
  · rw [if_neg h, show Nat.blt a b = false from by rw [← Bool.not_eq_true]; exact fun q => h (blt_iff.mp q)]; rfl
theorem sh_eq (x k : ℕ) : sh x k = x * 2 ^ k := Nat.shiftLeft_eq x k
theorem dl_eq (a b : ℕ) (x : ℤ) : dl a b x = if a = b then x else 0 := cond_beq _ _ _ _

/-! ### Symmetries -/
variable (D : Dat)
theorem uu_comm (i j : ℕ) : uu D i j = uu D j i := by unfold uu; rw [sy_comm]
theorem aa_comm (i j : ℕ) : aa D i j = aa D j i := by unfold aa; rw [sy_comm]
theorem be_comm (i j : ℕ) : be D i j = be D j i := by unfold be; rw [sy_comm]
theorem ta_comm (i j : ℕ) : ta D i j = ta D j i := by unfold ta; rw [sy_comm]
theorem pw_comm (i j : ℕ) : pw D i j = pw D j i := by unfold pw; rw [sy_comm]
theorem wt_comm (i j : ℕ) : wt D i j = wt D j i := by unfold wt; rw [sy_comm]
theorem v3_comm (i j : ℕ) : v3 D i j = v3 D j i := by unfold v3; rw [uu_comm]
theorem v5_comm (i j : ℕ) : v5 D i j = v5 D j i := by unfold v5; rw [uu_comm]
theorem v8_comm (i j : ℕ) : v8 D i j = v8 D j i := by unfold v8; rw [v3_comm, show Nat.add (en D i) (en D j) = Nat.add (en D j) (en D i) from Nat.add_comm _ _]
theorem mK_comm (i e k f : ℕ) : mK D i e k f = mK D k f i e := by unfold mK; rw [sy_comm]
theorem mN_comm (i e k f : ℕ) : mN D i e k f = mN D k f i e := by
  unfold mN; rw [sy_comm, show and (Nat.blt i D.n) (Nat.blt k D.n) = and (Nat.blt k D.n) (Nat.blt i D.n) from Bool.and_comm _ _]
theorem xx_neg (i j a : ℕ) : xx D j i a = -xx D i j a := by unfold xx; rw [is_eq, is_eq]; ring
theorem wv_neg (i j a : ℕ) : wv D j i a = -wv D i j a := by unfold wv; rw [is_eq, is_eq]; ring
theorem bb_eq (i j a : ℕ) : bb D i j a = aa D i j * (xx D i j a * (xx D i j 0 * wv D i j 0 + xx D i j 1 * wv D i j 1 + xx D i j 2 * wv D i j 2)) - be D i j * 2 ^ 40 * wv D i j a := by
  unfold bb
  simp only [is_eq, im_eq, i3_eq, of_eq]
  rw [show Nat.shiftLeft (be D i j) 40 = be D i j * 2 ^ 40 from Nat.shiftLeft_eq _ _]
  push_cast; ring
theorem bb_neg (i j a : ℕ) : bb D j i a = -bb D i j a := by
  rw [bb_eq, bb_eq, aa_comm D j i, be_comm D j i, xx_neg D i j, xx_neg D i j, xx_neg D i j, xx_neg D i j, wv_neg D i j, wv_neg D i j, wv_neg D i j, wv_neg D i j]; ring
theorem eb_eq (i j : ℕ) : eb D i j = bb D i j 0 * wv D i j 0 + bb D i j 1 * wv D i j 1 + bb D i j 2 * wv D i j 2 := by unfold eb; rw [i3_eq, im_eq, im_eq, im_eq]
theorem eb_comm (i j : ℕ) : eb D j i = eb D i j := by
  rw [eb_eq, eb_eq, bb_neg D i j, bb_neg D i j, bb_neg D i j, wv_neg D i j, wv_neg D i j, wv_neg D i j]; ring
theorem pd_eq (i j a b : ℕ) : pd D i j a b = 2 ^ 70 * (6 * v5 D i j * (xx D i j a * xx D i j b) - v3 D i j * (cc D i a * xx D i j b + xx D i j a * cc D i b)) +
    (if a = b then (uu D i j : ℤ) * 2 ^ 126 - v3 D i j * 2 ^ 111 else 0) := by
  unfold pd
  simp only [ia_eq, is_eq, im_eq, of_eq, dl_eq, sh_eq]
  rw [show Nat.pow 2 70 = 2 ^ 70 from rfl, show Nat.mul 6 (v5 D i j) = 6 * v5 D i j from rfl]
  push_cast; rfl
theorem po_eq (i j a b : ℕ) : po D i j a b = 2 ^ 70 * (-(6 * v5 D i j) * (xx D i j a * xx D i j b) + v3 D i j * (cc D i a * xx D i j b - xx D i j a * cc D j b)) +
    (if a = b then (v3 D i j : ℤ) * 2 ^ 111 else 0) := by
  unfold po
  simp only [ia_eq, is_eq, im_eq, of_eq, dl_eq, sh_eq, nn_eq]
  rw [show Nat.pow 2 70 = 2 ^ 70 from rfl, show Nat.mul 6 (v5 D i j) = 6 * v5 D i j from rfl]
  push_cast; rfl
theorem gg_eq (p q i a : ℕ) : gg D p q i a = (if a = q then cc D i p else 0) - (if a = p then cc D i q else 0) := by unfold gg; rw [is_eq, dl_eq, dl_eq]
theorem cm_eq (i a j b : ℕ) : cm D i a j b = D.PN * (lv' D i a * lv' D j b) - D.TH * 2 ^ 53 * mK D i a j b +
    D.OM * 2 ^ 129 * (gg D 0 1 i a * gg D 0 1 j b + gg D 1 2 i a * gg D 1 2 j b + gg D 2 0 i a * gg D 2 0 j b) := by
  unfold cm
  simp only [ia_eq, is_eq, im_eq, of_eq, sh_eq]
  rw [show Nat.mul D.PN 1 = D.PN from Nat.mul_one _]
  push_cast; rfl
end CAP.Slab.K
