module

public import CAP.Slab.Matrix

/-! # Reading the packed matrices: the function of a slab is positive, and the data of the lifting lemma -/

@[expose] public section

namespace CAP.Slab.K
open Finset CAP

variable {D : Dat}

theorem sy_eq (m i j : ℕ) : sy m i j = m * min i j + max i j := by
  unfold sy
  rcases le_total i j with h | h
  · rw [show Nat.ble i j = true from Nat.ble_eq_true_of_le h, min_eq_left h, max_eq_right h]; rfl
  · rcases h.eq_or_lt with rfl | h'
    · rw [show Nat.ble j j = true from Nat.ble_eq_true_of_le le_rfl, min_self, max_self]; rfl
    · rw [show Nat.ble i j = false from by rw [← Bool.not_eq_true, ble_iff]; omega, min_eq_right h, max_eq_left h]; rfl

theorem mdd_comm (D : Dat) (i a j b : ℕ) : mdd D i a j b = mdd D j b i a := by
  have c : cm D i a j b = cm D j b i a := by rw [cm_eq, cm_eq, mK_comm]; ring
  unfold mdd
  rw [c, cond_beq, cond_beq]
  by_cases h : i = j
  · subst h
    have e : ∀ k, pd D i k a b = pd D i k b a := fun k => by
      rw [pd_eq, pd_eq]
      by_cases q : a = b
      · rw [q]
      · rw [if_neg q, if_neg (Ne.symm q)]; ring
    have im' : ∀ x y, im x y = im y x := fun x y => by rw [im_eq, im_eq, mul_comm]
    have E1 : (fun k => cond (Nat.beq i k) (of 0) (pd D i k a b)) = fun k => cond (Nat.beq i k) (of 0) (pd D i k b a) := by funext k; rw [e]
    have E2 : (fun k => im (bb D i k a) (bb D i k b)) = fun k => im (bb D i k b) (bb D i k a) := by funext k; rw [im']
    have E3 : dl a b (dg D) = dl b a (dg D) := by rw [dl_eq, dl_eq]; simp only [eq_comm]
    rw [if_pos rfl, if_pos rfl]
    simp only [E1, E2, E3, im' (cc D i a) (cc D i b)]
  · have E1 : po D i j a b = po D j i b a := by
      rw [po_eq, po_eq, v5_comm D j i, v3_comm D j i, xx_neg D i j, xx_neg D i j]
      by_cases q : a = b
      · rw [q]; simp only [if_pos]; ring
      · rw [if_neg q, if_neg (Ne.symm q)]; ring
    have E2 : im (bb D i j a) (bb D i j b) = im (bb D j i b) (bb D j i a) := by rw [im_eq, im_eq, bb_neg D i j, bb_neg D i j]; ring
    rw [if_neg h, if_neg (Ne.symm h)]
    simp only [E1, E2]

/-- the test of the rows -/
theorem finR_sound {lo hi : ℕ} (h : finR D lo hi = true) {r s : ℕ} (h1 : lo ≤ r) (h2 : r < hi) (hs : s < 3 * D.n + 2) (hrs : r ≤ s) :
    (slot D.w1 D.M1 ((3 * D.n + 2) * r + s) : ℤ) - 2 ^ D.z1 = mf D r s := by
  have a := al_iff.mp h (r - lo) (show r - lo < Nat.sub hi lo from by show r - lo < hi - lo; omega)
  rw [frc_eq, show Nat.add lo (r - lo) = r from by show lo + (r - lo) = r; omega] at a
  have b := al_iff.mp a s hs
  rw [show Nat.ble r s = true from Nat.ble_eq_true_of_le hrs] at b
  obtain ⟨b1, b2⟩ := and_iff.mp b
  have b1 : slot D.w1 D.M1 ((3 * D.n + 2) * r + s) = lv D.z1 (mf D r s) := beq_iff.mp b1
  rw [b1, lv_eq (blt_iff.mp b2)]; ring

theorem at3_eq {α : Type} (r : ℕ) (f : ℕ → ℕ → α) : at3 r f = f (r / 3) (r % 3) := by unfold at3; rw [frc_eq]; exact frc_eq _ _
/-- the vector of a displacement, the soft coordinate and the constant -/
noncomputable def vec (n : ℕ) (d : ℕ → ℕ → ℝ) (lam : ℝ) (r : ℕ) : ℝ := if r < 3 * n then d (r / 3) (r % 3) else if r = 3 * n then lam else 1

theorem mf_dd {r s : ℕ} (hs : s < 3 * D.n) : mf D r s = mdd D (r / 3) (r % 3) (s / 3) (s % 3) := by
  unfold mf
  rw [cond_blt, if_pos (show s < Nat.mul 3 D.n from hs), at3_eq, at3_eq]
theorem mf_dl {r : ℕ} (hr : r < 3 * D.n) : mf D r (3 * D.n) = mdl D (r / 3) (r % 3) := by
  unfold mf
  rw [cond_blt, if_neg (show ¬3 * D.n < Nat.mul 3 D.n from lt_irrefl _), cond_blt, if_pos (show r < Nat.mul 3 D.n from hr), cond_beq, if_pos (show 3 * D.n = Nat.mul 3 D.n from rfl), at3_eq]
theorem mf_dc {r : ℕ} (hr : r < 3 * D.n) : mf D r (3 * D.n + 1) = mdc D (r / 3) (r % 3) := by
  unfold mf
  rw [cond_blt, if_neg (show ¬3 * D.n + 1 < Nat.mul 3 D.n from by show ¬3 * D.n + 1 < 3 * D.n; omega), cond_blt, if_pos (show r < Nat.mul 3 D.n from hr), cond_beq,
    if_neg (show ¬3 * D.n + 1 = Nat.mul 3 D.n from by show ¬3 * D.n + 1 = 3 * D.n; omega), at3_eq]
theorem mf_ll : mf D (3 * D.n) (3 * D.n) = mll D := by
  unfold mf
  rw [cond_blt, if_neg (show ¬3 * D.n < Nat.mul 3 D.n from lt_irrefl _), cond_blt, if_neg (show ¬3 * D.n < Nat.mul 3 D.n from lt_irrefl _), cond_beq, if_pos (show 3 * D.n = Nat.mul 3 D.n from rfl)]
theorem mf_lc : mf D (3 * D.n) (3 * D.n + 1) = 0 := by
  unfold mf
  rw [cond_blt, if_neg (show ¬3 * D.n + 1 < Nat.mul 3 D.n from by show ¬3 * D.n + 1 < 3 * D.n; omega), cond_blt, if_neg (show ¬3 * D.n < Nat.mul 3 D.n from lt_irrefl _), cond_beq,
    if_neg (show ¬3 * D.n + 1 = Nat.mul 3 D.n from by show ¬3 * D.n + 1 = 3 * D.n; omega), cond_beq, if_pos (show 3 * D.n = Nat.mul 3 D.n from rfl)]; rfl
theorem mf_cc : mf D (3 * D.n + 1) (3 * D.n + 1) = mcc D := by
  unfold mf
  rw [cond_blt, if_neg (show ¬3 * D.n + 1 < Nat.mul 3 D.n from by show ¬3 * D.n + 1 < 3 * D.n; omega), cond_blt, if_neg (show ¬3 * D.n + 1 < Nat.mul 3 D.n from by show ¬3 * D.n + 1 < 3 * D.n; omega),
    cond_beq, if_neg (show ¬3 * D.n + 1 = Nat.mul 3 D.n from by show ¬3 * D.n + 1 = 3 * D.n; omega), cond_beq, if_neg (show ¬3 * D.n + 1 = Nat.mul 3 D.n from by show ¬3 * D.n + 1 = 3 * D.n; omega)]

/-- the sum over all entries -/
theorem sum_entries (d : ℕ → ℕ → ℝ) (lam : ℝ) :
    ∑ r ∈ range (3 * D.n + 2), ∑ s ∈ range (3 * D.n + 2), (mf D (min r s) (max r s) : ℝ) * vec D.n d lam r * vec D.n d lam s =
      ∑ i ∈ range D.n, ∑ j ∈ range D.n, ∑ a ∈ range 3, ∑ b ∈ range 3, (mdd D i a j b : ℝ) * d i a * d j b + 2 * lam * ∑ i ∈ range D.n, ∑ a ∈ range 3, (mdl D i a : ℝ) * d i a +
        2 * ∑ i ∈ range D.n, ∑ a ∈ range 3, (mdc D i a : ℝ) * d i a + lam ^ 2 * mll D + mcc D := by
  have v0 : ∀ r < 3 * D.n, vec D.n d lam r = d (r / 3) (r % 3) := fun r h => by unfold vec; rw [if_pos h]
  have v1 : vec D.n d lam (3 * D.n) = lam := by unfold vec; rw [if_neg (lt_irrefl _), if_pos rfl]
  have v2 : vec D.n d lam (3 * D.n + 1) = 1 := by unfold vec; rw [if_neg (by omega), if_neg (by omega)]
  have A : ∑ r ∈ range (3 * D.n), ∑ s ∈ range (3 * D.n), (mf D (min r s) (max r s) : ℝ) * vec D.n d lam r * vec D.n d lam s =
      ∑ i ∈ range D.n, ∑ j ∈ range D.n, ∑ a ∈ range 3, ∑ b ∈ range 3, (mdd D i a j b : ℝ) * d i a * d j b := by
    rw [← swap4, ← sum3 D.n fun i a => ∑ j ∈ range D.n, ∑ b ∈ range 3, (mdd D i a j b : ℝ) * d i a * d j b]
    refine sum_congr rfl fun r hr => ?_
    rw [← sum3 D.n fun j b => (mdd D (r / 3) (r % 3) j b : ℝ) * d (r / 3) (r % 3) * d j b]
    refine sum_congr rfl fun s hs => ?_
    have hr := mem_range.mp hr
    have hs := mem_range.mp hs
    rw [v0 r hr, v0 s hs, mf_dd (max_lt hr hs)]
    rcases le_total r s with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, mdd_comm]
  have B : ∑ r ∈ range (3 * D.n), (mf D (min r (3 * D.n)) (max r (3 * D.n)) : ℝ) * vec D.n d lam r * vec D.n d lam (3 * D.n) = lam * ∑ i ∈ range D.n, ∑ a ∈ range 3, (mdl D i a : ℝ) * d i a := by
    rw [← sum3 D.n fun i a => (mdl D i a : ℝ) * d i a, mul_sum]
    refine sum_congr rfl fun r hr => ?_
    have hr := mem_range.mp hr
    rw [min_eq_left hr.le, max_eq_right hr.le, mf_dl hr, v0 r hr, v1]; ring
  have C : ∑ r ∈ range (3 * D.n), (mf D (min r (3 * D.n + 1)) (max r (3 * D.n + 1)) : ℝ) * vec D.n d lam r * vec D.n d lam (3 * D.n + 1) = ∑ i ∈ range D.n, ∑ a ∈ range 3, (mdc D i a : ℝ) * d i a := by
    rw [← sum3 D.n fun i a => (mdc D i a : ℝ) * d i a]
    refine sum_congr rfl fun r hr => ?_
    have hr := mem_range.mp hr
    rw [min_eq_left (by omega), max_eq_right (by omega), mf_dc hr, v0 r hr, v2]; ring
  have sw : ∀ q, ∑ s ∈ range (3 * D.n), (mf D (min q s) (max q s) : ℝ) * vec D.n d lam q * vec D.n d lam s = ∑ r ∈ range (3 * D.n), (mf D (min r q) (max r q) : ℝ) * vec D.n d lam r * vec D.n d lam q :=
    fun q => sum_congr rfl fun s _ => by rw [min_comm, max_comm]; ring
  rw [show 3 * D.n + 2 = 3 * D.n + 1 + 1 from rfl, sum_range_succ, sum_range_succ]
  simp only [sum_range_succ (fun s => (mf D (min _ s) (max _ s) : ℝ) * vec D.n d lam _ * vec D.n d lam s), sum_add_distrib]
  rw [sw, sw, A, B, C, v1, v2, min_self, max_self, mf_ll, min_eq_left (Nat.le_succ _), max_eq_right (Nat.le_succ _), mf_lc, min_eq_right (Nat.le_succ _), max_eq_left (Nat.le_succ _), mf_lc,
    min_self, max_self, mf_cc]
  push_cast; ring

/-- **The function of a slab is positive.** -/
theorem qf_pos {P : PSD.Direct.Par} (h : finP D P = true) (hR : ∀ r s, r ≤ s → s < 3 * D.n + 2 → (slot D.w1 D.M1 ((3 * D.n + 2) * r + s) : ℤ) - 2 ^ D.z1 = mf D r s)
    (he : ∀ i < D.n, (en D i : ℝ) = 2 ^ 40 * ep (cR D) i) {d : ℕ → ℕ → ℝ} (dn : ∀ a, d D.n a = 0) (lam : ℝ) :
    0 < QF D.n (cR D) (uR D) (v3R D) (v5R D) (v8R D) (aR D) (bR D) (D.MU / 2 ^ 10) D.OM (kR D) (eR D) (lR D) (D.TH / 2 ^ 116) (D.CB / 2 ^ 45) (D.PN / 2 ^ 169) (kdR D)
        (D.KC / 2 ^ 50) (D.T0 / 2 ^ 89) (D.LM / 2 ^ 40) (D.ET / 2 ^ 60) d lam := by
  unfold finP at h
  simp only [and_iff] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h1 : P.n = 3 * D.n + 2 := beq_iff.mp h1
  have h2 := beq_iff.mp h2
  have h3 := beq_iff.mp h3
  have p := PSD.Direct.pd_pos h4 (v := vec D.n d lam) ⟨3 * D.n + 1, by omega, by unfold vec; rw [if_neg (by omega), if_neg (by omega)]; norm_num⟩
  have e : ∑ i ∈ range P.n, ∑ j ∈ range P.n, (PSD.Direct.ent P D.M1 i j : ℝ) * vec D.n d lam i * vec D.n d lam j =
      ∑ r ∈ range (3 * D.n + 2), ∑ s ∈ range (3 * D.n + 2), (mf D (min r s) (max r s) : ℝ) * vec D.n d lam r * vec D.n d lam s := by
    rw [h1]
    refine sum_congr rfl fun r hr => sum_congr rfl fun s hs => ?_
    have q := hR (min r s) (max r s) min_le_max (max_lt (mem_range.mp hr) (mem_range.mp hs))
    rw [← q]
    unfold PSD.Direct.ent
    rw [h1, h2, h3]
  rw [e, sum_entries, ← form_eq D d he dn lam] at p
  exact pos_of_mul_pos_right p (by positivity)
end CAP.Slab.K
