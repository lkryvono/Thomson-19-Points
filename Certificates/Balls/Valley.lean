import N19.Local.Moves
import Certificates.Candidate.Main

/-! # The balls of the valley: the linear function that divides them, and its symmetry

The balls around the minimizer are divided by a linear function of the inner products. A permutation of the points reverses this function; so only its nonnegative values are treated.
`closeK` compares the reference configuration with the centre of a slab. -/
noncomputable section
namespace N19.Near
open Finset CAP.Face CaseGeometry N19.Hull
open CAP.Face.K (allN frc sl)
open CAP.Slab.K (sy tb rd)
open scoped RealInnerProductSpace
variable {X Y : Config}

/-- the linear function with the weights `w` (lanes of 16 bits, unit `2^-12`, offset `2^15`) -/
def Lw (w : ℕ) (Y : Config) : ℝ := ∑ i : Fin 19, ∑ j : Fin 19, (rd 16 32768 w (sy 19 i j) : ℝ) / 2 ^ 12 * ⟪Y i, Y j⟫

/-- **The test of a reversing symmetry** `g` with the inverse `h`: it maps the ball `T` to `T'` and changes the sign of the weights. -/
def revK (w T T' : ℕ) (g h : List ℕ) : Bool :=
  and (allN 19 fun i => and (and (Nat.blt (sl g i) 19) (Nat.blt (sl h i) 19)) (and (Nat.beq (sl g (sl h i)) i) (Nat.beq (sl h (sl g i)) i)))
    (allN 19 fun i => allN 19 fun j => and (Nat.beq (tn T' i j) (tn T (sl g i) (sl g j))) (Nat.beq (Nat.add (CAP.slot 16 w (sy 19 (sl g i) (sl g j))) (CAP.slot 16 w (sy 19 i j))) 65536))
theorem rev_sound {w T T' RB : ℕ} {g h : List ℕ} (t : revK w T T' g h = true) (Y : Config) :
    ∃ π : Equiv.Perm Label, (InB T RB Y → InB T' RB fun a => Y (π a)) ∧ Lw w (fun a => Y (π a)) = -Lw w Y := by
  unfold revK at t
  rw [and_iff'] at t
  obtain ⟨t1, t2⟩ := t
  have h1 : ∀ i < 19, sl g i < 19 ∧ sl h i < 19 ∧ sl g (sl h i) = i ∧ sl h (sl g i) = i := fun i hi => by
    have := allN_iff.mp t1 i hi
    simp only [and_iff'] at this
    exact ⟨Nat.le_of_ble_eq_true this.1.1, Nat.le_of_ble_eq_true this.1.2, Nat.eq_of_beq_eq_true this.2.1, Nat.eq_of_beq_eq_true this.2.2⟩
  have h2 : ∀ i < 19, ∀ j < 19, tn T' i j = tn T (sl g i) (sl g j) ∧ CAP.slot 16 w (sy 19 (sl g i) (sl g j)) + CAP.slot 16 w (sy 19 i j) = 65536 := fun i hi j hj => by
    have := allN_iff.mp (allN_iff.mp t2 i hi) j hj
    rw [and_iff'] at this
    exact ⟨Nat.eq_of_beq_eq_true this.1, Nat.eq_of_beq_eq_true this.2⟩
  let π : Equiv.Perm Label :=
    { toFun := fun a => ⟨sl g a.val, (h1 _ a.isLt).1⟩
      invFun := fun i => ⟨sl h i.val, (h1 _ i.isLt).2.1⟩
      left_inv := fun a => Fin.ext (h1 _ a.isLt).2.2.2
      right_inv := fun i => Fin.ext (h1 _ i.isLt).2.2.1 }
  refine ⟨π, fun b => ?_, ?_⟩
  · unfold InB at b ⊢
    refine le_trans (le_of_eq ?_) b
    have e : ∀ a c : Label, (⟪Y (π a), Y (π c)⟫ - (tb 19 T' a c : ℝ) / 2 ^ 20) ^ 2 = (fun x y : Label => (⟪Y x, Y y⟫ - (tb 19 T x y : ℝ) / 2 ^ 20) ^ 2) (π a) (π c) := fun a c => by
      have q : tb 19 T' a c = tb 19 T (π a) (π c) := by rw [tb_eq, tb_eq, (h2 a.val a.isLt c.val c.isLt).1]; rfl
      simp only [q]
    simp only [e]
    rw [Equiv.sum_comp π fun x => ∑ c, (fun x y : Label => (⟪Y x, Y y⟫ - (tb 19 T x y : ℝ) / 2 ^ 20) ^ 2) x (π c)]
    exact sum_congr rfl fun x _ => Equiv.sum_comp π fun y => (⟪Y x, Y y⟫ - (tb 19 T x y : ℝ) / 2 ^ 20) ^ 2
  · unfold Lw
    let f : Label → Label → ℝ := fun x y => (rd 16 32768 w (sy 19 x y) : ℝ) / 2 ^ 12 * ⟪Y x, Y y⟫
    have e : ∀ a c : Label, (rd 16 32768 w (sy 19 a c) : ℝ) / 2 ^ 12 * ⟪Y (π a), Y (π c)⟫ = -f (π a) (π c) := fun a c => by
      have q := (h2 a.val a.isLt c.val c.isLt).2
      have r : (rd 16 32768 w (sy 19 a c) : ℤ) = -rd 16 32768 w (sy 19 (π a) (π c)) := by
        rw [CAP.Slab.K.rd_eq, CAP.Slab.K.rd_eq]
        show _ = -((CAP.slot 16 w (sy 19 (sl g a.val) (sl g c.val)) : ℤ) - _)
        omega
      show _ = -((rd 16 32768 w (sy 19 (π a) (π c)) : ℝ) / 2 ^ 12 * _)
      rw [r]; push_cast; ring
    simp only [e, sum_neg_distrib]
    rw [Equiv.sum_comp π fun x => ∑ c, f x (π c)]
    exact congrArg Neg.neg (sum_congr rfl fun x _ => Equiv.sum_comp π fun y => f x y)

/-- a ball that is invariant or has a treated image: only the nonnegative values of the linear function remain -/
theorem Done.of_rev {w T T' RB : ℕ} {g h : List ℕ} (t : revK w T T' g h = true) (a : ∀ Y, Min X Y → InB T RB Y → 0 ≤ Lw w Y → Good X Y)
    (b : ∀ Y, Min X Y → InB T' RB Y → 0 ≤ Lw w Y → Good X Y) : Done X T RB := fun Y m i => by
  rcases le_total 0 (Lw w Y) with c | c
  · exact a Y m i c
  · obtain ⟨π, p, q⟩ := rev_sound (RB := RB) t Y
    exact (b _ (m.perm π) (p i) (by rw [q]; linarith)).of_perm

/-! ### The reference configuration and its rational centre -/
open N19.Ref in
/-- coordinate `m` of the point `i` of the reference family -/
def crdB (i m : ℕ) : Ball := (hmul ops (bz ops envNear 0 0 i m) (brad ops envNear 0 0 i)).v
open N19.Ref in
theorem crdB_sound {p : PN} (h : Critical p) (i : Fin 19) (m : Fin 3) : CAP.Interval.FEnc pr bi (crdB i m) (conf p i m) := by
  rw [conf_val]
  exact ((has_z (k := 0) (l := 0) (near_env h) i m).mul (has_rad (near_env h) i)).v
/-- the reference configuration in the numbering and the axes of the tables: `lab` are the numbers, the first two coordinates are exchanged -/
def swp : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 3) 1)
def refX (p : Fin 9 → ℝ) (lab : Equiv.Perm Label) : Config := fun a => swp (conf p (lab a))
/-- the coordinate of the family for the coordinate `m` of the tables -/
def sw (m : ℕ) : ℕ := cond (Nat.beq m 0) 1 (cond (Nat.beq m 1) 0 2)
/-- **The test of the centre** `C` (lanes of 22 bits, unit `2^-20`, offset `2^21`): the coordinates differ by less than `b / 2^30`. -/
def closeK (C b : ℕ) (l : List ℕ) : Bool := allN 19 fun a => allN 3 fun m =>
  N19.Ref.ivQ N19.Ref.pr N19.Ref.bi (crdB (sl l a) (sw m)) (Nat.sub (Nat.mul (Nat.add (CAP.slot 22 C (Nat.add (Nat.mul 3 a) m)) 102760448) 1024) b) (Nat.mul 2 b) 1073741824
theorem swp_apply (v : V) (m : Fin 3) : swp v m = v (Fin.ofNat 3 (sw m)) := by
  unfold swp
  rw [LinearIsometryEquiv.piLpCongrLeft_apply]
  fin_cases m <;> rfl
set_option maxRecDepth 20000 in
/-- **The reference configuration is close to the centre.** -/
theorem closeK_sound {p : Fin 9 → ℝ} (hp : Critical p) {C b EP : ℕ} {l : List ℕ} {lab : Equiv.Perm Label} (hl : ∀ a : Label, (lab a).val = sl l a) (hb : b ≤ 1073741824) (e : 3 * (b * b) ≤ EP * EP)
    (h : closeK C b l = true) (a : Label) : (refX p lab a 0 - (((CAP.slot 22 C (3 * a + 0) : ℕ) : ℝ) - 2097152) / 2 ^ 20) ^ 2 + (refX p lab a 1 - (((CAP.slot 22 C (3 * a + 1) : ℕ) : ℝ) - 2097152) / 2 ^ 20) ^ 2 +
      (refX p lab a 2 - (((CAP.slot 22 C (3 * a + 2) : ℕ) : ℝ) - 2097152) / 2 ^ 20) ^ 2 ≤ ((EP : ℝ) / 2 ^ 30) ^ 2 := by
  have key : ∀ m : Fin 3, (refX p lab a m - (((CAP.slot 22 C (3 * a + m) : ℕ) : ℝ) - 2097152) / 2 ^ 20) ^ 2 ≤ ((b : ℝ) / 2 ^ 30) ^ 2 := fun m => by
    have t := allN_iff.mp (allN_iff.mp h a.val a.isLt) m.val m.isLt
    have s := crdB_sound hp (lab a) (Fin.ofNat 3 (sw m))
    have sm : (Fin.ofNat 3 (sw m) : Fin 3).val = sw m := by fin_cases m <;> rfl
    rw [hl, sm] at s
    have pos : 0 < 1073741824 := by norm_num
    obtain ⟨u1, u2⟩ := N19.Ref.ivQ_sound (q := N19.Ref.pr) (B := N19.Ref.bi) pos t s
    have x : refX p lab a m = conf p (lab a) (Fin.ofNat 3 (sw m)) := swp_apply _ m
    rw [← x] at u1 u2
    have n : ((Nat.sub (Nat.mul (Nat.add (CAP.slot 22 C (Nat.add (Nat.mul 3 a.val) m.val)) 102760448) 1024) b : ℕ) : ℝ) = (((CAP.slot 22 C (3 * a + m) : ℕ) : ℝ) + 102760448) * 1024 - b := by
      show (((CAP.slot 22 C (3 * a.val + m.val) + 102760448) * 1024 - b : ℕ) : ℝ) = _
      rw [Nat.cast_sub (hb.trans ((show 1073741824 ≤ 102760448 * 1024 by norm_num).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))))]; push_cast; ring
    rw [n] at u1 u2
    have v : ((Nat.mul 2 b : ℕ) : ℝ) = 2 * b := by show ((2 * b : ℕ) : ℝ) = _; push_cast; ring
    rw [v] at u2
    refine sq_le_sq' ?_ ?_
    · have : -((b : ℝ) / 2 ^ 30) = (((((CAP.slot 22 C (3 * a + m) : ℕ) : ℝ) + 102760448) * 1024 - b) / (1073741824 : ℕ) - 100) - (((CAP.slot 22 C (3 * a + m) : ℕ) : ℝ) - 2097152) / 2 ^ 20 := by
        push_cast; ring
      rw [this]; linarith
    · have : (b : ℝ) / 2 ^ 30 = (((((CAP.slot 22 C (3 * a + m) : ℕ) : ℝ) + 102760448) * 1024 - b + 2 * b) / (1073741824 : ℕ) - 100) - (((CAP.slot 22 C (3 * a + m) : ℕ) : ℝ) - 2097152) / 2 ^ 20 := by
        push_cast; ring
      rw [this]; linarith
  have k0 := key 0
  have k1 := key 1
  have k2 := key 2
  have e' : (3 * (b * b) : ℝ) ≤ EP * EP := by exact_mod_cast e
  have f : 3 * ((b : ℝ) / 2 ^ 30) ^ 2 ≤ ((EP : ℝ) / 2 ^ 30) ^ 2 := by
    rw [div_pow, div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at k0 k1 k2
  linarith
/-- the reference configuration has the properties of a minimizer that the certificates use -/
theorem refX_unit (p : Fin 9 → ℝ) (lab : Equiv.Perm Label) (a : Label) : ‖refX p lab a‖ = 1 := (swp.norm_map _).trans (N19.Ref.conf_unit p _)
theorem refX_sep {p : Fin 9 → ℝ} (hp : Critical p) (lab : Equiv.Perm Label) (i j : Label) (h : i ≠ j) : 13 / 20 ≤ ‖refX p lab i - refX p lab j‖ := by
  unfold refX
  rw [← map_sub, swp.norm_map]
  have := hp.chord_gt (i := lab i) (j := lab j) fun e => h (lab.injective e)
  unfold chord at this
  linarith
theorem refX_stat {p : Fin 9 → ℝ} (hp : Critical p) (lab : Equiv.Perm Label) : CAP.Slab.Stat (refX p lab) := by
  refine CAP.Slab.stat_map swp fun i => ?_
  have := hp.stationary (lab i)
  rw [← Equiv.sum_comp lab] at this
  exact this
theorem refX_en (p : Fin 9 → ℝ) (lab : Equiv.Perm Label) : CAP.Slab.en (refX p lab) = F p := by
  unfold refX
  rw [CAP.Slab.en_map swp, en_perm (conf p) lab, en_eq]; rfl
theorem refX_admissible {p : Fin 9 → ℝ} (hp : Critical p) (lab : Equiv.Perm Label) : admissible (refX p lab) :=
  ⟨fun i j h => lab.injective (hp.admissible.1 (swp.injective h)), refX_unit p lab⟩
/-- the conclusion for the reference family -/
theorem Good.conf {p : Fin 9 → ℝ} {lab : Equiv.Perm Label} (h : Good (refX p lab) Y) : Congruent Y (N19.conf p) := by
  obtain ⟨R, σ, h⟩ := h.congruent
  exact ⟨swp.trans R, σ.trans lab, fun i => h i⟩
end N19.Near
