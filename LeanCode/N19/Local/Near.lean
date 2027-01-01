import N19.Bound.Tree
import N19.Interface
import N19.Stationary
import CAP.Slab.End
import CAP.Slab.RowSound
import CAP.Face.BallKernel

/-! # From the balls of the trees to the balls of the local certificates

A ball of the local part is a table `T` of the inner products of a centre with a radius. The trees use its images in the numberings of the triangulations.
`img_sound`: a test in the kernel connects the numbers of an image with the table. `Good Y` is the conclusion of all trees with balls: a minimizer is congruent to the
reference configuration. -/
noncomputable section
namespace N19.Near
open Finset CAP.Face CaseGeometry N19.Hull
open CAP.Face.K (allN frc sl Bq)
open CAP.Slab.K (sn tb sy)
open scoped RealInnerProductSpace

local notation "W" => (18446744073709551616 : ℕ)

/-- **A ball**: `T`: lanes of 24 bits, unit `2^-20`, offset `2^22`; `RB`: unit `2^-40`, sum over the ordered pairs -/
def InB (T RB : ℕ) (Y : Config) : Prop := ∑ i, ∑ j, (⟪Y i, Y j⟫ - (tb 19 T i j : ℝ) / 2 ^ 20) ^ 2 ≤ (RB : ℝ) / 2 ^ 40

/-- an entry of a table with its offset -/
def tn (T i j : ℕ) : ℕ := CAP.slot 24 T (sy 19 i j)
/-- **The test of a table**: multiples of `2^-15`, at most 1, and 1 in the diagonal -/
def tabK (T : ℕ) : Bool := allN 19 fun i => allN 19 fun j => and (Nat.beq (Nat.mod (tn T i j) 32) 0) (and (Nat.ble (tn T i j) 5242880) (cond (Nat.beq i j) (Nat.beq (tn T i j) 5242880) true))
/-- the places of a matrix that are used -/
def off (i j : ℕ) : Bool := or (Nat.beq i j) (or (Nat.ble 19 i) (Nat.ble 19 j))
/-- the numbers `D` of an image; `p`: the point of the centre for a label of the triangulation -/
def dI (T : ℕ) (p : List ℕ) (i j : ℕ) : ℕ := cond (off i j) 0 (Nat.div (Nat.mul 3 (Nat.sub 5242880 (tn T (sl p i) (sl p j)))) 32)
def cI (c i j : ℕ) : ℕ := cond (off i j) 0 c
def pkM (f : ℕ → ℕ → ℕ) : ℕ := sn 19 fun i => sn 19 fun j => Nat.shiftLeft (f i j) (Nat.mul 64 (Nat.add (Nat.mul 20 i) j))
def sqd (T : ℕ) (p : List ℕ) : ℕ := sn 19 fun i => sn 19 fun j => cond (Nat.beq i j) 0
  (frc' (tn T (sl p i) (sl p j)) fun s => Nat.add (Nat.mul 3 (Nat.pow (Nat.add (Nat.sub s 4194304) (Nat.sub 4194304 s)) 2)) 1099511627776)
where frc' (n : ℕ) (f : ℕ → ℕ) : ℕ := CAP.frcN n f
/-- **The test of an image**: `q` is the inverse of `p` -/
def imgK (T RB : ℕ) (p q : List ℕ) (b : Bq) : Bool :=
  and (allN 19 fun i => and (and (Nat.blt (sl p i) 19) (Nat.blt (sl q i) 19)) (and (Nat.beq (sl p (sl q i)) i) (Nat.beq (sl q (sl p i)) i)))
    (and (Nat.beq b.d1 (pkM (dI T p))) (and (Nat.beq b.e1 (pkM (cI 98304))) (and (Nat.beq b.d2 (pkM (cI 32768))) (Nat.ble (sqd T p) (Nat.add (Nat.mul 4 b.k) (Nat.mul 3 RB))))))

/-! ### Packed matrices -/
theorem sum20 (n : ℕ) (F : ℕ → ℕ) : ∑ t ∈ range (20 * n), F t = ∑ l ∈ range n, ∑ k ∈ range 20, F (20 * l + k) := by
  induction n with
  | zero => simp
  | succ n ih => rw [show 20 * (n + 1) = 20 * n + 20 by ring, sum_range_add, ih, sum_range_succ (fun l => ∑ k ∈ range 20, F (20 * l + k)) n]
theorem pkM_eq {f : ℕ → ℕ → ℕ} (h : ∀ i, f i 19 = 0) : pkM f = CAP.Face.mt f := by
  unfold pkM CAP.Face.mt
  rw [CAP.Slab.K.pk_sum, show 380 = 20 * 19 from rfl, sum20, CAP.Slab.K.sn_eq]
  refine sum_congr rfl fun i _ => ?_
  rw [CAP.Slab.K.sn_eq, sum_range_succ (n := 19), show (20 * i + 19) / 20 = i by omega, show (20 * i + 19) % 20 = 19 by omega, h, zero_mul, add_zero]
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_range.mp hj
  rw [show (20 * i + j) / 20 = i by omega, show (20 * i + j) % 20 = j by omega, show Nat.shiftLeft (f i j) (Nat.mul 64 (Nat.add (Nat.mul 20 i) j)) = f i j * 2 ^ (64 * (20 * i + j)) from
    Nat.shiftLeft_eq _ _, show W = 2 ^ 64 by norm_num, ← pow_mul]
theorem off_iff {i j : ℕ} : off i j = false ↔ i ≠ j ∧ i < 19 ∧ j < 19 := by
  unfold off
  cases h1 : Nat.beq i j <;> cases h2 : Nat.ble 19 i <;> cases h3 : Nat.ble 19 j <;> simp [Nat.beq_eq, Nat.ble_eq, ← Bool.not_eq_true] at h1 h2 h3 ⊢ <;> omega
theorem cI_eq (c i j : ℕ) : cI c i j = if i ≠ j ∧ i < 19 ∧ j < 19 then c else 0 := by
  unfold cI
  cases h : off i j
  · rw [if_pos (off_iff.mp h)]; rfl
  · rw [if_neg fun q => by rw [off_iff.mpr q] at h; exact Bool.false_ne_true h]; rfl
theorem dI_eq (T : ℕ) (p : List ℕ) (i j : ℕ) : dI T p i j = if i ≠ j ∧ i < 19 ∧ j < 19 then 3 * (5242880 - tn T (sl p i) (sl p j)) / 32 else 0 := by
  unfold dI
  cases h : off i j
  · rw [if_pos (off_iff.mp h)]; rfl
  · rw [if_neg fun q => by rw [off_iff.mpr q] at h; exact Bool.false_ne_true h]; rfl
theorem dI_le (T : ℕ) (p : List ℕ) (i j : ℕ) : dI T p i j ≤ 491520 := by rw [dI_eq]; split_ifs <;> omega
theorem cI_le (c i j : ℕ) : cI c i j ≤ c := by rw [cI_eq]; split_ifs <;> omega

/-! ### The functions of an image -/
/-- the entry `i, j` of a packed matrix -/
def rdM (X i j : ℕ) : ℕ := if i < 19 ∧ j < 19 then dg W X (20 * i + j) else 0
theorem rdM_pk {f : ℕ → ℕ → ℕ} (h0 : ∀ i, f i 19 = 0) (h1 : ∀ i j, f i j < W) (h2 : ∀ i j, ¬(i < 19 ∧ j < 19) → f i j = 0) : rdM (pkM f) = f := by
  funext i j
  unfold rdM
  split_ifs with h
  · rw [pkM_eq h0]; unfold CAP.Face.mt
    rw [dg_pk (fun _ _ => h1 _ _) (by omega), show (20 * i + j) / 20 = i by omega, show (20 * i + j) % 20 = j by omega]
  · exact (h2 i j h).symm
def dB (b : Bq) : ℕ → ℕ → ℕ := rdM b.d1
def eB (b : Bq) : ℕ → ℕ → ℕ := rdM b.e1
def fB (b : Bq) : ℕ → ℕ → ℕ := rdM b.d2
/-- the bound for the weighted sum of the squares -/
def rB (b : Bq) : ℝ := (∑ i ∈ range 19, ∑ j ∈ range 19, 3 * (fB b i j : ℝ) / 2 ^ 27 * (ctr (dB b) (eB b) i j ^ 2 + 1 / 3)) - (b.k : ℝ) / 2 ^ 50

theorem tb_eq (T i j : ℕ) : tb 19 T i j = (tn T i j : ℤ) - 4194304 := by unfold tb; rw [CAP.Slab.K.rd_eq]; rfl
theorem tn_comm (T i j : ℕ) : tn T i j = tn T j i := by unfold tn; rw [CAP.Slab.K.sy_comm]
theorem and_iff' {a b : Bool} : and a b = true ↔ a = true ∧ b = true := Bool.and_eq_true_iff

/-- **The images of a ball.** -/
theorem img_sound {T RB : ℕ} (t : tabK T = true) {p q : List ℕ} {b : Bq} (h : imgK T RB p q b = true) :
    BallP b (dB b) (eB b) (fB b) (rB b) ∧ ∀ (Y : Config) (σ : Equiv.Perm Label), (∀ i, ‖Y i‖ = 1) → dst (dB b) (eB b) (fB b) Y σ < rB b → ∃ π : Equiv.Perm Label, InB T RB fun a => Y (π a) := by
  unfold imgK at h
  simp only [and_iff'] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have t : ∀ i < 19, ∀ j < 19, tn T i j % 32 = 0 ∧ tn T i j ≤ 5242880 ∧ (i = j → tn T i j = 5242880) := fun i hi j hj => by
    have := allN_iff.mp (allN_iff.mp t i hi) j hj
    rw [and_iff', and_iff'] at this
    obtain ⟨a, b, c⟩ := this
    refine ⟨Nat.eq_of_beq_eq_true a, Nat.le_of_ble_eq_true b, fun e => ?_⟩
    rw [show Nat.beq i j = true from by rw [e]; exact Nat.beq_refl j] at c
    exact Nat.eq_of_beq_eq_true c
  have h1 : ∀ i < 19, sl p i < 19 ∧ sl q i < 19 ∧ sl p (sl q i) = i ∧ sl q (sl p i) = i := fun i hi => by
    have := allN_iff.mp h1 i hi
    simp only [and_iff'] at this
    exact ⟨Nat.le_of_ble_eq_true this.1.1, Nat.le_of_ble_eq_true this.1.2, Nat.eq_of_beq_eq_true this.2.1, Nat.eq_of_beq_eq_true this.2.2⟩
  have h2 : b.d1 = pkM (dI T p) := Nat.eq_of_beq_eq_true h2
  have h3 : b.e1 = pkM (cI 98304) := Nat.eq_of_beq_eq_true h3
  have h4 : b.d2 = pkM (cI 32768) := Nat.eq_of_beq_eq_true h4
  have h5 : sqd T p ≤ 4 * b.k + 3 * RB := Nat.le_of_ble_eq_true h5
  have zd : ∀ i, dI T p i 19 = 0 := fun i => by rw [dI_eq, if_neg (by omega)]
  have zc : ∀ c i, cI c i 19 = 0 := fun c i => by rw [cI_eq, if_neg (by omega)]
  have D : dB b = dI T p := by
    unfold dB; rw [h2]
    exact rdM_pk zd (fun i j => (dI_le T p i j).trans_lt (by norm_num)) fun i j c => by rw [dI_eq, if_neg fun q => c q.2]
  have E : eB b = cI 98304 := by
    unfold eB; rw [h3]
    exact rdM_pk (zc _) (fun i j => (cI_le _ i j).trans_lt (by norm_num)) fun i j c => by rw [cI_eq, if_neg fun q => c q.2]
  have F : fB b = cI 32768 := by
    unfold fB; rw [h4]
    exact rdM_pk (zc _) (fun i j => (cI_le _ i j).trans_lt (by norm_num)) fun i j c => by rw [cI_eq, if_neg fun q => c q.2]
  -- the centre
  have C : ∀ i < 19, ∀ j < 19, i ≠ j → ctr (dB b) (eB b) i j = (tb 19 T (sl p i) (sl p j) : ℝ) / 2 ^ 20 := fun i hi j hj ne => by
    obtain ⟨m, l, -⟩ := t _ (h1 i hi).1 _ (h1 j hj).1
    unfold ctr
    rw [D, E, dI_eq, cI_eq, if_pos ⟨ne, hi, hj⟩, if_pos ⟨ne, hi, hj⟩, tb_eq]
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero m
    have : 3 * (5242880 - tn T (sl p i) (sl p j)) / 32 = 3 * (163840 - k) := by omega
    rw [this, hk, Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast; ring
  have R : rB b ≤ 3 * RB / 2 ^ 52 := by
    have s : (sqd T p : ℝ) = ∑ i ∈ range 19, ∑ j ∈ range 19, 2 ^ 52 * (3 * (fB b i j : ℝ) / 2 ^ 27 * (ctr (dB b) (eB b) i j ^ 2 + 1 / 3)) := by
      unfold sqd
      rw [CAP.Slab.K.sn_eq]
      push_cast
      refine sum_congr rfl fun i hi => ?_
      rw [CAP.Slab.K.sn_eq]
      push_cast
      refine sum_congr rfl fun j hj => ?_
      have hi := mem_range.mp hi
      have hj := mem_range.mp hj
      rw [CAP.Slab.K.cond_beq]
      by_cases e : i = j
      · rw [if_pos e, F, cI_eq, if_neg fun q => q.1 e]; simp
      · rw [if_neg e, F, cI_eq, if_pos ⟨e, hi, hj⟩, C i hi j hj e, tb_eq]
        show (((CAP.frcN _ _ : ℕ)) : ℝ) = _
        rw [CAP.PSD.Direct.frcN_eq]
        show ((3 * (tn T (sl p i) (sl p j) - 4194304 + (4194304 - tn T (sl p i) (sl p j))) ^ 2 + 1099511627776 : ℕ) : ℝ) = _
        have ab : (((tn T (sl p i) (sl p j) - 4194304 + (4194304 - tn T (sl p i) (sl p j)) : ℕ)) : ℝ) ^ 2 = ((tn T (sl p i) (sl p j) : ℝ) - 4194304) ^ 2 := by
          rcases le_total 4194304 (tn T (sl p i) (sl p j)) with g | g
          · rw [Nat.sub_eq_zero_of_le g, add_zero, Nat.cast_sub g]; norm_num
          · rw [Nat.sub_eq_zero_of_le g, zero_add, Nat.cast_sub g]; push_cast; ring
        push_cast at ab ⊢
        rw [ab]; ring
    have h5' : (sqd T p : ℝ) ≤ 4 * b.k + 3 * RB := by exact_mod_cast h5
    rw [s] at h5'
    simp only [← mul_sum] at h5'
    unfold rB
    rw [le_div_iff₀ (by positivity), sub_mul]
    have : (b.k : ℝ) / 2 ^ 50 * 2 ^ 52 = 4 * b.k := by ring
    rw [this]; linarith
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [D, h2, pkM_eq zd]
  · rw [E, h3, pkM_eq (zc _)]
  · rw [F, h4, pkM_eq (zc _)]
  · intro i j; rw [D]; exact (dI_le T p i j).trans_lt (by norm_num)
  · intro i j; rw [E]; exact (cI_le _ i j).trans_lt (by norm_num)
  · intro i j; rw [F]; exact (cI_le _ i j).trans_lt (by norm_num)
  · rw [D]; exact zd
  · rw [E]; exact zc _
  · rw [F]; exact zc _
  · intro i _; rw [D, E, F, dI_eq, cI_eq, cI_eq]; simp
  · intro i _ j _
    rw [D, E, F, dI_eq, dI_eq, cI_eq, cI_eq, cI_eq, cI_eq, tn_comm T (sl p i)]
    have c : (i ≠ j ∧ i < 19 ∧ j < 19) = (j ≠ i ∧ j < 19 ∧ i < 19) := propext ⟨fun h => ⟨h.1.symm, h.2.2, h.2.1⟩, fun h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
    simp only [c, and_self]
  · intro i hi j hj
    rw [D, E, F, dI_eq, cI_eq, cI_eq]
    by_cases e : i = j
    · subst e; simp
    · rw [if_pos ⟨e, hi, hj⟩, if_pos ⟨e, hi, hj⟩, if_pos ⟨e, hi, hj⟩]; exact ⟨by norm_num, fun k => absurd k (by norm_num)⟩
  · unfold rB; linarith
  -- the ball
  intro Y σ hY hd
  let τ : Equiv.Perm Label :=
    { toFun := fun a => ⟨sl q a.val, (h1 _ a.isLt).2.1⟩
      invFun := fun i => ⟨sl p i.val, (h1 _ i.isLt).1⟩
      left_inv := fun a => Fin.ext (h1 _ a.isLt).2.2.1
      right_inv := fun i => Fin.ext (h1 _ i.isLt).2.2.2 }
  refine ⟨τ.trans σ, ?_⟩
  have n : ∀ a : Label, nu σ ((τ.trans σ) a) = sl q a.val := fun a => by unfold nu; rw [Equiv.trans_apply, Equiv.symm_apply_apply]; rfl
  let g : Label → Label → ℝ := fun x y => 3 * (fB b (nu σ x) (nu σ y) : ℝ) / 2 ^ 27 * (⟪Y x, Y y⟫ - ctr (dB b) (eB b) (nu σ x) (nu σ y)) ^ 2
  have e : ∀ a c : Label, (⟪Y ((τ.trans σ) a), Y ((τ.trans σ) c)⟫ - (tb 19 T a c : ℝ) / 2 ^ 20) ^ 2 = 2 ^ 12 / 3 * g ((τ.trans σ) a) ((τ.trans σ) c) := fun a c => by
    show _ = _ * (3 * (fB b _ _ : ℝ) / 2 ^ 27 * (_ - ctr (dB b) (eB b) _ _) ^ 2)
    rw [n, n]
    obtain ⟨-, qa, pa, -⟩ := h1 a.val a.isLt
    obtain ⟨-, qc, pc, -⟩ := h1 c.val c.isLt
    by_cases k : a = c
    · subst k
      rw [F, cI_eq, if_neg fun q => q.1 rfl, real_inner_self_eq_norm_sq, hY, tb_eq, (t a.val a.isLt a.val a.isLt).2.2 rfl]; norm_num
    · have ne : sl q a.val ≠ sl q c.val := fun w => k (Fin.ext (by rw [← pa, w, pc]))
      rw [C _ qa _ qc ne, pa, pc, F, cI_eq, if_pos ⟨ne, qa, qc⟩]
      push_cast
      generalize (⟪Y ((τ.trans σ) a), Y ((τ.trans σ) c)⟫ - (tb 19 T a c : ℝ) / 2 ^ 20) = w
      ring
  unfold InB
  simp only [e, ← mul_sum]
  rw [Equiv.sum_comp (τ.trans σ) fun x => ∑ c, g x ((τ.trans σ) c), sum_congr rfl fun x _ => Equiv.sum_comp (τ.trans σ) fun y => g x y]
  have hd : ∑ x, ∑ y, g x y < 3 * RB / 2 ^ 52 := hd.trans_le R
  have : (2 : ℝ) ^ 12 / 3 * (3 * RB / 2 ^ 52) = RB / 2 ^ 40 := by ring
  rw [← this]
  exact mul_le_mul_of_nonneg_left hd.le (by positivity)

/-! ### Minimizers -/
/-- the facts on a minimizer that the local certificates use; `X` is the reference configuration -/
structure Min (X Y : Config) : Prop where
  unit : ∀ i, ‖Y i‖ = 1
  stat : CAP.Slab.Stat Y
  sep : ∀ i j, i ≠ j → (131 / 200 : ℝ) ≤ ‖Y i - Y j‖
  le : CAP.Slab.en Y ≤ CAP.Slab.en X
theorem en_eq (Y : Config) : CAP.Slab.en Y = energy Y := by
  unfold CAP.Slab.en energy
  have s : ∑ i, ∑ j, ‖Y i - Y j‖⁻¹ = ∑ i, ∑ j, (if i < j then ‖Y i - Y j‖⁻¹ else 0) + ∑ i, ∑ j, (if i < j then ‖Y i - Y j‖⁻¹ else 0) := by
    nth_rewrite 3 [sum_comm]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | rfl | h
    · rw [if_pos h, if_neg h.not_gt, add_zero]
    · simp
    · rw [if_neg h.not_gt, if_pos h, zero_add, norm_sub_rev]
  rw [s]; ring
theorem min_of (h07 : S07) {X Y : Config} (hX : admissible X) (hY : minimizes Y) : Min X Y where
  unit := hY.1.2
  stat := stationary_of_minimizes hY
  sep i j h := by have := ((h07 Y hY).2 i j h).le; unfold chord at this; linarith
  le := by rw [en_eq, en_eq]; exact hY.2 X hX
theorem en_perm (Y : Config) (π : Equiv.Perm Label) : CAP.Slab.en (fun a => Y (π a)) = CAP.Slab.en Y := by
  unfold CAP.Slab.en
  rw [Equiv.sum_comp π fun x => ∑ j, ‖Y x - Y (π j)‖⁻¹, sum_congr rfl fun x _ => Equiv.sum_comp π fun y => ‖Y x - Y y‖⁻¹]
theorem Min.perm {X Y : Config} (h : Min X Y) (π : Equiv.Perm Label) : Min X fun a => Y (π a) where
  unit i := h.unit _
  stat i := by
    have := h.stat (π i)
    rw [← Equiv.sum_comp π] at this
    exact this
  sep i j ne := h.sep _ _ fun e => ne (π.injective e)
  le := by rw [en_perm]; exact h.le
/-- the conclusion of the trees with balls -/
def Good (X Y : Config) : Prop := ∃ (π : Equiv.Perm Label) (Q : V ≃ₗᵢ[ℝ] V), ∀ a, Q (Y (π a)) = X a
theorem Good.congruent {X Y : Config} (h : Good X Y) : Congruent Y X := by
  obtain ⟨π, Q, h⟩ := h
  refine ⟨Q.symm, π.symm, fun i => ?_⟩
  rw [← h, Q.symm_apply_apply, Equiv.apply_symm_apply]
theorem Good.of_perm {X Y : Config} {π : Equiv.Perm Label} (h : Good X fun a => Y (π a)) : Good X Y := by
  obtain ⟨ρ, Q, h⟩ := h
  exact ⟨ρ.trans π, Q, h⟩
/-- **A ball of the local part is treated**: every minimizer in it is the reference configuration. -/
def Done (X : Config) (T RB : ℕ) : Prop := ∀ Y, Min X Y → InB T RB Y → Good X Y
/-- the property that the trees prove -/
def N (X : Config) : Config → Equiv.Perm Label → Prop := fun Y _ => Min X Y → Good X Y
/-- the hypothesis of a leaf about a ball -/
theorem img_done {X : Config} {T RB : ℕ} (t : tabK T = true) {p q : List ℕ} {b : Bq} (h : imgK T RB p q b = true) (d : Done X T RB) :
    BallP b (dB b) (eB b) (fB b) (rB b) ∧ ∀ (Y : Config) (σ : Equiv.Perm Label), dst (dB b) (eB b) (fB b) Y σ < rB b → N X Y σ := by
  obtain ⟨a, c⟩ := img_sound t h
  refine ⟨a, fun Y σ l m => ?_⟩
  obtain ⟨π, i⟩ := c Y σ m.unit l
  exact (d _ (m.perm π) i).of_perm
/-- the balls of a leaf belong to the triangulation -/
theorem pick_mem {Bs : List Bq} {b : Bq} (h : b ∈ Bs) {I : List ℕ} : ∀ x ∈ CAP.Face.K.pickB Bs b I, x ∈ Bs := by
  induction I with
  | nil => intro x hx; exact absurd hx List.not_mem_nil
  | cons k I ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [List.getD_eq_getElem?_getD]
      rcases lt_or_ge k Bs.length with l | l
      · rw [List.getElem?_eq_getElem l]; exact List.getElem_mem l
      · rw [List.getElem?_eq_none l]; exact h
    · exact ih x hx
end N19.Near
