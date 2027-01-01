import N19.Local.Tube
import N19.Local.Core
import N19.Bound.Conditions

/-! # The conditions of the trees for the tubes and for the balance -/
noncomputable section
namespace N19.Near
open Finset CAP.Face CaseGeometry N19.Hull CAP.Quartic
open CAP.Quartic.V hiding dv ctr
open CAP.Face.K (allN frc sl Bq)
open CAP.Slab.K (sn tb sy i3 im is ia ab of rd is_eq im_eq ab_eq i3_eq)
open scoped RealInnerProductSpace

/-- the positive and the negative part of the weight of a pair of the triangulation -/
def pA (A : ℕ) (p : List ℕ) (i j : ℕ) : ℕ := cond (off i j) 0 (Nat.sub (tn A (sl p i) (sl p j)) 4194304)
def mA (A : ℕ) (p : List ℕ) (i j : ℕ) : ℕ := cond (off i j) 0 (Nat.sub 4194304 (tn A (sl p i) (sl p j)))
/-- the entries of a table are small -/
def smK (A : ℕ) : Bool := allN 19 fun i => allN 19 fun j => Nat.blt (tn A i j) 16777216
/-- **The test of an image**: the condition `b` is the linear function `A` in the numbering of the triangulation; `q` is the inverse of `p`. -/
def linK (A k0 : ℕ) (p q : List ℕ) (b : Bq) : Bool :=
  and (allN 19 fun i => and (and (Nat.blt (sl p i) 19) (Nat.blt (sl q i) 19)) (and (Nat.beq (sl p (sl q i)) i) (Nat.beq (sl q (sl p i)) i)))
    (and (Nat.beq b.d1 (pkM (pA A p))) (and (Nat.beq b.e1 (pkM (mA A p))) (and (Nat.beq b.d2 0) (Nat.beq b.k k0))))
theorem pA_eq (A : ℕ) (p : List ℕ) (i j : ℕ) : pA A p i j = if i ≠ j ∧ i < 19 ∧ j < 19 then tn A (sl p i) (sl p j) - 4194304 else 0 := by
  unfold pA
  cases h : off i j
  · rw [if_pos (off_iff.mp h)]; exact (cond_false _ _).trans Nat.sub_eq
  · rw [if_neg fun q => by rw [off_iff.mpr q] at h; exact Bool.false_ne_true h]; exact cond_true _ _
theorem mA_eq (A : ℕ) (p : List ℕ) (i j : ℕ) : mA A p i j = if i ≠ j ∧ i < 19 ∧ j < 19 then 4194304 - tn A (sl p i) (sl p j) else 0 := by
  unfold mA
  cases h : off i j
  · rw [if_pos (off_iff.mp h)]; exact (cond_false _ _).trans Nat.sub_eq
  · rw [if_neg fun q => by rw [off_iff.mpr q] at h; exact Bool.false_ne_true h]; exact cond_true _ _
/-- **The images of a tube.** -/
theorem lin_cond {A k0 : ℕ} (sm : smK A = true) {p q : List ℕ} {b : Bq} (h : linK A k0 p q b = true) {N : Config → Equiv.Perm Label → Prop}
    (hN : ∀ (Y : Config) (σ π : Equiv.Perm Label), (∀ i, ‖Y i‖ = 1) → tf A (fun a => Y (π a)) < -(k0 : ℝ) / 2 ^ 24 → N Y σ) : CondP b (dB b) (eB b) (fB b) N := by
  unfold linK at h
  simp only [and_iff'] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have sm : ∀ i < 19, ∀ j < 19, tn A i j < 16777216 := fun i hi j hj => Nat.le_of_ble_eq_true (allN_iff.mp (allN_iff.mp sm i hi) j hj)
  have h1 : ∀ i < 19, sl p i < 19 ∧ sl q i < 19 ∧ sl p (sl q i) = i ∧ sl q (sl p i) = i := fun i hi => by
    have := allN_iff.mp h1 i hi
    simp only [and_iff'] at this
    exact ⟨Nat.le_of_ble_eq_true this.1.1, Nat.le_of_ble_eq_true this.1.2, Nat.eq_of_beq_eq_true this.2.1, Nat.eq_of_beq_eq_true this.2.2⟩
  have h2 : b.d1 = pkM (pA A p) := Nat.eq_of_beq_eq_true h2
  have h3 : b.e1 = pkM (mA A p) := Nat.eq_of_beq_eq_true h3
  have h4 : b.d2 = 0 := Nat.eq_of_beq_eq_true h4
  have h5 : b.k = k0 := Nat.eq_of_beq_eq_true h5
  have lp : ∀ i j, pA A p i j < 1073741824 := fun i j => by
    rw [pA_eq]; split_ifs with c
    · have := sm _ (h1 i c.2.1).1 _ (h1 j c.2.2).1; omega
    · norm_num
  have lm : ∀ i j, mA A p i j < 1073741824 := fun i j => by rw [mA_eq]; split_ifs <;> omega
  have zp : ∀ i, pA A p i 19 = 0 := fun i => by rw [pA_eq, if_neg (by omega)]
  have zm : ∀ i, mA A p i 19 = 0 := fun i => by rw [mA_eq, if_neg (by omega)]
  have D : dB b = pA A p := by
    unfold dB; rw [h2]
    exact rdM_pk zp (fun i j => (lp i j).trans (by norm_num)) fun i j c => by rw [pA_eq, if_neg fun q => c q.2]
  have E : eB b = mA A p := by
    unfold eB; rw [h3]
    exact rdM_pk zm (fun i j => (lm i j).trans (by norm_num)) fun i j c => by rw [mA_eq, if_neg fun q => c q.2]
  have F : fB b = fun _ _ => 0 := by
    unfold fB; rw [h4]; funext i j; exact rd0 i j
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [D, h2, pkM_eq zp]
  · rw [E, h3, pkM_eq zm]
  · rw [F, h4]; exact mt0
  · rw [D]; exact lp
  · rw [E]; exact lm
  · rw [F]; intro _ _; norm_num
  · rw [D]; exact zp
  · rw [E]; exact zm
  · rw [F]; exact fun _ => rfl
  · intro i _; rw [D, E, F, pA_eq, mA_eq]; simp
  · intro i _ j _
    rw [D, E, F, pA_eq, pA_eq, mA_eq, mA_eq, tn_comm A (sl p i)]
    have c : (i ≠ j ∧ i < 19 ∧ j < 19) = (j ≠ i ∧ j < 19 ∧ i < 19) := propext ⟨fun h => ⟨h.1.symm, h.2.2, h.2.1⟩, fun h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
    simp only [c, and_self]
  · intro Y σ un no
    let τ : Equiv.Perm Label :=
      { toFun := fun a => ⟨sl q a.val, (h1 _ a.isLt).2.1⟩
        invFun := fun i => ⟨sl p i.val, (h1 _ i.isLt).1⟩
        left_inv := fun a => Fin.ext (h1 _ a.isLt).2.2.1
        right_inv := fun i => Fin.ext (h1 _ i.isLt).2.2.2 }
    have n : ∀ a : Label, nu σ ((τ.trans σ) a) = sl q a.val := fun a => by unfold nu; rw [Equiv.trans_apply, Equiv.symm_apply_apply]; rfl
    have far : -(k0 : ℝ) / 2 ^ 24 ≤ tf A fun a => Y ((τ.trans σ) a) := not_lt.mp fun l => no (hN Y σ (τ.trans σ) un l)
    let g : Label → Label → ℝ := fun x y => (((dB b (nu σ x) (nu σ y) : ℝ) - eB b (nu σ x) (nu σ y)) * ⟪Y x, Y y⟫ + fB b (nu σ x) (nu σ y) * ((3 * ⟪Y x, Y y⟫ ^ 2 - 1) / 2)) / 2 ^ 26
    have e : ∀ a c : Label, g ((τ.trans σ) a) ((τ.trans σ) c) = (if a = c then 0 else (tb 19 A a c : ℝ) * ⟪Y ((τ.trans σ) a), Y ((τ.trans σ) c)⟫) / 2 ^ 26 := fun a c => by
      show (((dB b (nu σ _) (nu σ _) : ℝ) - eB b (nu σ _) (nu σ _)) * _ + fB b (nu σ _) (nu σ _) * _) / 2 ^ 26 = _
      rw [n, n, D, E, F]
      obtain ⟨-, qa, pa, -⟩ := h1 a.val a.isLt
      obtain ⟨-, qc, pc, -⟩ := h1 c.val c.isLt
      by_cases k : a = c
      · subst k; rw [pA_eq, mA_eq, if_neg fun q => q.1 rfl, if_neg fun q => q.1 rfl, if_pos rfl]; simp
      · have ne : sl q a.val ≠ sl q c.val := fun w => k (Fin.ext (by rw [← pa, w, pc]))
        rw [pA_eq, mA_eq, if_pos ⟨ne, qa, qc⟩, if_pos ⟨ne, qa, qc⟩, if_neg k, pa, pc]
        have t : ((tn A a c - 4194304 : ℕ) : ℝ) - ((4194304 - tn A a c : ℕ) : ℝ) = (tb 19 A a c : ℝ) := by
          rw [tb_eq]; push_cast
          rcases le_total 4194304 (tn A a c) with r | r
          · rw [Nat.sub_eq_zero_of_le r, Nat.cast_sub r]; push_cast; ring
          · rw [Nat.sub_eq_zero_of_le r, Nat.cast_sub r]; push_cast; ring
        rw [t]; simp
    have s : cof (dB b) (eB b) (fB b) Y σ = tf A (fun a => Y ((τ.trans σ) a)) / 2 ^ 26 := by
      show ∑ x, ∑ y, g x y = _
      unfold tf
      rw [sum_div, ← Equiv.sum_comp (τ.trans σ)]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_div, ← Equiv.sum_comp (τ.trans σ)]
      exact sum_congr rfl fun c _ => e a c
    rw [s, h5]
    have := div_le_div_of_nonneg_right far (by positivity : (0 : ℝ) ≤ 2 ^ 26)
    refine le_trans (le_of_eq ?_) this
    ring

/-- the balance of a configuration -/
def Bal (T0 RB : ℕ) (Y : Config) : Prop := ∃ π : Equiv.Perm Label, InB T0 RB fun a => Y (π a)
theorem InB.id {T0 RB : ℕ} (h0 : idK T0 = true) {Y : Config} {π : Equiv.Perm Label} (h : InB T0 RB fun a => Y (π a)) (ρ : Equiv.Perm Label) : InB T0 RB fun a => Y (ρ a) := by
  have t : ∀ a c : Label, (tb 19 T0 a c : ℝ) = if a = c then 1048576 else 0 := fun a c => by
    rw [ieq_iff.mp (allN_iff.mp (allN_iff.mp h0 a a.isLt) c c.isLt), CAP.Slab.K.cond_beq, CAP.Slab.K.of_eq, CAP.Slab.K.of_eq]
    simp only [Fin.ext_iff]; split_ifs <;> norm_num
  have key : ∀ π : Equiv.Perm Label, ∑ i, ∑ j, (⟪Y (π i), Y (π j)⟫ - (tb 19 T0 i j : ℝ) / 2 ^ 20) ^ 2 = ∑ i, ∑ j, (⟪Y i, Y j⟫ - (if i = j then (1048576 : ℝ) else 0) / 2 ^ 20) ^ 2 := fun π => by
    simp only [t]
    let g : Label → Label → ℝ := fun x y => (⟪Y x, Y y⟫ - (if x = y then (1048576 : ℝ) else 0) / 2 ^ 20) ^ 2
    have e : ∀ i j : Label, (⟪Y (π i), Y (π j)⟫ - (if i = j then (1048576 : ℝ) else 0) / 2 ^ 20) ^ 2 = g (π i) (π j) := fun i j => by simp only [g, π.injective.eq_iff]
    simp only [e]
    rw [Equiv.sum_comp π fun x => ∑ j, g x (π j)]
    exact sum_congr rfl fun x _ => Equiv.sum_comp π fun y => g x y
  show ∑ i, ∑ j, _ ≤ _
  rw [key ρ, ← key π]; exact h
/-- **The images of the balance condition.** -/
theorem bal_cond {T0 RB : ℕ} (t : tabK T0 = true) {p q : List ℕ} {b : Bq} (h : imgK T0 RB p q b = true) : CondP b (dB b) (eB b) (fB b) fun Y _ => (∀ i, ‖Y i‖ = 1) → Bal T0 RB Y :=
  (img_sound t h).1.cond fun Y σ l un => (img_sound t h).2 Y σ un l

/-! ### The numbers of a core -/
/-- the norms of the points of a centre, unit `2^-40` -/
def cnK (C t : ℕ) : Bool := allN 19 fun i => Nat.ble (ab (i3 fun l => im (cT C i l) (cT C i l))) (Nat.add 1099511627776 t)
theorem co_ok {D : CAP.Quartic.K.Chart} {K : Core} {t : ℕ} (h : cnK K.C t = true) (k0 : (K.la : ℝ) / 2 ^ 12 * (((D.be : ℝ) / 4096) ^ 2 * r2 D) ≤ (K.ku : ℝ) / 2 ^ 20) : CoOk D K ((t : ℝ) / 2 ^ 41) where
  e0 := by positivity
  cn i hi := by
    have h := abs_le_of_ble (allN_iff.mp h i hi)
    rw [i3_eq] at h
    simp only [im_eq] at h
    have h := (le_abs_self _).trans h
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    unfold cC'
    rw [show ((Nat.add 1099511627776 t : ℕ) : ℝ) = 1099511627776 + t by show ((1099511627776 + t : ℕ) : ℝ) = _; push_cast; ring] at h
    push_cast at h
    have e : ((cT K.C i 0 : ℝ) / 2 ^ 20) ^ 2 + ((cT K.C i 1 : ℝ) / 2 ^ 20) ^ 2 + ((cT K.C i 2 : ℝ) / 2 ^ 20) ^ 2 = ((cT K.C i 0 : ℝ) * cT K.C i 0 + cT K.C i 1 * cT K.C i 1 + cT K.C i 2 * cT K.C i 2) / 2 ^ 40 := by ring
    rw [e, div_le_iff₀ (by positivity)]
    refine h.trans (le_of_eq ?_); ring
  k0 := k0

/-! ### The numbers of the balance -/
/-- the table of the inner products zero (lanes of 24 bits, unit `2^-20`, offset `2^22`) -/
def T0 : ℕ := 0x500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000400000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000400000400000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000400000400000400000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000400000400000400000400000500000000000000000000000000000000000000000000000000000000000000000000000000000000000400000400000400000400000400000400000500000000000000000000000000000000000000000000000000000000000000000000000000000400000400000400000400000400000400000400000500000000000000000000000000000000000000000000000000000000000000000000000400000400000400000400000400000400000400000400000500000000000000000000000000000000000000000000000000000000000000000400000400000400000400000400000400000400000400000400000500000000000000000000000000000000000000000000000000000000000400000400000400000400000400000400000400000400000400000400000500000000000000000000000000000000000000000000000000000400000400000400000400000400000400000400000400000400000400000400000500000000000000000000000000000000000000000000000400000400000400000400000400000400000400000400000400000400000400000400000500000000000000000000000000000000000000000400000400000400000400000400000400000400000400000400000400000400000400000400000500000000000000000000000000000000000400000400000400000400000400000400000400000400000400000400000400000400000400000400000500000000000000000000000000000400000400000400000400000400000400000400000400000400000400000400000400000400000400000400000500000000000000000000000400000400000400000400000400000400000400000400000400000400000400000400000400000400000400000400000500000000000000000400000400000400000400000400000400000400000400000400000400000400000400000400000400000400000400000400000500000000000400000400000400000400000400000400000400000400000400000400000400000400000400000400000400000400000400000400000500000
/-- the bound `∑ i ≠ j, ⟪Y i, Y j⟫² ≤ 361 / 3 - 19 + 0.18`, unit `2^-40` -/
def rBl : ℕ := 111615090375034
theorem id0 : idK T0 = true := by decide +kernel
theorem tab0 : tabK T0 = true := by decide +kernel
/-- the bound for the least energy that the local certificates use -/
def enX : ℝ := (155747552191984587128 : ℕ) / 2 ^ 60
/-- the property that the trees with tubes prove -/
def N2 (X : Config) : Config → Equiv.Perm Label → Prop := fun Y _ => Min X Y → Bal T0 rBl Y → Good X Y
theorem N2.of_tube {X : Config} {A k0 : ℕ} (h : ∀ Y, Min X Y → InB T0 rBl Y → tf A Y < -((k0 : ℕ) : ℝ) / 2 ^ 24 → Good X Y) (Y : Config) (σ π : Equiv.Perm Label) (_ : ∀ i, ‖Y i‖ = 1)
    (l : tf A (fun a => Y (π a)) < -(k0 : ℝ) / 2 ^ 24) : N2 X Y σ := fun m b => by
  obtain ⟨ρ, b⟩ := b
  exact (h _ (m.perm π) (b.id id0 π) l).of_perm
end N19.Near
