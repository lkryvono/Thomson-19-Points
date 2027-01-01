import N19.Local.Conditions
import Certificates.Functions.Half

/-! # Division of a triangulation by a linear function of the inner products

A pair of conditions `o`, `i`: a configuration that violates `o` satisfies `i`. The certificates of the outer tree use `o`, those of the inner tree use `i`. In the outer tree also the images of `o`
under the automorphisms of the triangulation are used. -/
noncomputable section
namespace N19.Near
open Finset CAP.Face CaseGeometry N19.Hull N19.Lab CAP.Quartic
open CAP.Face.K (allN frc sl Bq Hd Tr trK autK hqOf)
open CAP.Slab.K (sn)
open scoped RealInnerProductSpace

/-- `σ'` is a numbering for the triangulation as well -/
def Same (h : Hd) (σ σ' : Equiv.Perm Label) : Prop := ∀ (Y : Config) (A : Faceted Y), HasHull A h σ → HasHull A h σ'
theorem Same.refl (h : Hd) (σ : Equiv.Perm Label) : Same h σ σ := fun _ _ a => a
theorem Same.trans {h : Hd} {σ σ' σ'' : Equiv.Perm Label} (a : Same h σ σ') (b : Same h σ' σ'') : Same h σ σ'' := fun Y A c => b Y A (a Y A c)
theorem Same.aut {h : Hd} (g : Aut h) (σ : Equiv.Perm Label) : Same h σ (g.p.symm.trans σ) := fun Y A hσ i j => by
  have := g.adj (g.p.symm i) (g.p.symm j)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
  rw [this]; exact hσ _ _
/-- the condition is violated -/
def Vio (b : Bq) (Y : Config) (σ : Equiv.Perm Label) : Prop := cof (dB b) (eB b) (fB b) Y σ < -((b.k : ℝ) / 2 ^ 50)

/-! ### The numbers of a condition -/
/-- the entry `i, j` of a packed matrix, for the kernel -/
def ent (X i j : ℕ) : ℕ := cond (off i j) 0 (CAP.slot 64 X (Nat.add (Nat.mul 20 i) j))
def matK (X : ℕ) : Bool := and (Nat.beq X (pkM (ent X))) (allN 19 fun i => allN 19 fun j => and (Nat.blt (ent X i j) 1073741824) (Nat.beq (ent X i j) (ent X j i)))
def bqK (b : Bq) : Bool := and (matK b.d1) (and (matK b.e1) (matK b.d2))
theorem ent_eq (X i j : ℕ) : ent X i j = if i ≠ j ∧ i < 19 ∧ j < 19 then CAP.slot 64 X (20 * i + j) else 0 := by
  unfold ent
  cases h : off i j
  · rw [if_pos (off_iff.mp h)]; exact cond_false _ _
  · rw [if_neg fun q => by rw [off_iff.mpr q] at h; exact Bool.false_ne_true h]; exact cond_true _ _
theorem mat_sound {X : ℕ} (t : matK X = true) : rdM X = ent X ∧ X = CAP.Face.mt (ent X) ∧ (∀ i j, ent X i j < 1073741824) ∧ (∀ i, ent X i 19 = 0) ∧ (∀ i, ent X i i = 0) ∧ ∀ i j, ent X i j = ent X j i := by
  unfold matK at t
  rw [and_iff'] at t
  obtain ⟨t1, t2⟩ := t
  have t1 : X = pkM (ent X) := Nat.eq_of_beq_eq_true t1
  have z : ∀ i, ent X i 19 = 0 := fun i => by rw [ent_eq, if_neg (by omega)]
  have q : ∀ i < 19, ∀ j < 19, ent X i j < 1073741824 ∧ ent X i j = ent X j i := fun i hi j hj => by
    have := allN_iff.mp (allN_iff.mp t2 i hi) j hj
    rw [and_iff'] at this
    exact ⟨Nat.le_of_ble_eq_true this.1, Nat.eq_of_beq_eq_true this.2⟩
  have o : ∀ i j, ¬(i < 19 ∧ j < 19) → ent X i j = 0 := fun i j c => by rw [ent_eq, if_neg fun q => c q.2]
  have l : ∀ i j, ent X i j < 1073741824 := fun i j => by
    by_cases c : i < 19 ∧ j < 19
    · exact (q i c.1 j c.2).1
    · rw [o i j c]; norm_num
  refine ⟨?_, ?_, l, z, fun i => by rw [ent_eq, if_neg fun q => q.1 rfl], fun i j => ?_⟩
  · have := rdM_pk (f := ent X) z (fun i j => (l i j).trans (by norm_num)) o
    rwa [← t1] at this
  · have := pkM_eq z; rwa [← t1] at this
  · by_cases c : i < 19 ∧ j < 19
    · exact (q i c.1 j c.2).2
    · rw [o i j c, o j i fun d => c ⟨d.2, d.1⟩]
theorem bqK_cond {b : Bq} (t : bqK b = true) {N : Config → Equiv.Perm Label → Prop} (hN : ∀ Y σ, (∀ i, ‖Y i‖ = 1) → Vio b Y σ → N Y σ) : CondP b (dB b) (eB b) (fB b) N := by
  unfold bqK at t
  rw [and_iff', and_iff'] at t
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := mat_sound t.1
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := mat_sound t.2.1
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mat_sound t.2.2
  have k : ∀ (Y : Config) (σ : Equiv.Perm Label), (∀ i, ‖Y i‖ = 1) → ¬N Y σ → -((b.k : ℝ) / 2 ^ 50) ≤ cof (dB b) (eB b) (fB b) Y σ := fun Y σ un no => not_lt.mp fun l => no (hN Y σ un l)
  have d : dB b = ent b.d1 := a1
  have e : eB b = ent b.e1 := b1
  have f : fB b = ent b.d2 := c1
  refine ⟨?_, ?_, ?_, k⟩
  · rw [d, e, f]; exact ⟨a2, b2, c2, a3, b3, c3, a4, b4, c4⟩
  · intro i _; rw [d, e, f]; exact ⟨a5 i, b5 i, c5 i⟩
  · intro i _ j _; rw [d, e, f]; exact ⟨a6 i j, b6 i j, c6 i j⟩

/-! ### Images under automorphisms -/
/-- `b'` is the image of `b` under the permutation `m` -/
def imaK (m : List ℕ) (b b' : Bq) : Bool := and (Nat.beq b'.k b.k) (allN 19 fun i => allN 19 fun j =>
  and (Nat.beq (ent b'.d1 i j) (ent b.d1 (sl m i) (sl m j))) (and (Nat.beq (ent b'.e1 i j) (ent b.e1 (sl m i) (sl m j))) (Nat.beq (ent b'.d2 i j) (ent b.d2 (sl m i) (sl m j)))))
theorem ima_aut {h : Hd} (H : HdP h) {m g : List ℕ} (ta : autK h.E m g = true) {b b' : Bq} (t : bqK b = true) (t' : bqK b' = true) (ti : imaK m b b' = true) :
    ∃ a : Aut h, a.g = g ∧ ∀ (Y : Config) (σ : Equiv.Perm Label), Vio b' Y σ → Vio b Y (a.p.symm.trans σ) := by
  obtain ⟨a, ag, am⟩ := autK_sound H ta
  refine ⟨a, ag, fun Y σ v => ?_⟩
  unfold bqK at t t'
  rw [and_iff', and_iff'] at t t'
  unfold imaK at ti
  rw [and_iff'] at ti
  have ek : b'.k = b.k := Nat.eq_of_beq_eq_true ti.1
  have e : ∀ i < 19, ∀ j < 19, ent b'.d1 i j = ent b.d1 (sl m i) (sl m j) ∧ ent b'.e1 i j = ent b.e1 (sl m i) (sl m j) ∧ ent b'.d2 i j = ent b.d2 (sl m i) (sl m j) := fun i hi j hj => by
    have := allN_iff.mp (allN_iff.mp ti.2 i hi) j hj
    rw [and_iff', and_iff'] at this
    exact ⟨Nat.eq_of_beq_eq_true this.1, Nat.eq_of_beq_eq_true this.2.1, Nat.eq_of_beq_eq_true this.2.2⟩
  have n : ∀ x : Label, nu (a.p.symm.trans σ) x = sl m (nu σ x) := fun x => am (σ.symm x)
  unfold Vio at v ⊢
  rw [ek] at v
  refine lt_of_eq_of_lt (sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_) v
  obtain ⟨e1, e2, e3⟩ := e _ (nu_lt (σ := σ) x) _ (nu_lt (σ := σ) y)
  rw [n, n, show dB b = ent b.d1 from (mat_sound t.1).1, show eB b = ent b.e1 from (mat_sound t.2.1).1, show fB b = ent b.d2 from (mat_sound t.2.2).1,
    show dB b' = ent b'.d1 from (mat_sound t'.1).1, show eB b' = ent b'.e1 from (mat_sound t'.2.1).1, show fB b' = ent b'.d2 from (mat_sound t'.2.2).1, e1, e2, e3]

theorem ima_vio {h : Hd} (H : HdP h) {m g : List ℕ} (ta : autK h.E m g = true) {b b' : Bq} (t : bqK b = true) (t' : bqK b' = true) (ti : imaK m b b' = true) {Y : Config} {σ : Equiv.Perm Label}
    (v : Vio b' Y σ) : ∃ σ', Same h σ σ' ∧ Vio b Y σ' :=
  let ⟨a, _, q⟩ := ima_aut H ta t t' ti; ⟨a.p.symm.trans σ, Same.aut a σ, q Y σ v⟩

/-! ### A pair of opposite conditions -/
/-- the linear parts of `o` and `i` cancel up to small numbers, the quadratic part of `i` has equal weights `f` -/
def oppK (o i : Bq) (f : ℕ) : Bool :=
  and (allN 19 fun x => allN 19 fun y => or (Nat.beq x y) (and (Nat.beq (ent o.d2 x y) 0) (Nat.beq (ent i.d2 x y) f)))
    (Nat.ble (Nat.mul (Nat.add (Nat.mul 19 f) (sn 19 fun x => sn 19 fun y => Nat.add (Nat.sub (Nat.add (ent o.d1 x y) (ent i.d1 x y)) (Nat.add (ent o.e1 x y) (ent i.e1 x y)))
      (Nat.sub (Nat.add (ent o.e1 x y) (ent i.e1 x y)) (Nat.add (ent o.d1 x y) (ent i.d1 x y))))) 16777216) (Nat.add o.k i.k))
theorem sub_abs (a b : ℕ) : ((a - b + (b - a) : ℕ) : ℝ) = |(a : ℝ) - b| := by
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
/-- **The conditions of a pair are not both violated.** -/
theorem opp_sound {o i : Bq} {f : ℕ} (tO : bqK o = true) (tI : bqK i = true) (t : oppK o i f = true) {Y : Config} (un : ∀ a, ‖Y a‖ = 1) {σ : Equiv.Perm Label} (vo : Vio o Y σ) (vi : Vio i Y σ) : False := by
  unfold bqK at tO tI
  rw [and_iff', and_iff'] at tO tI
  unfold oppK at t
  rw [and_iff'] at t
  obtain ⟨t1, t2⟩ := t
  have q : ∀ x < 19, ∀ y < 19, x ≠ y → ent o.d2 x y = 0 ∧ ent i.d2 x y = f := fun x hx y hy ne => by
    have := allN_iff.mp (allN_iff.mp t1 x hx) y hy
    rw [or_iff'] at this
    rcases this with h | h
    · exact absurd (Nat.eq_of_beq_eq_true h) ne
    · rw [and_iff'] at h; exact ⟨Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2⟩
  let de : ℕ → ℕ → ℝ := fun x y => ((ent o.d1 x y : ℝ) + ent i.d1 x y) - (ent o.e1 x y + ent i.e1 x y)
  have t2 : ((19 * f : ℕ) : ℝ) + ∑ x ∈ range 19, ∑ y ∈ range 19, |de x y| ≤ ((o.k : ℝ) + i.k) / 2 ^ 24 := by
    have t2 := Nat.le_of_ble_eq_true t2
    have t2 : (((19 * f + (sn 19 fun x => sn 19 fun y => (ent o.d1 x y + ent i.d1 x y) - (ent o.e1 x y + ent i.e1 x y) + ((ent o.e1 x y + ent i.e1 x y) - (ent o.d1 x y + ent i.d1 x y)))) * 16777216 : ℕ) : ℝ) ≤ ((o.k + i.k : ℕ) : ℝ) := by
      exact_mod_cast t2
    rw [CAP.Slab.K.sn_eq, Nat.cast_mul, Nat.cast_add, Nat.cast_sum, Nat.cast_add] at t2
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) t2
    push_cast
    congr 1
    · congr 1
      refine sum_congr rfl fun x _ => ?_
      rw [CAP.Slab.K.sn_eq, Nat.cast_sum]
      exact sum_congr rfl fun y _ => by rw [sub_abs]; simp only [de]; push_cast; rfl
    · norm_num
  have do_ : dB o = ent o.d1 := (mat_sound tO.1).1
  have eo : eB o = ent o.e1 := (mat_sound tO.2.1).1
  have fo : fB o = ent o.d2 := (mat_sound tO.2.2).1
  have di : dB i = ent i.d1 := (mat_sound tI.1).1
  have ei : eB i = ent i.e1 := (mat_sound tI.2.1).1
  have fi : fB i = ent i.d2 := (mat_sound tI.2.2).1
  have zo := (mat_sound tO.2.2).2.2.2.2.1
  have zi := (mat_sound tI.2.2).2.2.2.2.1
  -- the quadratic part
  have p2 : 0 ≤ ∑ x : Label, ∑ y : Label, (3 * ⟪Y x, Y y⟫ ^ 2 - 1) / 2 := by
    have a := mt_bal un
    have b : 0 ≤ ∑ x : Label, ∑ y : Label, ⟪Y x, Y y⟫ ^ 2 - 361 / 3 := by rw [← a]; exact sq_nonneg _
    have c : ∑ x : Label, ∑ y : Label, (3 * ⟪Y x, Y y⟫ ^ 2 - 1) / 2 = 3 / 2 * (∑ x : Label, ∑ y : Label, ⟪Y x, Y y⟫ ^ 2) - 361 / 2 := by
      simp only [sub_div, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum]
      congr 1
      · exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
      · norm_num
    rw [c]; linarith
  have key : ∀ x y : Label, -|de (nu σ x) (nu σ y)| + f * ((3 * ⟪Y x, Y y⟫ ^ 2 - 1) / 2) - (if x = y then (f : ℝ) else 0) ≤
      ((dB o (nu σ x) (nu σ y) : ℝ) - eB o (nu σ x) (nu σ y)) * ⟪Y x, Y y⟫ + fB o (nu σ x) (nu σ y) * ((3 * ⟪Y x, Y y⟫ ^ 2 - 1) / 2) +
      (((dB i (nu σ x) (nu σ y) : ℝ) - eB i (nu σ x) (nu σ y)) * ⟪Y x, Y y⟫ + fB i (nu σ x) (nu σ y) * ((3 * ⟪Y x, Y y⟫ ^ 2 - 1) / 2)) := fun x y => by
    rw [do_, eo, fo, di, ei, fi]
    have a := abs_real_inner_le_norm (Y x) (Y y)
    rw [un, un, mul_one] at a
    have b : |de (nu σ x) (nu σ y) * ⟪Y x, Y y⟫| ≤ |de (nu σ x) (nu σ y)| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) a
    have b := (abs_le.mp b).1
    have r : ((ent o.d1 (nu σ x) (nu σ y) : ℝ) - ent o.e1 (nu σ x) (nu σ y)) * ⟪Y x, Y y⟫ + ((ent i.d1 (nu σ x) (nu σ y) : ℝ) - ent i.e1 (nu σ x) (nu σ y)) * ⟪Y x, Y y⟫ = de (nu σ x) (nu σ y) * ⟪Y x, Y y⟫ := by
      simp only [de]; ring
    by_cases c : x = y
    · subst c
      rw [zo, zi, if_pos rfl, real_inner_self_eq_norm_sq, un] at *
      norm_num at b r ⊢; linarith
    · have ne : nu σ x ≠ nu σ y := fun w => c (σ.symm.injective (Fin.ext w))
      obtain ⟨q1, q2⟩ := q _ (nu_lt (σ := σ) x) _ (nu_lt (σ := σ) y) ne
      rw [q1, q2, if_neg c]
      push_cast; linarith
  have s := sum_le_sum fun x (_ : x ∈ (univ : Finset Label)) => sum_le_sum fun y (_ : y ∈ (univ : Finset Label)) => key x y
  unfold Vio cof at vo vi
  simp only [← sum_div] at vo vi
  simp only [sum_add_distrib, sum_sub_distrib, sum_neg_distrib, ← mul_sum, sum_ite_eq, mem_univ, if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at s vo vi
  rw [sum_nu2 (σ := σ) fun x y => |de x y|] at s
  have f0 : (0 : ℝ) ≤ f := Nat.cast_nonneg f
  have m := mul_nonneg f0 p2
  rw [div_lt_iff₀ (by positivity)] at vo vi
  push_cast at t2 s
  have r1 : -((o.k : ℝ) / 2 ^ 50) * 2 ^ 26 = -(o.k / 2 ^ 24) := by ring
  have r2 : -((i.k : ℝ) / 2 ^ 50) * 2 ^ 26 = -(i.k / 2 ^ 24) := by ring
  rw [r1] at vo
  rw [r2] at vi
  rw [add_div] at t2
  linarith

/-! ### The theorem of a divided triangulation -/
/-- the property of the outer tree -/
def Nout (h : Hd) (os : List (Bq × Bq)) (N : Config → Prop) : Config → Equiv.Perm Label → Prop := fun Y σ => N Y ∨ ∃ p ∈ os, ∃ σ', Same h σ σ' ∧ Vio p.1 Y σ'
/-- the property of the inner tree of the pair `p` number `k`: the tubes with smaller numbers are used as well, and the condition may be violated in another numbering, if `p.1` is violated there too -/
def Nin (h : Hd) (os : List (Bq × Bq)) (k : ℕ) (p : Bq × Bq) (N : Config → Prop) : Config → Equiv.Perm Label → Prop := fun Y σ => Nout h (os.take k) N Y σ ∨ ∃ σ', (Vio p.1 Y σ → Vio p.1 Y σ') ∧ Vio p.2 Y σ'
theorem Nout.aut {h : Hd} {os : List (Bq × Bq)} {N : Config → Prop} (g : Aut h) (Y : Config) (σ : Equiv.Perm Label) (n : Nout h os N Y (g.p.symm.trans σ)) : Nout h os N Y σ :=
  n.imp id fun ⟨p, hp, σ', s, v⟩ => ⟨p, hp, σ', (Same.aut g σ).trans s, v⟩
theorem Nin.aut {h : Hd} {os : List (Bq × Bq)} {k : ℕ} {o i : Bq} {N : Config → Prop} {g : Aut h} (v : ∀ (Y : Config) (σ : Equiv.Perm Label), Vio o Y σ → Vio o Y (g.p.symm.trans σ)) (Y : Config) (σ : Equiv.Perm Label)
    (n : Nin h os k (o, i) N Y (g.p.symm.trans σ)) : Nin h os k (o, i) N Y σ :=
  n.imp (Nout.aut g Y σ) fun ⟨σ', u, w⟩ => ⟨σ', fun l => u (v Y σ l), w⟩
theorem in_cond {h : Hd} {os : List (Bq × Bq)} {k : ℕ} {o i : Bq} {N : Config → Prop} (t : bqK i = true) : CondP i (dB i) (eB i) (fB i) (Nin h os k (o, i) N) :=
  bqK_cond t fun _ σ _ v => .inr ⟨σ, id, v⟩
/-- **The theorem of a divided triangulation.** -/
theorem split (K : Known) {h : Hd} (H : HdP h) {N : Config → Prop} {os : List (Bq × Bq)} (ho : ∀ p ∈ os, bqK p.1 = true ∧ bqK p.2 = true ∧ ∃ f, oppK p.1 p.2 f = true)
    (out : Shut N19.Tab.L h (Nout h os N) 0 N19.Tab.top) (inn : ∀ (k : ℕ) (hk : k < os.length), Shut N19.Tab.L h (Nin h os k os[k] N) 0 N19.Tab.top) : Treat N h := fun Y hY A σ hσ => by
  have c := fun {M : Config → Equiv.Perm Label → Prop} (s : Shut N19.Tab.L h M 0 N19.Tab.top) => closed_of K N19.Tab.cube.ax.len N19.Tab.x0 N19.Tab.x1 H N19.Tab.top_ok s
  have key : ∀ (k : ℕ) (hk : k < os.length) (σ : Equiv.Perm Label), HasHull A h σ → Vio os[k].1 Y σ → N Y := fun k => by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk σ hσ v
      rcases c (inn k hk) Y hY A σ hσ with (n | ⟨p, hp, σ', s, v'⟩) | ⟨σ', u, w⟩
      · exact n
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
        rw [List.length_take] at hj
        rw [List.getElem_take] at v'
        exact ih j (by omega) (by omega) σ' (s Y A hσ) v'
      · obtain ⟨b1, b2, f, b3⟩ := ho os[k] (List.getElem_mem hk)
        exact (opp_sound b1 b2 b3 hY.1.2 (u v) w).elim
  rcases c out Y hY A σ hσ with n | ⟨p, hp, σ', s, v⟩
  · exact n
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    exact key j hj σ' (s Y A hσ) v
/-- **A certificate with general conditions that passes the test treats its box.** -/
theorem certC (K : Known) {h : Hd} (H : HdP h) {hq : CAP.Face.K.Hq} (e : hq = hqOf h) {Bs : List Bq} {N : Config → Equiv.Perm Label → Prop} (hb : ∀ b ∈ Bs, CondP b (dB b) (eB b) (fB b) N)
    {x : CAP.Face.K.Ce} (t : CAP.Face.K.ceH N19.Tab.cq N19.Tab.hk hq Bs N19.Tab.z0 x = true) :
    Red N19.Tab.L h N (CAP.Face.K.bxC x).1 (CAP.Face.K.bxC x).2.1 (CAP.Face.K.bxC x).2.2.1 (CAP.Face.K.bxC x).2.2.2 :=
  cert_redC K N19.Tab.cqP N19.Tab.hkP N19.Tab.ee N19.Tab.cqF N19.Tab.cqU N19.Tab.p0 N19.Tab.p1 H hb (e ▸ t)
/-- a condition of the outer tree and its images -/
theorem out_cond {h : Hd} {os : List (Bq × Bq)} {N : Config → Prop} {p : Bq × Bq} (hp : p ∈ os) (t : bqK p.1 = true) : CondP p.1 (dB p.1) (eB p.1) (fB p.1) (Nout h os N) :=
  bqK_cond t fun _ σ _ v => .inr ⟨p, hp, σ, Same.refl h σ, v⟩
theorem ima_cond {h : Hd} (H : HdP h) {os : List (Bq × Bq)} {N : Config → Prop} {p : Bq × Bq} (hp : p ∈ os) (t : bqK p.1 = true) {m g : List ℕ} (ta : autK h.E m g = true) {b' : Bq} (t' : bqK b' = true)
    (ti : imaK m p.1 b' = true) : CondP b' (dB b') (eB b') (fB b') (Nout h os N) :=
  bqK_cond t' fun _ _ _ v => let ⟨σ', s, v'⟩ := ima_vio H ta t t' ti v; .inr ⟨p, hp, σ', s, v'⟩
theorem _root_.N19.Hull.CondP.mono {b : Bq} {D E F : ℕ → ℕ → ℕ} {N N' : Config → Equiv.Perm Label → Prop} (c : CondP b D E F N) (h : ∀ Y σ, N Y σ → N' Y σ) : CondP b D E F N' := ⟨c.P, c.z, c.s, fun Y σ un no => c.k Y σ un fun n => no (h Y σ n)⟩
/-- the main property -/
def Mn (X : Config) : Config → Prop := fun Y => Min X Y → Bal T0 rBl Y → Good X Y
theorem tube_cond {A k0 : ℕ} (sm : smK A = true) {p q : List ℕ} {b : Bq} (h : linK A k0 p q b = true) {X : Config} (tu : ∀ Y, Min X Y → InB T0 rBl Y → tf A Y < -((k0 : ℕ) : ℝ) / 2 ^ 24 → Good X Y)
    (h' : Hd) (os : List (Bq × Bq)) : CondP b (dB b) (eB b) (fB b) (Nout h' os (Mn X)) := lin_cond sm h fun Y σ π un l => .inl (N2.of_tube tu Y σ π un l)
/-- the balance and the main part give the theorem of the triangulation -/
theorem treat_bal {h : Hd} {X : Config} (b : Treat (fun Y => Bal T0 rBl Y) h) (t : Treat (Mn X) h) : Treat (fun Y => Min X Y → Good X Y) h :=
  fun Y hY A σ hσ m => t Y hY A σ hσ m (b Y hY A σ hσ)
end N19.Near
