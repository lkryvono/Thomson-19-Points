import Certificates.Functions.Conditions
import Certificates.Valley.Wide

/-! # Tubes whose width depends on the balance

The tube of a chart (`N19/Local/Tube.lean`) is wider if the balance `∑ i ≠ j, ⟪Y i, Y j⟫²` is smaller. `coup_condB`: an inequality between the linear function of a chart and the balance that
implies the main property is a condition of the inner trees. The proofs for the single charts, with finitely many ranges of the balance, are in the modules `Certificates/Valley/G*q.lean`. -/
noncomputable section
namespace N19.Near
open Finset CAP.Face CaseGeometry N19.Hull N19.Lab CAP.Quartic
open CAP.Quartic.V hiding dv ctr
open CAP.Face.K (allN sl Bq Hd)
open CAP.Slab.K (tb sy rd cond_beq)
open scoped RealInnerProductSpace
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace Matrix.frobeniusNormedRing

/-- the balance of a configuration, `∑ i ≠ j, ⟪Y i, Y j⟫²` for the table `T0` of the identity -/
def balanceValue (T : ℕ) (Y : Config) : ℝ :=
  ∑ i, ∑ j, (⟪Y i, Y j⟫ - (tb 19 T i j : ℝ) / 2 ^ 20) ^ 2

/-- **The least value of the balance** is `361 / 3 - 19 = 304 / 3`. -/
theorem balance_floor {T : ℕ} (ht : idK T = true) {Y : Config}
    (un : ∀ i, ‖Y i‖ = 1) : 304 / 3 ≤ balanceValue T Y := by
  have term : ∀ i j : Label, ⟪Y i, Y j⟫ ^ 2 =
      (⟪Y i, Y j⟫ - (tb 19 T i j : ℝ) / 2 ^ 20) ^ 2 + if i = j then 1 else 0 := by
    intro i j
    have e := ieq_iff.mp (allN_iff.mp (allN_iff.mp ht i i.isLt) j j.isLt)
    rw [cond_beq] at e
    rw [e]
    by_cases q : i = j
    · subst q
      rw [if_pos rfl, if_pos rfl, real_inner_self_eq_norm_sq, un, CAP.Slab.K.of_eq]
      norm_num
    · rw [if_neg fun h => q (Fin.ext h), if_neg q, CAP.Slab.K.of_eq]
      norm_num
  have s : ∑ i : Label, ∑ j : Label, ⟪Y i, Y j⟫ ^ 2 = balanceValue T Y + 19 := by
    unfold balanceValue
    simp only [term, sum_add_distrib, sum_ite_eq, mem_univ, if_true, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have h := mt_bal un
  rw [s] at h
  nlinarith [sq_nonneg ‖(mt Y).transpose * mt Y - (19 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)‖]

/-- the coefficients of the condition `b` after sending the labels of the chart to those of the triangulation -/
def CoupledCoefficients (b : Bq) (A f : ℕ) (τ : Equiv.Perm Label) : Prop :=
  ∀ i j : Label,
    ((dB b (τ i) (τ j) : ℤ) - eB b (τ i) (τ j) =
      if i = j then 0 else 3 * tb 19 A i j) ∧
    fB b (τ i) (τ j) = if i = j then 0 else f

theorem coupled_cof {b : Bq} {A f : ℕ} (τ : Equiv.Perm Label)
    (coef : CoupledCoefficients b A f τ) (Y : Config) (σ : Equiv.Perm Label)
    (un : ∀ i, ‖Y i‖ = 1) :
    cof (dB b) (eB b) (fB b) Y σ =
      (3 * tf A (fun i => Y ((τ.trans σ) i)) +
        (f : ℝ) / 2 * (3 * balanceValue T0 (fun i => Y ((τ.trans σ) i)) - 342)) / 2 ^ 26 := by
  let π := τ.trans σ
  let Z : Config := fun i => Y (π i)
  have ni (i : Label) : nu σ (π i) = (τ i).val := by
    simp [nu, π, Equiv.trans_apply]
  have zero (i j : Label) : (tb 19 T0 i j : ℝ) = if i = j then 1048576 else 0 := by
    have e := ieq_iff.mp (allN_iff.mp (allN_iff.mp id0 i i.isLt) j j.isLt)
    rw [cond_beq] at e
    by_cases h : i = j
    · subst j; rw [if_pos rfl, e, if_pos rfl, CAP.Slab.K.of_eq]; norm_num
    · rw [if_neg h, e, if_neg fun k => h (Fin.ext k), CAP.Slab.K.of_eq]; norm_num
  let v (i j : Label) : ℝ :=
    (((dB b (nu σ i) (nu σ j) : ℝ) - eB b (nu σ i) (nu σ j)) * ⟪Y i, Y j⟫ +
      fB b (nu σ i) (nu σ j) * ((3 * ⟪Y i, Y j⟫ ^ 2 - 1) / 2)) / 2 ^ 26
  have one (i j : Label) : v (π i) (π j) =
      (3 * (if i = j then 0 else (tb 19 A i j : ℝ) * ⟪Z i, Z j⟫) +
      (f : ℝ) / 2 * (3 * (⟪Z i, Z j⟫ - (tb 19 T0 i j : ℝ) / 2 ^ 20) ^ 2 -
      (1 - (if i = j then 1 else 0)))) / 2 ^ 26 := by
    unfold v
    rw [ni, ni, (coef i j).2, zero]
    change (((dB b (τ i) (τ j) : ℝ) - eB b (τ i) (τ j)) * ⟪Z i, Z j⟫ + _) / _ = _
    have c := (coef i j).1
    by_cases h : i = j
    · subst j
      simp only at c ⊢
      have zc : (dB b (τ i) (τ i) : ℝ) - eB b (τ i) (τ i) = 0 := by exact_mod_cast c
      have uz : ‖Z i‖ = 1 := un _
      rw [zc, real_inner_self_eq_norm_sq, uz]
      norm_num
    · simp only [if_neg h] at c ⊢
      have zc : (dB b (τ i) (τ j) : ℝ) - eB b (τ i) (τ j) = 3 * tb 19 A i j := by exact_mod_cast c
      rw [zc]
      norm_num
      ring
  change (∑ i, ∑ j, v i j) = (3 * tf A Z + (f : ℝ) / 2 * (3 * balanceValue T0 Z - 342)) / 2 ^ 26
  calc
    _ = ∑ i, ∑ j, v (π i) (π j) := by
      conv_lhs => rw [← Equiv.sum_comp π]
      exact sum_congr rfl fun i _ => (Equiv.sum_comp π (v (π i))).symm
    _ = _ := by
      simp only [one, ← sum_div, sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const,
        sum_ite_eq, mem_univ, if_true, card_univ, Fintype.card_fin, nsmul_eq_mul]
      unfold tf balanceValue
      ring

/-- **The test of an image**: `b` is three times the linear function `A` plus `f` times the balance, in the numbering of the triangulation; `q` is the inverse of `p`. -/
def coupK (A f : ℕ) (p q : List ℕ) (b : Bq) : Bool :=
  and (allN 19 fun i => and (and (Nat.blt (sl p i) 19) (Nat.blt (sl q i) 19)) (and (Nat.beq (sl p (sl q i)) i) (Nat.beq (sl q (sl p i)) i)))
    (allN 19 fun i => allN 19 fun j => cond (Nat.beq i j) true (and (Nat.beq (Nat.add (ent b.d1 i j) 12582912) (Nat.add (ent b.e1 i j) (Nat.mul 3 (tn A (sl p i) (sl p j)))))
      (Nat.beq (ent b.d2 i j) f)))

/-- **A tube whose width depends on the balance is a condition.** -/
theorem coup_condB {A f k : ℕ} {p q : List ℕ} {b : Bq} (ok : bqK b = true) (h : coupK A f p q b = true) (hk : b.k = k) {a c : ℝ} (ha : (f : ℝ) / 196608 = a)
    (margin : 16 + (171 * (f : ℝ) - (k : ℝ) / 2 ^ 24) / (3 * 98304) ≤ c) {X : Config}
    (tu : ∀ Y, Min X Y → InB T0 rBw Y → 16 + tf A Y / 98304 + a * balanceValue T0 Y < c → Good X Y) (h' : Hd) (os : List (Bq × Bq)) :
    CondP b (dB b) (eB b) (fB b) (Nout h' os (MnB rBw X)) := by
  unfold coupK at h
  rw [and_iff'] at h
  obtain ⟨h1, h2⟩ := h
  have h1 : ∀ i < 19, sl p i < 19 ∧ sl q i < 19 ∧ sl p (sl q i) = i ∧ sl q (sl p i) = i := fun i hi => by
    have := allN_iff.mp h1 i hi
    simp only [and_iff'] at this
    exact ⟨Nat.le_of_ble_eq_true this.1.1, Nat.le_of_ble_eq_true this.1.2, Nat.eq_of_beq_eq_true this.2.1, Nat.eq_of_beq_eq_true this.2.2⟩
  let τ : Equiv.Perm Label :=
    { toFun := fun a => ⟨sl q a.val, (h1 _ a.isLt).2.1⟩
      invFun := fun i => ⟨sl p i.val, (h1 _ i.isLt).1⟩
      left_inv := fun a => Fin.ext (h1 _ a.isLt).2.2.1
      right_inv := fun i => Fin.ext (h1 _ i.isLt).2.2.2 }
  have coef : CoupledCoefficients b A f τ := fun i j => by
    have t := ok
    unfold bqK at t
    rw [and_iff', and_iff'] at t
    obtain ⟨d1, -, -, -, d5, -⟩ := mat_sound t.1
    obtain ⟨e1, -, -, -, e5, -⟩ := mat_sound t.2.1
    obtain ⟨g1, -, -, -, g5, -⟩ := mat_sound t.2.2
    have D : dB b = ent b.d1 := d1
    have E : eB b = ent b.e1 := e1
    have F : fB b = ent b.d2 := g1
    obtain ⟨-, qi, pi, -⟩ := h1 i.val i.isLt
    obtain ⟨-, qj, pj, -⟩ := h1 j.val j.isLt
    show ((dB b (sl q i) (sl q j) : ℤ) - eB b (sl q i) (sl q j) = _) ∧ fB b (sl q i) (sl q j) = _
    rw [D, E, F]
    by_cases n : i = j
    · subst n; rw [if_pos rfl, if_pos rfl, d5, e5, g5]; simp
    · have ne : sl q i.val ≠ sl q j.val := fun w => n (Fin.ext (by rw [← pi, w, pj]))
      have w := allN_iff.mp (allN_iff.mp h2 _ qi) _ qj
      rw [cond_beq, if_neg ne, and_iff', pi, pj] at w
      have w1 : ent b.d1 (sl q i) (sl q j) + 12582912 = ent b.e1 (sl q i) (sl q j) + 3 * tn A i j := Nat.eq_of_beq_eq_true w.1
      have w2 : ent b.d2 (sl q i) (sl q j) = f := Nat.eq_of_beq_eq_true w.2
      rw [if_neg n, if_neg n, tb_eq]
      exact ⟨by omega, w2⟩
  apply bqK_cond ok
  intro Y σ un hv
  refine .inl fun m bal => ?_
  obtain ⟨ρ, hbal⟩ := bal
  apply Good.of_perm (π := τ.trans σ)
  apply tu _ (m.perm (τ.trans σ)) (hbal.id id0 (τ.trans σ))
  unfold Vio at hv
  rw [coupled_cof τ coef Y σ un, hk] at hv
  rw [← ha]
  linarith only [hv, margin]
end N19.Near
