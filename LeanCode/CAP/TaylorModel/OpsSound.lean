module

public import CAP.TaylorModel.Ops
public import CAP.TaylorModel.PosSound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Soundness of the strict operations

`M.Enc T f` says that `T` encloses `f` if the flag of `T` is set. The flag of a result contains the flags of the operands, so
`Enc` passes through every operation without a side condition, and a test of the last flag is enough.

* `Sem.Enc.rmul`, …, `Sem.Enc.hornR`, `Sem.Enc.hornE`: the operations and the polynomials (`polyZ`).
* `Pat.slotT_enc`, `emb_enc`: a model in one variable as a model in three variables.
* `mapTM_eq`, `mapTMM_eq`, `vecH_eq`, `clen_eq`: the functions with continuations are the plain functions on lists.
* `Sem.vecP_enc`, `Sem.clenP_enc`: Horner's and Clenshaw's rule for lists of functions (`vecR`, `clenR`).
-/

@[expose] public section

namespace CAP.TaylorModel

theorem withTM_apply {R : Type} (T : TM) (k : TM → R) : withTM T k = k T := by
  obtain ⟨v, a, s, e, ok⟩ := T
  unfold withTM
  rw [withNat_apply, withNat_apply, withNat_apply, withNat_apply]
  cases ok <;> rfl

theorem sgn_abs (z : ℤ) : (if sgn z = true then -((z.natAbs : ℕ) : ℝ) else ((z.natAbs : ℕ) : ℝ)) = z := by
  cases z with
  | ofNat n => simp [sgn]
  | negSucc n =>
    have h : ((Int.negSucc n).natAbs : ℕ) = n + 1 := rfl
    rw [h]
    simp only [sgn, if_true, Int.cast_negSucc]

/-- The value of a polynomial with integer coefficients. -/
noncomputable def polyZ (l : List ℤ) (x : ℝ) : ℝ := l.foldr (fun a r => a + x * r) 0

@[simp] theorem polyZ_nil (x : ℝ) : polyZ [] x = 0 := rfl
@[simp] theorem polyZ_cons (a : ℤ) (l : List ℤ) (x : ℝ) : polyZ (a :: l) x = a + x * polyZ l x := rfl

namespace Sem
variable {X : Type*} {M : Sem X} {A B G T : TM} {f g : X → ℝ}

variable (M) in
/-- The model encloses the function if its flag is set. -/
def Enc (T : TM) (f : X → ℝ) : Prop := T.ok = true → M.Encl T f

theorem Enc.congr (h : M.Enc T f) (hfg : ∀ x ∈ M.D, f x = g x) : M.Enc T g := fun ok => M.congr (h ok) hfg

theorem Enc.rf (h : M.Enc A f) : M.Enc (TaylorModel.rf M.c A) f := by
  rw [TaylorModel.rf, withTM_apply]
  exact fun ok => M.refresh (h ok)

theorem Enc.zero : M.Enc zeroTM (fun _ => 0) := fun _ => M.zero

theorem Enc.mul (hA : M.Enc A f) (hB : M.Enc B g) : M.Enc (TaylorModel.mul M.c A B) (fun x => f x * g x) :=
  fun ok => M.mul (hA (mul_ok ok).1) (hB (mul_ok ok).2) ok

theorem Enc.add (hA : M.Enc A f) (hB : M.Enc B g) : M.Enc (TaylorModel.add M.c A B) (fun x => f x + g x) :=
  fun ok => M.add (hA (add_ok ok).1) (hB (add_ok ok).2) ok

theorem Enc.neg (hA : M.Enc A f) : M.Enc (TaylorModel.neg M.c A) (fun x => -f x) := fun ok => M.neg (hA ok)

theorem Enc.addC (hA : M.Enc A f) (ng : Bool) (mag dq : ℕ) (κ : ℝ)
    (h : |κ - (if ng then -(mag : ℝ) else mag) / 2 ^ M.c.S| ≤ (dq : ℝ) / 2 ^ M.c.S) :
    M.Enc (TaylorModel.addC M.c ng mag dq A) (fun x => f x + κ) := fun ok => M.addC (hA (addC_ok ok)) ng mag dq κ h ok

theorem Enc.smul (hA : M.Enc A f) (ng : Bool) (q dq : ℕ) (σ : ℝ)
    (h : |σ - (if ng then -(q : ℝ) else q) / 2 ^ M.c.S| ≤ (dq : ℝ) / 2 ^ M.c.S) :
    M.Enc (TaylorModel.smul M.c ng q dq A) (fun x => σ * f x) := fun ok => M.smul (hA (smul_ok ok)) ng q dq σ h ok

theorem Enc.rmul (hA : M.Enc A f) (hB : M.Enc B g) : M.Enc (TaylorModel.rmul M.c A B) (fun x => f x * g x) := (hA.mul hB).rf
theorem Enc.radd (hA : M.Enc A f) (hB : M.Enc B g) : M.Enc (TaylorModel.radd M.c A B) (fun x => f x + g x) := (hA.add hB).rf
theorem Enc.rsub (hA : M.Enc A f) (hB : M.Enc B g) : M.Enc (TaylorModel.rsub M.c A B) (fun x => f x - g x) :=
  ((hA.add hB.neg).rf).congr fun _ _ => (sub_eq_add_neg _ _).symm

theorem Enc.addZ (hA : M.Enc A f) (z : ℤ) : M.Enc (TaylorModel.addZ M.c z A) (fun x => f x + z / 2 ^ M.c.S) := by
  refine hA.addC _ _ _ _ ?_
  rw [sgn_abs, sub_self, abs_zero]
  positivity

theorem one_err : |(1 : ℝ) - (if false = true then -((M.c.twoS : ℕ) : ℝ) else ((M.c.twoS : ℕ) : ℝ)) / 2 ^ M.c.S| ≤
    ((0 : ℕ) : ℝ) / 2 ^ M.c.S := M.one_exact

theorem Enc.oneP (hA : M.Enc A f) : M.Enc (TaylorModel.oneP M.c A) (fun x => 1 + f x) :=
  ((hA.addC false M.c.twoS 0 1 M.one_exact).rf).congr fun _ _ => add_comm _ _
theorem Enc.oneM (hA : M.Enc A f) : M.Enc (TaylorModel.oneM M.c A) (fun x => 1 - f x) :=
  ((hA.neg.addC false M.c.twoS 0 1 M.one_exact).rf).congr fun _ _ => by ring

/-- `x - 1`. -/
theorem Enc.subOne (hA : M.Enc A f) : M.Enc (TaylorModel.rf M.c (TaylorModel.addC M.c true M.c.twoS 0 A)) (fun x => f x - 1) := by
  refine ((hA.addC true M.c.twoS 0 (-1) ?_).rf).congr fun _ _ => (sub_eq_add_neg _ _).symm
  rw [if_pos rfl, M.hS]
  push_cast
  rw [neg_div, div_self (by positivity), sub_self, abs_zero]
  positivity

theorem Enc.rinv (hA : M.Enc A f) : M.Enc (TaylorModel.rinv M.c A) (fun x => (f x)⁻¹) := by
  refine Enc.rf fun ok => ?_
  have h1 := recip_ok ok
  have h2 : (TaylorModel.mul M.c (TaylorModel.newton M.c A 0 8 (inv0 M.c A)) A).ok = true := by
    have h3 := h1.2
    simpa using h3
  exact (M.invN_sound (hA (mul_ok h2).2) 8 0 ok).2

theorem ratZ_err (z : ℤ) (d : ℕ) :
    |(z : ℝ) / d - (if sgn z = true then -((TaylorModel.ratMag M.c z.natAbs d : ℕ) : ℝ) else ((TaylorModel.ratMag M.c z.natAbs d : ℕ) : ℝ)) / 2 ^ M.c.S| ≤
      ((1 : ℕ) : ℝ) / 2 ^ M.c.S := by
  have h := M.ratMag_err (sgn z, z.natAbs, d)
  have e : qval (sgn z, z.natAbs, d) = (z : ℝ) / d := by
    rw [qval]
    have := sgn_abs z
    split_ifs at this ⊢ <;> rw [← this] <;> ring
  rwa [e] at h

theorem cstQ_enc (z : ℤ) (d : ℕ) : M.Enc (TaylorModel.cstQ M.c z d) (fun _ => (z : ℝ) / d) :=
  fun ok => M.constTM_sound _ _ _ _ (ratZ_err z d) ok

theorem Enc.ratQ (hA : M.Enc A f) (z : ℤ) (d : ℕ) : M.Enc (TaylorModel.ratQ M.c z d A) (fun x => (z : ℝ) / d * f x) :=
  (hA.smul _ _ _ _ (ratZ_err z d)).rf

theorem Enc.natM (hA : M.Enc A f) (n : ℕ) : M.Enc (TaylorModel.natM M.c n A) (fun x => n * f x) := by
  refine (hA.smul _ _ _ _ ?_).rf
  have := M.const_exact n
  exact this

theorem Enc.one : M.Enc (TaylorModel.constTM M.c false M.c.twoS 0) (fun _ => 1) := fun ok => M.constTM_sound _ _ _ _ M.one_exact ok

theorem Enc.negOne : M.Enc (TaylorModel.constTM M.c true M.c.twoS 0) (fun _ => -1) := by
  refine fun ok => M.constTM_sound _ _ _ _ ?_ ok
  rw [if_pos rfl, M.hS]
  push_cast
  rw [neg_div, div_self (by positivity), sub_self, abs_zero]
  positivity

theorem Enc.hornR (hG : M.Enc G g) (sh : ℕ) :
    ∀ l : List ℤ, M.Enc (TaylorModel.hornR M.c sh G l) (fun x => polyZ l (g x) / 2 ^ (M.c.S + sh))
  | [] => Enc.zero.congr fun x _ => by simp
  | a :: l => by
    show M.Enc (withTM (TaylorModel.hornR M.c sh G l) (fun r =>
      TaylorModel.rf M.c (TaylorModel.addC M.c (sgn a) (Nat.shiftRight (Int.natAbs a) sh) 1 (TaylorModel.mul M.c r G)))) _
    rw [withTM_apply]
    refine ((((Enc.hornR hG sh l).mul hG).addC (sgn a) (Nat.shiftRight a.natAbs sh) 1 (a / 2 ^ (M.c.S + sh)) ?_).rf).congr fun x _ => ?_
    · have e : ((Nat.shiftRight a.natAbs sh : ℕ) : ℕ) = a.natAbs / 2 ^ sh := Nat.shiftRight_eq_div_pow _ _
      rw [e]
      have p1 : (0 : ℝ) < 2 ^ sh := by positivity
      have p2 : (0 : ℝ) < 2 ^ M.c.S := by positivity
      have h1 : ((a.natAbs / 2 ^ sh : ℕ) : ℝ) ≤ (a.natAbs : ℝ) / 2 ^ sh := by
        have := @Nat.cast_div_le ℝ _ _ _ a.natAbs (2 ^ sh)
        push_cast at this; exact this
      have h2 : (a.natAbs : ℝ) / 2 ^ sh < ((a.natAbs / 2 ^ sh : ℕ) : ℝ) + 1 := by
        rw [div_lt_iff₀ p1]
        have := Nat.lt_mul_div_succ a.natAbs (Nat.two_pow_pos sh)
        rw [mul_comm] at this
        exact_mod_cast this
      have key : |(a.natAbs : ℝ) / 2 ^ sh - ((a.natAbs / 2 ^ sh : ℕ) : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have s := sgn_abs a
      have e2 : (a : ℝ) / 2 ^ (M.c.S + sh) - (if sgn a = true then -((a.natAbs / 2 ^ sh : ℕ) : ℝ) else ((a.natAbs / 2 ^ sh : ℕ) : ℝ)) / 2 ^ M.c.S =
          (if sgn a = true then -1 else 1) * ((a.natAbs : ℝ) / 2 ^ sh - ((a.natAbs / 2 ^ sh : ℕ) : ℝ)) / 2 ^ M.c.S := by
        rw [← s, pow_add]
        split_ifs <;> field_simp <;> ring
      rw [e2, abs_div, abs_mul, abs_of_pos p2]
      have e3 : |(if sgn a = true then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> simp
      rw [e3, one_mul]
      push_cast
      push_cast at key
      exact div_le_div_of_nonneg_right key p2.le
    · rw [polyZ_cons]; ring

theorem Enc.hornE (hG : M.Enc G g) : ∀ l : List ℤ, M.Enc (TaylorModel.hornE M.c G l) (fun x => polyZ l (g x) / 2 ^ M.c.S)
  | [] => Enc.zero.congr fun x _ => by simp
  | a :: l => by
    show M.Enc (withTM (TaylorModel.hornE M.c G l) (fun r => TaylorModel.rf M.c (TaylorModel.addZ M.c a (TaylorModel.mul M.c r G)))) _
    rw [withTM_apply]
    exact ((((Enc.hornE hG l).mul hG).addZ a).rf).congr fun x _ => by rw [polyZ_cons]; ring

end Sem

/-! ## Lists of models -/

theorem mapTM_eq {α R : Type} (f : α → TM) : ∀ (l : List α) (k : List TM → R), mapTM f l k = k (l.map f)
  | [], _ => rfl
  | a :: l, k => by
    show withTM (f a) (fun T => mapTM f l (fun ts => k (T :: ts))) = _
    rw [withTM_apply, mapTM_eq f l]; rfl

theorem mapTMM_eq {α R : Type} (f : α → TM) : ∀ (l : List (List α)) (k : List (List TM) → R),
    mapTMM f l k = k (l.map (fun r => r.map f))
  | [], _ => rfl
  | a :: l, k => by
    show mapTM f a (fun T => mapTMM f l (fun ts => k (T :: ts))) = _
    rw [mapTM_eq, mapTMM_eq f l]; rfl

/-- `stepH` without the continuation. -/
noncomputable def stepP (c : Ctx) (t : TM) : List TM → List TM → List TM
  | [], _ => []
  | a :: l, [] => a :: stepP c t l []
  | a :: l, r :: rs => rf c (add c a (mul c r t)) :: stepP c t l rs

theorem stepH_eq {R : Type} (c : Ctx) (t : TM) : ∀ (l r : List TM) (k : List TM → R), stepH c t l r k = k (stepP c t l r)
  | [], _, _ => rfl
  | a :: l, [], k => by
    show stepH c t l [] (fun ts => k (a :: ts)) = _
    rw [stepH_eq c t l []]; rfl
  | a :: l, r :: rs, k => by
    show withTM (rf c (add c a (mul c r t))) (fun T => stepH c t l rs (fun ts => k (T :: ts))) = _
    rw [withTM_apply, stepH_eq c t l rs]; rfl

/-- `vecH` without the continuation. -/
noncomputable def vecP (c : Ctx) (t : TM) : List (List TM) → List TM
  | [] => []
  | l :: L => stepP c t l (vecP c t L)

theorem vecH_eq {R : Type} (c : Ctx) (t : TM) : ∀ (L : List (List TM)) (k : List TM → R), vecH c t L k = k (vecP c t L)
  | [], _ => rfl
  | l :: L, k => by
    show vecH c t L (fun r => stepH c t l r k) = _
    rw [vecH_eq c t L, stepH_eq]; rfl

/-- `clenGo` without the continuation. -/
noncomputable def clenP (c : Ctx) (X : TM) : List TM → TM × TM
  | [] => (zeroTM, zeroTM)
  | s :: S => (rf c (add c (add c s (add c (mul c X (clenP c X S).1) (mul c X (clenP c X S).1))) (neg c (clenP c X S).2)), (clenP c X S).1)

theorem clenGo_eq {R : Type} (c : Ctx) (X : TM) : ∀ (S : List TM) (k : TM → TM → R),
    clenGo c X S k = k (clenP c X S).1 (clenP c X S).2
  | [], _ => rfl
  | s :: S, k => by
    show clenGo c X S (fun b b1 => withTM (mul c X b) (fun p =>
      withTM (rf c (add c (add c s (add c p p)) (neg c b1))) (fun b2 => k b2 b))) = _
    rw [clenGo_eq c X S]
    simp only [withTM_apply, clenP]

/-! ## The same rules for real numbers -/

/-- Horner's rule for lists of coefficients. -/
noncomputable def stepR (t : ℝ) : List ℝ → List ℝ → List ℝ
  | [], _ => []
  | a :: l, [] => a :: stepR t l []
  | a :: l, r :: rs => (a + r * t) :: stepR t l rs

noncomputable def vecR (t : ℝ) : List (List ℝ) → List ℝ
  | [] => []
  | l :: L => stepR t l (vecR t L)

/-- Clenshaw's rule. -/
noncomputable def clenRP (x : ℝ) : List ℝ → ℝ × ℝ
  | [] => (0, 0)
  | s :: S => (s + 2 * x * (clenRP x S).1 - (clenRP x S).2, (clenRP x S).1)

/-- `Σ_k T_k(x) S_k`, by Clenshaw's rule. -/
noncomputable def clenR (x : ℝ) : List ℝ → ℝ
  | [] => 0
  | s :: S => s + x * (clenRP x S).1 - (clenRP x S).2

theorem clenRP_cos (d : ℝ) : ∀ (S : List ℝ) (ψ : ℝ), ∑ k ∈ Finset.range S.length, S.getD k 0 * Real.cos (k * d + ψ) =
    (clenRP (Real.cos d) S).1 * Real.cos ψ - (clenRP (Real.cos d) S).2 * Real.cos (ψ - d)
  | [], ψ => by simp [clenRP]
  | s :: S, ψ => by
    have ih := clenRP_cos d S (ψ + d)
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul, zero_add]
    have e : ∑ k ∈ Finset.range S.length, S.getD k 0 * Real.cos ((k + 1) * d + ψ) =
        ∑ k ∈ Finset.range S.length, S.getD k 0 * Real.cos (k * d + (ψ + d)) :=
      Finset.sum_congr rfl fun k _ => by rw [show ((k : ℝ) + 1) * d + ψ = k * d + (ψ + d) by ring]
    rw [e, ih, add_sub_cancel_right]
    simp only [clenRP]
    have h1 := Real.cos_add ψ d
    have h2 := Real.cos_sub ψ d
    linear_combination (clenRP (Real.cos d) S).1 * h1 + (clenRP (Real.cos d) S).1 * h2

/-- **Clenshaw's rule** at the cosine of an angle. -/
theorem clenR_cos (d : ℝ) (S : List ℝ) : clenR (Real.cos d) S = ∑ k ∈ Finset.range S.length, S.getD k 0 * Real.cos (k * d) := by
  cases S with
  | nil => simp [clenR]
  | cons s S =>
    have h := clenRP_cos d S d
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]
    have e : ∑ k ∈ Finset.range S.length, S.getD k 0 * Real.cos ((k + 1) * d) =
        ∑ k ∈ Finset.range S.length, S.getD k 0 * Real.cos (k * d + d) :=
      Finset.sum_congr rfl fun k _ => by rw [add_mul, one_mul]
    rw [e, h, sub_self, Real.cos_zero, clenR]
    ring

namespace Sem
variable {X : Type*} {M : Sem X}

/-- Lists of functions with the same rules, evaluated at a point. -/
theorem stepP_enc {t : TM} {τ : X → ℝ} (ht : M.Enc t τ) : ∀ {l r : List TM} {F G : List (X → ℝ)},
    List.Forall₂ M.Enc l F → List.Forall₂ M.Enc r G →
      ∃ H, List.Forall₂ M.Enc (TaylorModel.stepP M.c t l r) H ∧ ∀ x, H.map (fun f => f x) = stepR (τ x) (F.map fun f => f x) (G.map fun f => f x)
  | [], _, _, _, .nil, _ => ⟨[], .nil, fun _ => rfl⟩
  | a :: l, [], f :: F, _, .cons h hs, .nil => by
    obtain ⟨H, h1, h2⟩ := stepP_enc ht hs .nil
    exact ⟨f :: H, .cons h h1, fun x => by simp only [List.map_cons, List.map_nil, stepR, h2 x]⟩
  | a :: l, r :: rs, f :: F, g :: G, .cons h hs, .cons k ks => by
    obtain ⟨H, h1, h2⟩ := stepP_enc ht hs ks
    exact ⟨(fun x => f x + g x * τ x) :: H, .cons (h.add (k.mul ht)).rf h1, fun x => by simp only [List.map_cons, stepR, h2 x]⟩

theorem vecP_enc {t : TM} {τ : X → ℝ} (ht : M.Enc t τ) : ∀ {L : List (List TM)} {F : List (List (X → ℝ))},
    List.Forall₂ (List.Forall₂ M.Enc) L F →
      ∃ H, List.Forall₂ M.Enc (TaylorModel.vecP M.c t L) H ∧ ∀ x, H.map (fun f => f x) = vecR (τ x) (F.map fun l => l.map fun f => f x)
  | [], _, .nil => ⟨[], .nil, fun _ => rfl⟩
  | l :: L, f :: F, .cons h hs => by
    obtain ⟨H, h1, h2⟩ := vecP_enc ht hs
    obtain ⟨H', h3, h4⟩ := stepP_enc ht h h1
    exact ⟨H', h3, fun x => by rw [h4 x, h2 x]; rfl⟩

theorem clenP_enc {t : TM} {τ : X → ℝ} (ht : M.Enc t τ) : ∀ {S : List TM} {F : List (X → ℝ)}, List.Forall₂ M.Enc S F →
    M.Enc (TaylorModel.clenP M.c t S).1 (fun x => (clenRP (τ x) (F.map fun f => f x)).1) ∧
      M.Enc (TaylorModel.clenP M.c t S).2 (fun x => (clenRP (τ x) (F.map fun f => f x)).2)
  | [], _, .nil => ⟨Enc.zero, Enc.zero⟩
  | s :: S, f :: F, .cons h hs => by
    obtain ⟨h1, h2⟩ := clenP_enc ht hs
    refine ⟨(((h.add ((ht.mul h1).add (ht.mul h1))).add h2.neg).rf).congr fun x _ => ?_, h1⟩
    simp only [List.map_cons, clenRP]; ring

theorem clen_enc {t : TM} {τ : X → ℝ} (ht : M.Enc t τ) {S : List TM} {F : List (X → ℝ)} (hS : List.Forall₂ M.Enc S F) :
    M.Enc (TaylorModel.clen M.c t S) (fun x => clenR (τ x) (F.map fun f => f x)) := by
  cases hS with
  | nil => exact Enc.zero
  | @cons s f S F h hs =>
    show M.Enc (clenGo M.c t S (fun b b1 => TaylorModel.rf M.c (TaylorModel.add M.c (TaylorModel.add M.c s (TaylorModel.mul M.c t b))
      (TaylorModel.neg M.c b1)))) _
    rw [clenGo_eq]
    obtain ⟨h1, h2⟩ := clenP_enc ht hs
    exact (((h.add (ht.mul h1)).add h2.neg).rf).congr fun x _ => by simp only [List.map_cons, clenR]; ring

end Sem

end CAP.TaylorModel
