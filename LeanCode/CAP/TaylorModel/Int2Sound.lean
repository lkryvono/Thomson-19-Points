module

public import CAP.TaylorModel.Int2
public import CAP.TaylorModel.ParSound
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# E19, integrals in two variables: soundness of the test with slices

* `fun2 prog x y`: the function of the last expression of a list in the variables `0` (`x`) and `1` (`y`);
  `inner2 prog a b y`: its integral over `x ∈ [a, b]`.
* `measurable_fun2`, `measurable_inner2`: the function is measurable on the plane, and the inner integral is a
  measurable function of the second variable.
* `slice_update`: the step of the outer integral, for a function that is known on a slice up to a radius.
* `int2_append`: a chain of slices is tested in chunks.
* `int2_bounds`: if `int2` accepts, then the inner integral is integrable over the range of the second variable,
  and `|I · den · L · 2^S · 2^m - (Sp - Sn)| ≤ R` for the iterated integral `I` and the three numbers of the result.
-/

@[expose] public section

namespace CAP.TaylorModel

open CAP.Interval (Ex progFun)
open MeasureTheory

variable {N S B W : ℕ}

/-! ## Measurability in both variables -/

/-- The function of an expression is measurable in a point of a measurable space on which its variables depend
measurably. -/
theorem measurable_eval_on {α : Type*} [MeasurableSpace α] {ρ : ℕ → α → ℝ} (hρ : ∀ i, Measurable (ρ i)) :
    ∀ x : Ex, Measurable (fun a => x.eval (fun j => ρ j a)) := by
  intro x
  induction x with
  | var i => exact hρ i
  | nat n => exact measurable_const
  | rat a d => exact measurable_const
  | pi => exact measurable_const
  | fact n => exact measurable_const
  | add a b iha ihb => exact iha.add ihb
  | sub a b iha ihb => exact iha.sub ihb
  | mul a b iha ihb => exact iha.mul ihb
  | div a b iha ihb => exact iha.div ihb
  | pow a n ih => exact ih.pow_const n
  | sqrt a t ih => exact ih.sqrt
  | cos a ih => exact Real.measurable_cos.comp ih
  | sin a ih => exact Real.measurable_sin.comp ih
  | max a b iha ihb => exact iha.max ihb
  | e => exact measurable_const
  | log a n ih => exact Real.measurable_log.comp ih
  | asin a w r ih => exact Real.measurable_arcsin.comp ih
  | expn a ih => exact Real.measurable_exp.comp ih.neg

/-- The values of a list of expressions that use the earlier ones as variables, for values of the variables. -/
noncomputable def progVal : List Ex → ℕ → (ℕ → ℝ) → ℕ → ℝ
  | [], _, v => v
  | t :: l, n, v => progVal l (n + 1) (fun i => if i = n then t.eval v else v i)

/-- The functions of a list of expressions are evaluated point by point. -/
theorem progFun_eq_progVal : ∀ (l : List Ex) (n : ℕ) (ρ : ℕ → ℝ → ℝ) (i : ℕ) (y : ℝ),
    progFun l n ρ i y = progVal l n (fun j => ρ j y) i := by
  intro l
  induction l with
  | nil => intro n ρ i y; rfl
  | cons t l ih =>
    intro n ρ i y
    show progFun l (n + 1) (fun i => if i = n then fun y => t.eval (fun j => ρ j y) else ρ i) i y =
      progVal l (n + 1) (fun i => if i = n then t.eval (fun j => ρ j y) else ρ i y) i
    rw [ih]
    congr 1
    funext j
    by_cases hj : j = n
    · rw [if_pos hj, if_pos hj]
    · rw [if_neg hj, if_neg hj]

theorem measurable_progVal {α : Type*} [MeasurableSpace α] : ∀ (l : List Ex) (n : ℕ) (v : ℕ → α → ℝ),
    (∀ i, Measurable (v i)) → ∀ i, Measurable (fun a => progVal l n (fun j => v j a) i) := by
  intro l
  induction l with
  | nil => intro n v h i; exact h i
  | cons t l ih =>
    intro n v h i
    refine ih (n + 1) (fun i a => if i = n then t.eval (fun j => v j a) else v i a) (fun k => ?_) i
    by_cases hk : k = n
    · simp only [if_pos hk]
      exact measurable_eval_on h t
    · simp only [if_neg hk]
      exact h k

/-- **The function of two variables of a list of expressions**: the variable `0` has the value `x`, the
variable `1` the value `y`. -/
noncomputable def fun2 (prog : List Ex) (x y : ℝ) : ℝ := parFun prog 1 (fun _ => y) x

theorem fun2_eq (prog : List Ex) (x y : ℝ) :
    fun2 prog x y = progVal prog 2 (fun j => Nat.casesOn j x (fun _ => y)) (1 + prog.length) := by
  show progFun prog 2 (parEnv (fun _ => y)) (1 + prog.length) x = _
  rw [progFun_eq_progVal]
  congr 1
  funext j
  cases j <;> rfl

theorem measurable_fun2 (prog : List Ex) : Measurable (fun z : ℝ × ℝ => fun2 prog z.1 z.2) := by
  have h := measurable_progVal prog 2 (fun j (z : ℝ × ℝ) => Nat.casesOn j z.1 (fun _ => z.2))
    (fun j => by cases j <;> [exact measurable_fst; exact measurable_snd]) (1 + prog.length)
  have e : (fun z : ℝ × ℝ => fun2 prog z.1 z.2) =
      fun z : ℝ × ℝ => progVal prog 2 (fun j => Nat.casesOn j z.1 (fun _ => z.2)) (1 + prog.length) := by
    funext z
    exact fun2_eq prog z.1 z.2
  rw [e]
  exact h

/-- **The inner integral**: the integral of `fun2 prog` over the first variable from `a` to `b`, as a function
of the second variable. -/
noncomputable def inner2 (prog : List Ex) (a b y : ℝ) : ℝ := ∫ x in a..b, fun2 prog x y

theorem measurable_inner2 (prog : List Ex) (a b : ℝ) : Measurable (inner2 prog a b) := by
  have hm : Measurable (fun z : ℝ × ℝ => fun2 prog z.2 z.1) := (measurable_fun2 prog).comp measurable_swap
  have key : ∀ u v : ℝ, Measurable (fun y => ∫ x in Set.Ioc u v, fun2 prog x y) := fun u v =>
    (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioc u v))).measurable
  rcases le_total a b with hab | hab
  · have e : inner2 prog a b = fun y => ∫ x in Set.Ioc a b, fun2 prog x y := by
      funext y
      exact intervalIntegral.integral_of_le hab
    rw [e]
    exact key a b
  · have e : inner2 prog a b = fun y => -∫ x in Set.Ioc b a, fun2 prog x y := by
      funext y
      exact intervalIntegral.integral_of_ge hab
    rw [e]
    exact (key b a).neg

/-! ## The slices -/

/-- The end of a chain of cells or of slices that begins at the position `a`. -/
def endPos : List ℕ → ℕ → ℕ
  | [], a => a
  | hi :: l, _ => endPos l hi

theorem intTP_pos (c : Ctx) (p : TPar) (L den : ℕ) (prog : List Ex) (pars : List TM) :
    ∀ (l : List ℕ) (st : Bool × ℕ × ℕ × ℕ × ℕ), (intTP c p L den prog pars l st).2.1 = endPos l st.2.1 := by
  intro l
  induction l with
  | nil => intro st; rfl
  | cons hi l ih =>
    intro st
    rw [intTP_cons, ih]
    rfl

theorem slice_centre (cur hi off sh : ℕ) :
    (if Nat.blt (cur + hi) (2 * off) = true
      then -((((cur + hi - 2 * off) + (2 * off - (cur + hi))) <<< sh : ℕ) : ℝ)
      else ((((cur + hi - 2 * off) + (2 * off - (cur + hi))) <<< sh : ℕ) : ℝ)) =
      (((cur : ℝ) + hi) - 2 * off) * 2 ^ sh := by
  by_cases h : cur + hi < 2 * off
  · have hb : Nat.blt (cur + hi) (2 * off) = true := by
      rw [Nat.blt_eq]
      exact h
    have e1 : cur + hi - 2 * off = 0 := by omega
    rw [if_pos hb, Nat.shiftLeft_eq, e1, Nat.zero_add]
    push_cast [Nat.cast_sub h.le]
    ring
  · have hb : ¬ (Nat.blt (cur + hi) (2 * off) = true) := by
      rw [Nat.blt_eq]
      exact h
    have e1 : 2 * off - (cur + hi) = 0 := by omega
    rw [if_neg hb, Nat.shiftLeft_eq, e1, Nat.add_zero]
    push_cast [Nat.cast_sub (not_lt.mp h)]
    ring

/-- The model of a slice encloses every value of the second variable in the slice. -/
theorem sliceTM_sound (hg : Good N S B W) {off sh m cur hi : ℕ} (hS : S = m + 1 + sh) (hch : cur ≤ hi) {y : ℝ}
    (hy1 : ((cur : ℝ) - off) / 2 ^ m ≤ y) (hy2 : y ≤ ((hi : ℝ) - off) / 2 ^ m) (i : ℕ) :
    (nthT [sliceTM (mkCtx N S B W) off sh cur hi] i).ok = true →
      Encl (mkCtx N S B W) (nthT [sliceTM (mkCtx N S B W) off sh cur hi] i) (fun _ => (fun _ : ℕ => y) i) := by
  cases i with
  | zero =>
    intro hok
    have hok' : (constTM (mkCtx N S B W) (Nat.blt (cur + hi) (2 * off))
        (((cur + hi - 2 * off) + (2 * off - (cur + hi))) <<< sh) ((hi - cur) <<< sh)).ok = true := hok
    show Encl (mkCtx N S B W) (constTM (mkCtx N S B W) (Nat.blt (cur + hi) (2 * off))
        (((cur + hi - 2 * off) + (2 * off - (cur + hi))) <<< sh) ((hi - cur) <<< sh)) (fun _ => y)
    refine constTM_sound hg _ _ _ y ?_ hok'
    have h2m : (0 : ℝ) < 2 ^ m := by positivity
    have h2s : (0 : ℝ) < 2 ^ sh := by positivity
    have eS : (2 : ℝ) ^ S = 2 ^ m * 2 * 2 ^ sh := by
      rw [hS]
      ring
    rw [slice_centre, Nat.shiftLeft_eq, eS]
    push_cast [Nat.cast_sub hch]
    have e1 : ((cur : ℝ) + hi - 2 * off) * 2 ^ sh / (2 ^ m * 2 * 2 ^ sh) =
        (((cur : ℝ) - off) / 2 ^ m + ((hi : ℝ) - off) / 2 ^ m) / 2 := by
      field_simp
      ring
    have e2 : ((hi : ℝ) - cur) * 2 ^ sh / (2 ^ m * 2 * 2 ^ sh) =
        (((hi : ℝ) - off) / 2 ^ m - ((cur : ℝ) - off) / 2 ^ m) / 2 := by
      field_simp
      ring
    rw [e1, e2, abs_le]
    constructor <;> linarith
  | succ j =>
    intro hok
    exact absurd hok Bool.false_ne_true

/-- **The step of the outer integral.** A measurable function `F` with `|F y · K - c| ≤ r` on the slice `[v, w]`
adds `(w - v) D c` to the sum and `(w - v) D r` to the radius of a bound for `(∫ F) · K · D`. -/
theorem slice_update {F : ℝ → ℝ} (hF : Measurable F) {K D u v w c r A Rr : ℝ} (hK : 0 < K) (hD : 0 < D)
    (hvw : v ≤ w) (hb : ∀ y ∈ Set.Icc v w, |F y * K - c| ≤ r)
    (hI : IntervalIntegrable F volume u v) (hB : |(∫ y in u..v, F y) * (K * D) - A| ≤ Rr) :
    IntervalIntegrable F volume u w ∧
      |(∫ y in u..w, F y) * (K * D) - (A + (w - v) * D * c)| ≤ Rr + (w - v) * D * r := by
  have hbd : ∀ y ∈ Set.Icc v w, |F y| ≤ (|c| + r) / K := by
    intro y hy
    have h1 := hb y hy
    have h2 : |F y * K| ≤ |c| + r := by
      calc |F y * K| = |(F y * K - c) + c| := by rw [sub_add_cancel]
        _ ≤ |F y * K - c| + |c| := abs_add_le _ _
        _ ≤ |c| + r := by linarith
    rw [abs_mul, abs_of_pos hK] at h2
    rw [le_div_iff₀ hK]
    exact h2
  have hc : IntervalIntegrable F volume v w := intervalIntegrable_of_bounded hvw hF hbd
  refine ⟨hI.trans hc, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hI hc]
  have hs : |(∫ y in v..w, F y) * K - (w - v) * c| ≤ (w - v) * r := by
    have e : (∫ y in v..w, F y) * K - (w - v) * c = ∫ y in v..w, (F y * K - c) := by
      rw [intervalIntegral.integral_sub (hc.mul_const K) intervalIntegrable_const,
        intervalIntegral.integral_mul_const, intervalIntegral.integral_const, smul_eq_mul]
    rw [e]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := v) (b := w)
      (f := fun y => F y * K - c) (C := r) (fun y hy => by
        rw [Set.uIoc_of_le hvw] at hy
        rw [Real.norm_eq_abs]
        exact hb y ⟨hy.1.le, hy.2⟩)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hvw)] at h
    linarith [h]
  have hsplit : ((∫ y in u..v, F y) + ∫ y in v..w, F y) * (K * D) - (A + (w - v) * D * c)
      = ((∫ y in u..v, F y) * (K * D) - A) + D * ((∫ y in v..w, F y) * K - (w - v) * c) := by ring
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add hB ?_)
  rw [abs_mul, abs_of_pos hD]
  calc D * |(∫ y in v..w, F y) * K - (w - v) * c| ≤ D * ((w - v) * r) := mul_le_mul_of_nonneg_left hs hD.le
    _ = (w - v) * D * r := by ring

/-- The invariant of the outer chain: the state bounds the integral of `F` from the position `lo`. -/
def Int2OK (S L den m off : ℕ) (F : ℝ → ℝ) (lo : ℕ) (st : Bool × ℕ × ℕ × ℕ × ℕ) : Prop :=
  st.1 = true → IntervalIntegrable F volume (((lo : ℝ) - off) / 2 ^ m) (((st.2.1 : ℝ) - off) / 2 ^ m) ∧
    |(∫ y in (((lo : ℝ) - off) / 2 ^ m)..(((st.2.1 : ℝ) - off) / 2 ^ m), F y) * ((den : ℝ) * L * 2 ^ S * 2 ^ m)
        - ((st.2.2.1 : ℝ) - (st.2.2.2.1 : ℝ))| ≤ (st.2.2.2.2 : ℝ)

theorem int2_nil (c : Ctx) (p : TPar) (L den : ℕ) (prog : List Ex) (xlo : ℕ) (xends : List ℕ) (off sh : ℕ)
    (st : Bool × ℕ × ℕ × ℕ × ℕ) : int2 c p L den prog xlo xends off sh [] st = st := rfl

theorem int2_cons (c : Ctx) (p : TPar) (L den : ℕ) (prog : List Ex) (xlo : ℕ) (xends : List ℕ) (off sh : ℕ)
    (hi : ℕ) (l : List ℕ) (st : Bool × ℕ × ℕ × ℕ × ℕ) :
    int2 c p L den prog xlo xends off sh (hi :: l) st =
      int2 c p L den prog xlo xends off sh l (int2Step c p L den prog xlo xends off sh hi st) := rfl

/-- The test of a chain of slices is the test of its second part from the state that the first part reaches:
a long chain is tested in chunks, each in a theorem of its own. -/
theorem int2_append (c : Ctx) (p : TPar) (L den : ℕ) (prog : List Ex) (xlo : ℕ) (xends : List ℕ) (off sh : ℕ) :
    ∀ (l₁ l₂ : List ℕ) (st : Bool × ℕ × ℕ × ℕ × ℕ),
      int2 c p L den prog xlo xends off sh (l₁ ++ l₂) st =
        int2 c p L den prog xlo xends off sh l₂ (int2 c p L den prog xlo xends off sh l₁ st) := by
  intro l₁
  induction l₁ with
  | nil => intro l₂ st; rfl
  | cons hi l₁ ih =>
    intro l₂ st
    rw [List.cons_append, int2_cons, int2_cons, ih]

theorem int2_pos (c : Ctx) (p : TPar) (L den : ℕ) (prog : List Ex) (xlo : ℕ) (xends : List ℕ) (off sh : ℕ) :
    ∀ (l : List ℕ) (st : Bool × ℕ × ℕ × ℕ × ℕ),
      (int2 c p L den prog xlo xends off sh l st).2.1 = endPos l st.2.1 := by
  intro l
  induction l with
  | nil => intro st; rfl
  | cons hi l ih =>
    intro st
    rw [int2_cons, ih]
    rfl

theorem int2Step_sound (hg : Good N S B W) (hN : 1 ≤ N) {p : TPar}
    (hπ : |Real.pi - (p.piM : ℝ) / 2 ^ S| ≤ (p.piD : ℝ) / 2 ^ S) {L den : ℕ} (hL : 0 < L) (hden : 0 < den)
    {prog : List Ex} {xlo : ℕ} {xends : List ℕ} {off sh m : ℕ} (hS : S = m + 1 + sh) {hi lo : ℕ}
    {st : Bool × ℕ × ℕ × ℕ × ℕ}
    (hst : Int2OK S L den m off (inner2 prog ((xlo : ℝ) / den) ((endPos xends xlo : ℕ) / den)) lo st) :
    Int2OK S L den m off (inner2 prog ((xlo : ℝ) / den) ((endPos xends xlo : ℕ) / den)) lo
      (int2Step (mkCtx N S B W) p L den prog xlo xends off sh hi st) := by
  unfold Int2OK at hst ⊢
  intro hok
  have hok' : (st.1 && Nat.blt st.2.1 hi &&
      (intTP (mkCtx N S B W) p L den prog [sliceTM (mkCtx N S B W) off sh st.2.1 hi] xends
        (true, xlo, 0, 0, 0)).1) = true := hok
  simp only [Bool.and_eq_true, Nat.blt_eq] at hok'
  obtain ⟨⟨h1, h2⟩, h3⟩ := hok'
  obtain ⟨hI, hB⟩ := hst h1
  have hb : ∀ y ∈ Set.Icc (((st.2.1 : ℝ) - off) / 2 ^ m) (((hi : ℝ) - off) / 2 ^ m),
      |inner2 prog ((xlo : ℝ) / den) ((endPos xends xlo : ℕ) / den) y * ((den : ℝ) * L * 2 ^ S)
        - ((((intTP (mkCtx N S B W) p L den prog [sliceTM (mkCtx N S B W) off sh st.2.1 hi] xends
              (true, xlo, 0, 0, 0)).2.2.1 : ℕ) : ℝ)
          - (((intTP (mkCtx N S B W) p L den prog [sliceTM (mkCtx N S B W) off sh st.2.1 hi] xends
              (true, xlo, 0, 0, 0)).2.2.2.1 : ℕ) : ℝ))|
      ≤ (((intTP (mkCtx N S B W) p L den prog [sliceTM (mkCtx N S B W) off sh st.2.1 hi] xends
              (true, xlo, 0, 0, 0)).2.2.2.2 : ℕ) : ℝ) := by
    intro y hy
    have h := (intTP_bounds hg hN hπ hL hden (θ := fun _ => y)
      (sliceTM_sound hg hS h2.le hy.1 hy.2) (lo := xlo) (l := xends) h3).2
    rw [intTP_pos] at h
    exact h
  have hF := measurable_inner2 prog ((xlo : ℝ) / den) ((endPos xends xlo : ℕ) / den)
  have hdR : (0 : ℝ) < den := by exact_mod_cast hden
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hK : (0 : ℝ) < (den : ℝ) * L * 2 ^ S := by positivity
  have hD : (0 : ℝ) < 2 ^ m := by positivity
  have hlt : (st.2.1 : ℝ) ≤ hi := by exact_mod_cast h2.le
  have hvw : ((st.2.1 : ℝ) - off) / 2 ^ m ≤ ((hi : ℝ) - off) / 2 ^ m :=
    div_le_div_of_nonneg_right (by linarith) hD.le
  obtain ⟨hI2, hB2⟩ := slice_update hF hK hD hvw hb hI hB
  refine ⟨hI2, ?_⟩
  have ew : (((hi : ℝ) - off) / 2 ^ m - ((st.2.1 : ℝ) - off) / 2 ^ m) * 2 ^ m = (hi : ℝ) - st.2.1 := by
    field_simp
    ring
  have hsub : ((hi - st.2.1 : ℕ) : ℝ) = (hi : ℝ) - st.2.1 := Nat.cast_sub h2.le
  rw [ew] at hB2
  show |(∫ y in (((lo : ℝ) - off) / 2 ^ m)..(((hi : ℝ) - off) / 2 ^ m),
        inner2 prog ((xlo : ℝ) / den) ((endPos xends xlo : ℕ) / den) y) * ((den : ℝ) * L * 2 ^ S * 2 ^ m)
      - (((st.2.2.1 + (hi - st.2.1) * (intTP (mkCtx N S B W) p L den prog [sliceTM (mkCtx N S B W) off sh st.2.1 hi] xends
    (true, xlo, 0, 0, 0)).2.2.1 : ℕ) : ℝ)
        - ((st.2.2.2.1 + (hi - st.2.1) * (intTP (mkCtx N S B W) p L den prog [sliceTM (mkCtx N S B W) off sh st.2.1 hi] xends
    (true, xlo, 0, 0, 0)).2.2.2.1 : ℕ) : ℝ))|
    ≤ ((st.2.2.2.2 + (hi - st.2.1) * (intTP (mkCtx N S B W) p L den prog [sliceTM (mkCtx N S B W) off sh st.2.1 hi] xends
    (true, xlo, 0, 0, 0)).2.2.2.2 : ℕ) : ℝ)
  generalize (intTP (mkCtx N S B W) p L den prog [sliceTM (mkCtx N S B W) off sh st.2.1 hi] xends
    (true, xlo, 0, 0, 0)).2.2.1 = P at hB2 ⊢
  generalize (intTP (mkCtx N S B W) p L den prog [sliceTM (mkCtx N S B W) off sh st.2.1 hi] xends
    (true, xlo, 0, 0, 0)).2.2.2.1 = Q at hB2 ⊢
  generalize (intTP (mkCtx N S B W) p L den prog [sliceTM (mkCtx N S B W) off sh st.2.1 hi] xends
    (true, xlo, 0, 0, 0)).2.2.2.2 = R at hB2 ⊢
  push_cast
  rw [hsub]
  have e : ((st.2.2.1 : ℝ) + ((hi : ℝ) - st.2.1) * P - ((st.2.2.2.1 : ℝ) + ((hi : ℝ) - st.2.1) * Q)) =
      ((st.2.2.1 : ℝ) - st.2.2.2.1) + ((hi : ℝ) - st.2.1) * ((P : ℝ) - Q) := by ring
  rw [e]
  exact hB2

theorem int2_sound (hg : Good N S B W) (hN : 1 ≤ N) {p : TPar}
    (hπ : |Real.pi - (p.piM : ℝ) / 2 ^ S| ≤ (p.piD : ℝ) / 2 ^ S) {L den : ℕ} (hL : 0 < L) (hden : 0 < den)
    {prog : List Ex} {xlo : ℕ} {xends : List ℕ} {off sh m : ℕ} (hS : S = m + 1 + sh) {lo : ℕ} :
    ∀ (l : List ℕ) (st : Bool × ℕ × ℕ × ℕ × ℕ),
      Int2OK S L den m off (inner2 prog ((xlo : ℝ) / den) ((endPos xends xlo : ℕ) / den)) lo st →
      Int2OK S L den m off (inner2 prog ((xlo : ℝ) / den) ((endPos xends xlo : ℕ) / den)) lo
        (int2 (mkCtx N S B W) p L den prog xlo xends off sh l st) := by
  intro l
  induction l with
  | nil => intro st h; exact h
  | cons x l ih =>
    intro st h
    rw [int2_cons]
    exact ih _ (int2Step_sound hg hN hπ hL hden hS h)

/-- **The iterated integral of an expression in two variables.** If `int2` accepts the slices `l` of the second
variable from the position `lo`, with the cells `xends` of the first variable from the position `xlo`, then the
inner integral is integrable over the range of the second variable, and the three numbers of the result bound the
iterated integral `I`: `|I · den · L · 2^S · 2^m - (Sp - Sn)| ≤ R`. -/
theorem int2_bounds (hg : Good N S B W) (hN : 1 ≤ N) {p : TPar}
    (hπ : |Real.pi - (p.piM : ℝ) / 2 ^ S| ≤ (p.piD : ℝ) / 2 ^ S) {L den : ℕ} (hL : 0 < L) (hden : 0 < den)
    {prog : List Ex} {xlo : ℕ} {xends : List ℕ} {off sh m : ℕ} (hS : S = m + 1 + sh) {lo : ℕ} {l : List ℕ}
    (h : (int2 (mkCtx N S B W) p L den prog xlo xends off sh l (true, lo, 0, 0, 0)).1 = true) :
    IntervalIntegrable (inner2 prog ((xlo : ℝ) / den) ((endPos xends xlo : ℕ) / den)) volume
        (((lo : ℝ) - off) / 2 ^ m) (((endPos l lo : ℕ) - off) / 2 ^ m) ∧
      |(∫ y in (((lo : ℝ) - off) / 2 ^ m)..(((endPos l lo : ℕ) - off) / 2 ^ m),
            ∫ x in ((xlo : ℝ) / den)..((endPos xends xlo : ℕ) / den), fun2 prog x y)
          * ((den : ℝ) * L * 2 ^ S * 2 ^ m)
        - (((int2 (mkCtx N S B W) p L den prog xlo xends off sh l (true, lo, 0, 0, 0)).2.2.1 : ℝ)
          - ((int2 (mkCtx N S B W) p L den prog xlo xends off sh l (true, lo, 0, 0, 0)).2.2.2.1 : ℝ))|
      ≤ ((int2 (mkCtx N S B W) p L den prog xlo xends off sh l (true, lo, 0, 0, 0)).2.2.2.2 : ℝ) := by
  have h0 : Int2OK S L den m off (inner2 prog ((xlo : ℝ) / den) ((endPos xends xlo : ℕ) / den)) lo
      (true, lo, 0, 0, 0) := by
    unfold Int2OK
    intro _
    refine ⟨IntervalIntegrable.refl, ?_⟩
    show |(∫ y in (((lo : ℝ) - off) / 2 ^ m)..(((lo : ℝ) - off) / 2 ^ m),
        inner2 prog ((xlo : ℝ) / den) ((endPos xends xlo : ℕ) / den) y) * ((den : ℝ) * L * 2 ^ S * 2 ^ m)
      - (((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ))| ≤ ((0 : ℕ) : ℝ)
    rw [intervalIntegral.integral_same]
    simp
  have h1 := int2_sound hg hN hπ hL hden hS l _ h0 h
  rw [int2_pos] at h1
  exact h1

end CAP.TaylorModel
