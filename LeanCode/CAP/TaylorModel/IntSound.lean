module

public import CAP.TaylorModel.ProgSound
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# E19, integrals by Taylor models: soundness of the integral over a chain of cells

* `measurable_lastFun`: the function of a list of expressions is measurable. With the bound that a model gives,
  it is integrable on the cell; no derivative enters.
* `integral_evalZ`, `intGo_sound`, `integral_poly`: the integral of the polynomial of a model over `[-1, 1]` is
  `2 (P - Q) / (L 2^S)` for the numbers `P`, `Q` of `integTM`.
* `integral_encl`: the integral of a function with a model differs from this number by at most twice the error.
* `intT_bounds`: if `intT` accepts a chain of cells from the position `lo`, then `lastFun prog` is integrable
  from `lo / den` to the end `hi / den` of the chain, and `|I · den · L · 2^S - (Sp - Sn)| ≤ R` for its integral
  `I` and the three numbers of the result.
-/

@[expose] public section

namespace CAP.TaylorModel

open CAP.Interval (Ex progFun lastFun)
open MeasureTheory

variable {N S B W : ℕ}

/-! ## Measurability -/

/-- The function of an expression is measurable. -/
theorem _root_.CAP.Interval.Ex.measurable_eval {ρ : ℕ → ℝ → ℝ} (hρ : ∀ i, Measurable (ρ i)) :
    ∀ x : Ex, Measurable (fun y => x.eval (fun j => ρ j y)) := by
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

theorem measurable_progFun : ∀ (l : List Ex) (n : ℕ) (ρ : ℕ → ℝ → ℝ), (∀ i, Measurable (ρ i)) →
    ∀ i, Measurable (progFun l n ρ i) := by
  intro l
  induction l with
  | nil => intro n ρ h i; exact h i
  | cons t l ih =>
    intro n ρ h i
    refine ih (n + 1) (fun i => if i = n then fun y => t.eval (fun j => ρ j y) else ρ i) (fun k => ?_) i
    by_cases hk : k = n
    · rw [if_pos hk]
      exact Ex.measurable_eval h t
    · rw [if_neg hk]
      exact h k

/-- The function of a list of expressions is measurable. -/
theorem measurable_lastFun (prog : List Ex) : Measurable (lastFun prog) :=
  measurable_progFun prog 1 (fun _ y => y) (fun _ => measurable_id) prog.length

/-- A measurable function that is bounded on an interval is integrable there. -/
theorem intervalIntegrable_of_bounded {g : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b) (hm : Measurable g)
    (hb : ∀ x ∈ Set.Icc a b, |g x| ≤ M) : IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine Measure.integrableOn_of_bounded (M := M) measure_Ioc_lt_top.ne hm.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun x hx => ?_)
  rw [Real.norm_eq_abs]
  exact hb x ⟨hx.1.le, hx.2⟩

/-! ## The integral of a polynomial over `[-1, 1]` -/

theorem integral_mono_even {k : ℕ} (h : k % 2 = 0) : ∫ t in (-1 : ℝ)..1, t ^ k = 2 / ((k : ℝ) + 1) := by
  have e : (-1 : ℝ) ^ (k + 1) = -1 := by
    rw [pow_succ, Even.neg_one_pow (Nat.even_iff.mpr h), one_mul]
  rw [integral_pow, e, one_pow]
  ring

theorem integral_mono_odd {k : ℕ} (h : k % 2 = 1) : ∫ t in (-1 : ℝ)..1, t ^ k = 0 := by
  have e : (-1 : ℝ) ^ (k + 1) = 1 := by
    rw [pow_succ, Odd.neg_one_pow (Nat.odd_iff.mpr h)]
    norm_num
  rw [integral_pow, e, one_pow, sub_self, zero_div]

/-- The sum of the coefficients of a list times the integrals of the monomials `t^k, t^(k+1), …`. -/
noncomputable def wsum : List ℤ → ℕ → ℝ
  | [], _ => 0
  | c :: cs, k => (c : ℝ) * (∫ t in (-1 : ℝ)..1, t ^ k) + wsum cs (k + 1)

theorem wsum_cons (c : ℤ) (cs : List ℤ) (k : ℕ) :
    wsum (c :: cs) k = (c : ℝ) * (∫ t in (-1 : ℝ)..1, t ^ k) + wsum cs (k + 1) := rfl

theorem continuous_evalZ : ∀ cs : List ℤ, Continuous (evalZ cs)
  | [] => by
    have e : evalZ [] = fun _ => (0 : ℝ) := by
      funext t
      rfl
    rw [e]
    exact continuous_const
  | c :: cs => by
    have e : evalZ (c :: cs) = fun t => (c : ℝ) + t * evalZ cs t := by
      funext t
      rfl
    rw [e]
    exact continuous_const.add (continuous_id.mul (continuous_evalZ cs))

theorem integral_evalZ : ∀ (cs : List ℤ) (k : ℕ), ∫ t in (-1 : ℝ)..1, t ^ k * evalZ cs t = wsum cs k
  | [], k => by
    have e : (fun t : ℝ => t ^ k * evalZ [] t) = fun _ => (0 : ℝ) := by
      funext t
      show t ^ k * 0 = 0
      ring
    rw [e]
    simp [wsum]
  | c :: cs, k => by
    have e : (fun t : ℝ => t ^ k * evalZ (c :: cs) t)
        = fun t => (c : ℝ) * t ^ k + t ^ (k + 1) * evalZ cs t := by
      funext t
      show t ^ k * ((c : ℝ) + t * evalZ cs t) = _
      ring
    have h1 : IntervalIntegrable (fun t : ℝ => (c : ℝ) * t ^ k) volume (-1) 1 :=
      (continuous_const.mul (continuous_pow k)).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun t : ℝ => t ^ (k + 1) * evalZ cs t) volume (-1) 1 :=
      ((continuous_pow (k + 1)).mul (continuous_evalZ cs)).intervalIntegrable _ _
    rw [e, intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul, integral_evalZ cs (k + 1),
      wsum_cons]

theorem intGo_zero (W mW L H X k : ℕ) : intGo W mW L H 0 X k = (true, 0, 0) := rfl

theorem intGo_succ (W mW L H n X k : ℕ) : intGo W mW L H (n + 1) X k =
    ((intGo W mW L H n (X >>> W) (k + 1)).1 && (Nat.beq (k % 2) 1 || Nat.beq (intW L k * (k + 1)) L),
      (X &&& mW) * intW L k + (intGo W mW L H n (X >>> W) (k + 1)).2.1,
      H * intW L k + (intGo W mW L H n (X >>> W) (k + 1)).2.2) := rfl

/-- The weight of a coefficient is the integral of its monomial, up to the factor `2 / L`. -/
theorem intW_weight {L k : ℕ} (hL : 0 < L)
    (h : (Nat.beq (k % 2) 1 || Nat.beq (intW L k * (k + 1)) L) = true) :
    (intW L k : ℝ) * 2 / L = ∫ t in (-1 : ℝ)..1, t ^ k := by
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
  · have hne : Nat.beq (k % 2) 1 = false := by
      rw [h0]
      rfl
    rw [hne, Bool.false_or] at h
    have hw : intW L k * (k + 1) = L := Nat.eq_of_beq_eq_true h
    have hLe : (L : ℝ) = (intW L k : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast hw.symm
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [integral_mono_even h0, eq_div_iff hk.ne', div_mul_eq_mul_div, div_eq_iff hLR.ne', hLe]
    ring
  · have hw : intW L k = 0 := by
      show cond (Nat.beq (k % 2) 0) (L / (k + 1)) 0 = 0
      rw [h1]
      rfl
    rw [hw, integral_mono_odd h1]
    simp

/-- **The numbers of `intGo`** are the sum of the coefficients times the integrals of the monomials. -/
theorem intGo_sound {W L H : ℕ} (hL : 0 < L) : ∀ (n X k : ℕ), (intGo W (2 ^ W - 1) L H n X k).1 = true →
    (((intGo W (2 ^ W - 1) L H n X k).2.1 : ℝ) - ((intGo W (2 ^ W - 1) L H n X k).2.2 : ℝ)) * 2 / L
      = wsum ((digitsN W n X).map (fun (d : ℕ) => (d : ℤ) - (H : ℤ))) k := by
  intro n
  induction n with
  | zero =>
    intro X k _
    rw [intGo_zero]
    simp [digitsN, wsum]
  | succ n ih =>
    intro X k hok
    rw [intGo_succ] at hok ⊢
    rw [Bool.and_eq_true] at hok
    have hI := ih (X >>> W) (k + 1) hok.1
    have hw := intW_weight hL hok.2
    rw [Nat.shiftRight_eq_div_pow] at hI ⊢
    rw [digitsN_succ, List.map_cons, wsum_cons, ← hI, ← hw, Nat.and_two_pow_sub_one_eq_mod]
    generalize X % 2 ^ W = d
    generalize (intGo W (2 ^ W - 1) L H n (X / 2 ^ W) (k + 1)).2.1 = P'
    generalize (intGo W (2 ^ W - 1) L H n (X / 2 ^ W) (k + 1)).2.2 = Q'
    push_cast
    ring

/-- **The integral of the polynomial of a model.** -/
theorem integral_poly {L : ℕ} (hL : 0 < L) (T : TM) (hok : (integTM (mkCtx N S B W) L T).1 = true) :
    ∫ t in (-1 : ℝ)..1, poly (mkCtx N S B W) T t
      = (((integTM (mkCtx N S B W) L T).2.1 : ℝ) - ((integTM (mkCtx N S B W) L T).2.2 : ℝ)) * 2 / L / 2 ^ S := by
  have eI : integTM (mkCtx N S B W) L T = intGo W (2 ^ W - 1) L (2 ^ (W - 1)) (N + 1)
      ((T.v + (mkCtx N S B W).hb) % 2 ^ (W * (2 * N + 1))) 0 := by
    show intGo W (2 ^ W - 1) L (2 ^ (W - 1)) (N + 1)
      ((T.v + (mkCtx N S B W).hb) &&& (2 ^ (W * (2 * N + 1)) - 1)) 0 = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
  rw [eI] at hok ⊢
  have h := intGo_sound (W := W) (H := 2 ^ (W - 1)) hL (N + 1)
    ((T.v + (mkCtx N S B W).hb) % 2 ^ (W * (2 * N + 1))) 0 hok
  have ed : (digitsN W (N + 1) ((T.v + (mkCtx N S B W).hb) % 2 ^ (W * (2 * N + 1)))).map
      (fun (d : ℕ) => (d : ℤ) - ((2 ^ (W - 1) : ℕ) : ℤ)) = decode (mkCtx N S B W) T.v := by
    show _ = (digitsN W (N + 1) ((T.v + (mkCtx N S B W).hb) % 2 ^ (W * (2 * N + 1)))).map
      (fun (d : ℕ) => (d : ℤ) - 2 ^ (W - 1))
    apply List.map_congr_left
    intro d _
    push_cast
    rfl
  rw [ed] at h
  have e : (fun t : ℝ => poly (mkCtx N S B W) T t)
      = fun t => t ^ 0 * evalZ (decode (mkCtx N S B W) T.v) t / 2 ^ S := by
    funext t
    show evalZ (decode (mkCtx N S B W) T.v) t / 2 ^ S = _
    rw [pow_zero, one_mul]
  rw [e, intervalIntegral.integral_div, integral_evalZ, h]

/-- **The integral of a function with a model over `[-1, 1]`.** -/
theorem integral_encl (hg : Good N S B W) {L : ℕ} (hL : 0 < L) {T : TM} {f : ℝ → ℝ}
    (hT : Encl (mkCtx N S B W) T f) (hm : Measurable f) (hok : (integTM (mkCtx N S B W) L T).1 = true) :
    IntervalIntegrable f volume (-1) 1 ∧
      |(∫ t in (-1 : ℝ)..1, f t)
          - (((integTM (mkCtx N S B W) L T).2.1 : ℝ) - ((integTM (mkCtx N S B W) L T).2.2 : ℝ)) * 2 / L / 2 ^ S|
        ≤ 2 * ((T.e : ℝ) / 2 ^ S) := by
  have hexp := hT.export hg
  have hpc : Continuous (fun t => poly (mkCtx N S B W) T t) := by
    show Continuous (fun t => evalZ (decode (mkCtx N S B W) T.v) t / 2 ^ (mkCtx N S B W).S)
    exact (continuous_evalZ _).div_const _
  have hbd : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |f t| ≤ (range T : ℝ) / 2 ^ S := range_sound hT
  have hf : IntervalIntegrable f volume (-1) 1 := intervalIntegrable_of_bounded (by norm_num) hm hbd
  have hp : IntervalIntegrable (fun t => poly (mkCtx N S B W) T t) volume (-1) 1 := hpc.intervalIntegrable _ _
  refine ⟨hf, ?_⟩
  rw [← integral_poly hL T hok, ← intervalIntegral.integral_sub hf hp]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -1) (b := 1)
    (C := err (mkCtx N S B W) T) (f := fun t => f t - poly (mkCtx N S B W) T t) (fun t ht => by
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      rw [Real.norm_eq_abs]
      exact hexp t ⟨ht.1.le, ht.2⟩)
  have e : |(1 : ℝ) - -1| = 2 := by norm_num
  have e2 : err (mkCtx N S B W) T = (T.e : ℝ) / 2 ^ S := rfl
  rw [Real.norm_eq_abs, e, e2] at h
  linarith

/-- **The integral over a cell** with the midpoint `m` and the radius `r`, in the variable of `[-1, 1]`. -/
theorem integral_cell {g : ℝ → ℝ} {m r M : ℝ} (hr : 0 < r) (hm : Measurable g)
    (hb : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |g (m + r * t)| ≤ M) :
    IntervalIntegrable g volume (m - r) (m + r) ∧
      ∫ x in (m - r)..(m + r), g x = r * ∫ t in (-1 : ℝ)..1, g (m + r * t) := by
  constructor
  · refine intervalIntegrable_of_bounded (M := M) (by linarith) hm (fun x hx => ?_)
    have h := hb ((x - m) / r) ⟨by rw [le_div_iff₀ hr]; linarith [hx.1], by rw [div_le_iff₀ hr]; linarith [hx.2]⟩
    have e : m + r * ((x - m) / r) = x := by
      field_simp
      ring
    rwa [e] at h
  · have h := intervalIntegral.integral_comp_add_mul (a := -1) (b := 1) g hr.ne' m
    have e1 : m + r * -1 = m - r := by ring
    have e2 : m + r * 1 = m + r := by ring
    rw [e1, e2, smul_eq_mul] at h
    rw [h, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

/-! ## The chain of cells -/

theorem intT_nil (c : Ctx) (p : TPar) (L den : ℕ) (prog : List Ex) (st : Bool × ℕ × ℕ × ℕ × ℕ) :
    intT c p L den prog [] st = st := rfl

theorem intT_cons (c : Ctx) (p : TPar) (L den : ℕ) (prog : List Ex) (hi : ℕ) (l : List ℕ)
    (st : Bool × ℕ × ℕ × ℕ × ℕ) :
    intT c p L den prog (hi :: l) st = intT c p L den prog l (intTStep c p L den prog hi st) := rfl

/-- The property of a state of the chain that began at the position `lo`. -/
def IntTOK (S L den : ℕ) (g : ℝ → ℝ) (lo : ℕ) (st : Bool × ℕ × ℕ × ℕ × ℕ) : Prop :=
  st.1 = true → IntervalIntegrable g volume ((lo : ℝ) / den) ((st.2.1 : ℝ) / den) ∧
    |(∫ x in ((lo : ℝ) / den)..((st.2.1 : ℝ) / den), g x) * ((den : ℝ) * L * 2 ^ S)
        - ((st.2.2.1 : ℝ) - (st.2.2.2.1 : ℝ))| ≤ (st.2.2.2.2 : ℝ)

theorem intTStep_sound (hg : Good N S B W) (hN : 1 ≤ N) {p : TPar}
    (hπ : |Real.pi - (p.piM : ℝ) / 2 ^ S| ≤ (p.piD : ℝ) / 2 ^ S) {L den : ℕ} (hL : 0 < L) (hden : 0 < den)
    {prog : List Ex} {hi lo : ℕ} {st : Bool × ℕ × ℕ × ℕ × ℕ} (hst : IntTOK S L den (lastFun prog) lo st) :
    IntTOK S L den (lastFun prog) lo (intTStep (mkCtx N S B W) p L den prog hi st) := by
  unfold IntTOK at hst ⊢
  intro hok
  have hok' : (st.1 && Nat.blt st.2.1 hi
      && (lastT (tmProg (mkCtx N S B W) p prog [cellTM (mkCtx N S B W) den st.2.1 hi])).ok
      && (integTM (mkCtx N S B W) L
        (lastT (tmProg (mkCtx N S B W) p prog [cellTM (mkCtx N S B W) den st.2.1 hi]))).1) = true := hok
  simp only [Bool.and_eq_true, Nat.blt_eq] at hok'
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hok'
  obtain ⟨hI, hB⟩ := hst h1
  have hE := lastT_ok hg hN hπ prog den st.2.1 hi h2.le h3
  show IntervalIntegrable (lastFun prog) volume ((lo : ℝ) / den) ((hi : ℝ) / den) ∧
    |(∫ x in ((lo : ℝ) / den)..((hi : ℝ) / den), lastFun prog x) * ((den : ℝ) * L * 2 ^ S)
        - (((st.2.2.1 + (hi - st.2.1) * (integTM (mkCtx N S B W) L
              (lastT (tmProg (mkCtx N S B W) p prog [cellTM (mkCtx N S B W) den st.2.1 hi]))).2.1 : ℕ) : ℝ)
          - ((st.2.2.2.1 + (hi - st.2.1) * (integTM (mkCtx N S B W) L
              (lastT (tmProg (mkCtx N S B W) p prog [cellTM (mkCtx N S B W) den st.2.1 hi]))).2.2 : ℕ) : ℝ))|
      ≤ ((st.2.2.2.2 + (hi - st.2.1)
          * (lastT (tmProg (mkCtx N S B W) p prog [cellTM (mkCtx N S B W) den st.2.1 hi])).e * L : ℕ) : ℝ)
  generalize lastT (tmProg (mkCtx N S B W) p prog [cellTM (mkCtx N S B W) den st.2.1 hi]) = T at h3 h4 hE ⊢
  -- the cell
  have hdR : (0 : ℝ) < den := by exact_mod_cast hden
  have hlt : (st.2.1 : ℝ) < hi := by exact_mod_cast h2
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have h2S : (0 : ℝ) < 2 ^ S := by positivity
  have hr0 : 0 < ((hi : ℝ) - st.2.1) / (2 * den) := div_pos (by linarith) (by positivity)
  have e1 : ((st.2.1 : ℝ) + hi) / (2 * den) - ((hi : ℝ) - st.2.1) / (2 * den) = (st.2.1 : ℝ) / den := by
    field_simp
    ring
  have e2 : ((st.2.1 : ℝ) + hi) / (2 * den) + ((hi : ℝ) - st.2.1) / (2 * den) = (hi : ℝ) / den := by
    field_simp
    ring
  have hmeas := measurable_lastFun prog
  have hcomp : Measurable (fun t : ℝ =>
      lastFun prog (((st.2.1 : ℝ) + hi) / (2 * den) + ((hi : ℝ) - st.2.1) / (2 * den) * t)) :=
    hmeas.comp (measurable_const.add (measurable_const.mul measurable_id))
  obtain ⟨_, hJb⟩ := integral_encl hg hL hE hcomp h4
  obtain ⟨hc, hcv⟩ := integral_cell hr0 hmeas (range_sound hE)
  rw [e1, e2] at hc hcv
  refine ⟨hI.trans hc, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hI hc, hcv]
  have hsub : ((hi - st.2.1 : ℕ) : ℝ) = (hi : ℝ) - st.2.1 := Nat.cast_sub h2.le
  generalize (integTM (mkCtx N S B W) L T).2.1 = P at hJb ⊢
  generalize (integTM (mkCtx N S B W) L T).2.2 = Q at hJb ⊢
  generalize (∫ t in (-1 : ℝ)..1,
    lastFun prog (((st.2.1 : ℝ) + hi) / (2 * den) + ((hi : ℝ) - st.2.1) / (2 * den) * t)) = J at hJb ⊢
  generalize (∫ x in ((lo : ℝ) / den)..((st.2.1 : ℝ) / den), lastFun prog x) = I0 at hB ⊢
  push_cast
  rw [hsub]
  have hkey : ((hi : ℝ) - st.2.1) / (2 * den) * J * ((den : ℝ) * L * 2 ^ S)
        - ((hi : ℝ) - st.2.1) * ((P : ℝ) - Q)
      = ((hi : ℝ) - st.2.1) / 2 * (L * 2 ^ S) * (J - ((P : ℝ) - Q) * 2 / L / 2 ^ S) := by
    field_simp
  have hfac : (0 : ℝ) ≤ ((hi : ℝ) - st.2.1) / 2 * (L * 2 ^ S) :=
    mul_nonneg (div_nonneg (by linarith) (by norm_num)) (by positivity)
  have hbound : |((hi : ℝ) - st.2.1) / (2 * den) * J * ((den : ℝ) * L * 2 ^ S)
        - ((hi : ℝ) - st.2.1) * ((P : ℝ) - Q)| ≤ ((hi : ℝ) - st.2.1) * T.e * L := by
    rw [hkey, abs_mul, abs_of_nonneg hfac]
    calc ((hi : ℝ) - st.2.1) / 2 * (L * 2 ^ S) * |J - ((P : ℝ) - Q) * 2 / L / 2 ^ S|
        ≤ ((hi : ℝ) - st.2.1) / 2 * (L * 2 ^ S) * (2 * ((T.e : ℝ) / 2 ^ S)) :=
          mul_le_mul_of_nonneg_left hJb hfac
      _ = ((hi : ℝ) - st.2.1) * T.e * L := by
          field_simp
  have hsplit : (I0 + ((hi : ℝ) - st.2.1) / (2 * den) * J) * ((den : ℝ) * L * 2 ^ S)
        - ((st.2.2.1 : ℝ) + ((hi : ℝ) - st.2.1) * P - ((st.2.2.2.1 : ℝ) + ((hi : ℝ) - st.2.1) * Q))
      = (I0 * ((den : ℝ) * L * 2 ^ S) - ((st.2.2.1 : ℝ) - (st.2.2.2.1 : ℝ)))
        + (((hi : ℝ) - st.2.1) / (2 * den) * J * ((den : ℝ) * L * 2 ^ S)
          - ((hi : ℝ) - st.2.1) * ((P : ℝ) - Q)) := by ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add hB hbound)

/-- **Soundness of the integral over a chain of cells.** -/
theorem intT_sound (hg : Good N S B W) (hN : 1 ≤ N) {p : TPar}
    (hπ : |Real.pi - (p.piM : ℝ) / 2 ^ S| ≤ (p.piD : ℝ) / 2 ^ S) {L den : ℕ} (hL : 0 < L) (hden : 0 < den)
    {prog : List Ex} {lo : ℕ} : ∀ (l : List ℕ) (st : Bool × ℕ × ℕ × ℕ × ℕ),
    IntTOK S L den (lastFun prog) lo st →
      IntTOK S L den (lastFun prog) lo (intT (mkCtx N S B W) p L den prog l st) := by
  intro l
  induction l with
  | nil => intro st h; exact h
  | cons x l ih =>
    intro st h
    rw [intT_cons]
    exact ih _ (intTStep_sound hg hN hπ hL hden h)

/-- The state before the first cell. -/
theorem intTOK_start (S L den : ℕ) (g : ℝ → ℝ) (lo : ℕ) : IntTOK S L den g lo (true, lo, 0, 0, 0) := by
  unfold IntTOK
  intro _
  refine ⟨IntervalIntegrable.refl, ?_⟩
  show |(∫ x in ((lo : ℝ) / den)..((lo : ℝ) / den), g x) * ((den : ℝ) * L * 2 ^ S)
    - (((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ))| ≤ ((0 : ℕ) : ℝ)
  rw [intervalIntegral.integral_same]
  simp

/-- **The integral of an expression over a chain of cells that begins at the position `lo`.** -/
theorem intT_bounds (hg : Good N S B W) (hN : 1 ≤ N) {p : TPar}
    (hπ : |Real.pi - (p.piM : ℝ) / 2 ^ S| ≤ (p.piD : ℝ) / 2 ^ S) {L den : ℕ} (hL : 0 < L) (hden : 0 < den)
    {prog : List Ex} {lo : ℕ} {l : List ℕ}
    (h : (intT (mkCtx N S B W) p L den prog l (true, lo, 0, 0, 0)).1 = true) :
    IntervalIntegrable (lastFun prog) volume ((lo : ℝ) / den)
        (((intT (mkCtx N S B W) p L den prog l (true, lo, 0, 0, 0)).2.1 : ℝ) / den) ∧
      |(∫ x in ((lo : ℝ) / den)..(((intT (mkCtx N S B W) p L den prog l (true, lo, 0, 0, 0)).2.1 : ℝ) / den),
            lastFun prog x) * ((den : ℝ) * L * 2 ^ S)
        - (((intT (mkCtx N S B W) p L den prog l (true, lo, 0, 0, 0)).2.2.1 : ℝ)
          - ((intT (mkCtx N S B W) p L den prog l (true, lo, 0, 0, 0)).2.2.2.1 : ℝ))|
      ≤ ((intT (mkCtx N S B W) p L den prog l (true, lo, 0, 0, 0)).2.2.2.2 : ℝ) :=
  intT_sound hg hN hπ hL hden l _ (intTOK_start S L den _ lo) h

end CAP.TaylorModel
