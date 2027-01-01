module

public import CAP.TaylorModel.Par
public import CAP.TaylorModel.IntSound

/-!
# E19, integrals by Taylor models: soundness for lists of expressions with parameters

* `parFun prog k θ`: the function of the last expression of a list in the variable `0`, where the variables
  `1, …, k` have the values `θ 0, …, θ (k - 1)`.
* `cell_update`: the step of a chain for an arbitrary measurable function with a model on the cell.
* `intTP_bounds`: if `intTP` accepts a chain of cells, and the models of the parameters enclose the constants
  `θ i`, then `parFun prog pars.length θ` is integrable over the chain and
  `|I · den · L · 2^S - (Sp - Sn)| ≤ R` for its integral `I`.
* `scale_integral`: the change of the variable `x = c s` in such a bound. `par_one`: one parameter in a ball.
-/

@[expose] public section

namespace CAP.TaylorModel

open CAP.Interval (Ex progFun)
open MeasureTheory

variable {N S B W : ℕ}

/-- The variables of a list with parameters: the variable `0` is the argument, the variable `i + 1` is the
constant `θ i`. -/
noncomputable def parEnv (θ : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun y => y
  | i + 1 => fun _ => θ i

/-- The function of the last expression of a list with `k` parameters. -/
noncomputable def parFun (prog : List Ex) (k : ℕ) (θ : ℕ → ℝ) : ℝ → ℝ :=
  progFun prog (k + 1) (parEnv θ) (k + prog.length)

theorem measurable_parFun (prog : List Ex) (k : ℕ) (θ : ℕ → ℝ) : Measurable (parFun prog k θ) := by
  refine measurable_progFun prog (k + 1) (parEnv θ) (fun i => ?_) (k + prog.length)
  cases i with
  | zero => exact measurable_id
  | succ j => exact measurable_const

/-- **The model of the last expression on a cell, with parameters.** -/
theorem lastT_okP (hg : Good N S B W) (hN : 1 ≤ N) {p : TPar}
    (hπ : |Real.pi - (p.piM : ℝ) / 2 ^ S| ≤ (p.piD : ℝ) / 2 ^ S) (prog : List Ex) {pars : List TM}
    {θ : ℕ → ℝ} (hpar : ∀ i, (nthT pars i).ok = true → Encl (mkCtx N S B W) (nthT pars i) (fun _ => θ i))
    (den lo hi : ℕ) (hlh : lo ≤ hi)
    (hok : (lastT (tmProg (mkCtx N S B W) p prog (cellTM (mkCtx N S B W) den lo hi :: pars))).ok = true) :
    Encl (mkCtx N S B W) (lastT (tmProg (mkCtx N S B W) p prog (cellTM (mkCtx N S B W) den lo hi :: pars)))
      (fun t => parFun prog pars.length θ (((lo : ℝ) + hi) / (2 * den) + ((hi : ℝ) - lo) / (2 * den) * t)) := by
  have e : (cellTM (mkCtx N S B W) den lo hi :: pars).length + prog.length - 1 = pars.length + prog.length := by
    rw [List.length_cons]
    omega
  rw [lastT_eq_nthT, length_tmProg, e] at hok ⊢
  refine tmProg_sound hg hπ _ prog (cellTM (mkCtx N S B W) den lo hi :: pars) (parEnv θ) (fun i => ?_)
    (pars.length + prog.length) hok
  cases i with
  | zero =>
    intro h0
    exact cellTM_sound hg hN den lo hi hlh h0
  | succ j =>
    intro hj
    exact hpar j hj

/-- **The step of a chain**, for a measurable function `g` with a model on the cell from `cur` to `hi`. -/
theorem cell_update (hg : Good N S B W) {L den : ℕ} (hL : 0 < L) (hden : 0 < den) {g : ℝ → ℝ}
    (hmeas : Measurable g) {lo cur hi : ℕ} (h2 : cur < hi) {T : TM}
    (hE : Encl (mkCtx N S B W) T
      (fun t => g (((cur : ℝ) + hi) / (2 * den) + ((hi : ℝ) - cur) / (2 * den) * t)))
    (h4 : (integTM (mkCtx N S B W) L T).1 = true) {Sp Sn R : ℕ}
    (hI : IntervalIntegrable g volume ((lo : ℝ) / den) ((cur : ℝ) / den))
    (hB : |(∫ x in ((lo : ℝ) / den)..((cur : ℝ) / den), g x) * ((den : ℝ) * L * 2 ^ S)
        - ((Sp : ℝ) - (Sn : ℝ))| ≤ (R : ℝ)) :
    IntervalIntegrable g volume ((lo : ℝ) / den) ((hi : ℝ) / den) ∧
      |(∫ x in ((lo : ℝ) / den)..((hi : ℝ) / den), g x) * ((den : ℝ) * L * 2 ^ S)
          - (((Sp + (hi - cur) * (integTM (mkCtx N S B W) L T).2.1 : ℕ) : ℝ)
            - ((Sn + (hi - cur) * (integTM (mkCtx N S B W) L T).2.2 : ℕ) : ℝ))|
        ≤ ((R + (hi - cur) * T.e * L : ℕ) : ℝ) := by
  have hdR : (0 : ℝ) < den := by exact_mod_cast hden
  have hlt : (cur : ℝ) < hi := by exact_mod_cast h2
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have h2S : (0 : ℝ) < 2 ^ S := by positivity
  have hr0 : 0 < ((hi : ℝ) - cur) / (2 * den) := div_pos (by linarith) (by positivity)
  have e1 : ((cur : ℝ) + hi) / (2 * den) - ((hi : ℝ) - cur) / (2 * den) = (cur : ℝ) / den := by
    field_simp
    ring
  have e2 : ((cur : ℝ) + hi) / (2 * den) + ((hi : ℝ) - cur) / (2 * den) = (hi : ℝ) / den := by
    field_simp
    ring
  have hcomp : Measurable (fun t : ℝ =>
      g (((cur : ℝ) + hi) / (2 * den) + ((hi : ℝ) - cur) / (2 * den) * t)) :=
    hmeas.comp (measurable_const.add (measurable_const.mul measurable_id))
  obtain ⟨_, hJb⟩ := integral_encl hg hL hE hcomp h4
  obtain ⟨hc, hcv⟩ := integral_cell hr0 hmeas (range_sound hE)
  rw [e1, e2] at hc hcv
  refine ⟨hI.trans hc, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hI hc, hcv]
  have hsub : ((hi - cur : ℕ) : ℝ) = (hi : ℝ) - cur := Nat.cast_sub h2.le
  generalize (integTM (mkCtx N S B W) L T).2.1 = P at hJb ⊢
  generalize (integTM (mkCtx N S B W) L T).2.2 = Q at hJb ⊢
  generalize (∫ t in (-1 : ℝ)..1,
    g (((cur : ℝ) + hi) / (2 * den) + ((hi : ℝ) - cur) / (2 * den) * t)) = J at hJb ⊢
  generalize (∫ x in ((lo : ℝ) / den)..((cur : ℝ) / den), g x) = I0 at hB ⊢
  push_cast
  rw [hsub]
  have hkey : ((hi : ℝ) - cur) / (2 * den) * J * ((den : ℝ) * L * 2 ^ S)
        - ((hi : ℝ) - cur) * ((P : ℝ) - Q)
      = ((hi : ℝ) - cur) / 2 * (L * 2 ^ S) * (J - ((P : ℝ) - Q) * 2 / L / 2 ^ S) := by
    field_simp
  have hfac : (0 : ℝ) ≤ ((hi : ℝ) - cur) / 2 * (L * 2 ^ S) :=
    mul_nonneg (div_nonneg (by linarith) (by norm_num)) (by positivity)
  have hbound : |((hi : ℝ) - cur) / (2 * den) * J * ((den : ℝ) * L * 2 ^ S)
        - ((hi : ℝ) - cur) * ((P : ℝ) - Q)| ≤ ((hi : ℝ) - cur) * T.e * L := by
    rw [hkey, abs_mul, abs_of_nonneg hfac]
    calc ((hi : ℝ) - cur) / 2 * (L * 2 ^ S) * |J - ((P : ℝ) - Q) * 2 / L / 2 ^ S|
        ≤ ((hi : ℝ) - cur) / 2 * (L * 2 ^ S) * (2 * ((T.e : ℝ) / 2 ^ S)) :=
          mul_le_mul_of_nonneg_left hJb hfac
      _ = ((hi : ℝ) - cur) * T.e * L := by
          field_simp
  have hsplit : (I0 + ((hi : ℝ) - cur) / (2 * den) * J) * ((den : ℝ) * L * 2 ^ S)
        - ((Sp : ℝ) + ((hi : ℝ) - cur) * P - ((Sn : ℝ) + ((hi : ℝ) - cur) * Q))
      = (I0 * ((den : ℝ) * L * 2 ^ S) - ((Sp : ℝ) - (Sn : ℝ)))
        + (((hi : ℝ) - cur) / (2 * den) * J * ((den : ℝ) * L * 2 ^ S)
          - ((hi : ℝ) - cur) * ((P : ℝ) - Q)) := by ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add hB hbound)

theorem intTP_nil (c : Ctx) (p : TPar) (L den : ℕ) (prog : List Ex) (pars : List TM)
    (st : Bool × ℕ × ℕ × ℕ × ℕ) : intTP c p L den prog pars [] st = st := rfl

theorem intTP_cons (c : Ctx) (p : TPar) (L den : ℕ) (prog : List Ex) (pars : List TM) (hi : ℕ) (l : List ℕ)
    (st : Bool × ℕ × ℕ × ℕ × ℕ) :
    intTP c p L den prog pars (hi :: l) st = intTP c p L den prog pars l (intTPStep c p L den prog pars hi st) :=
  rfl

theorem intTPStep_sound (hg : Good N S B W) (hN : 1 ≤ N) {p : TPar}
    (hπ : |Real.pi - (p.piM : ℝ) / 2 ^ S| ≤ (p.piD : ℝ) / 2 ^ S) {L den : ℕ} (hL : 0 < L) (hden : 0 < den)
    {prog : List Ex} {pars : List TM} {θ : ℕ → ℝ}
    (hpar : ∀ i, (nthT pars i).ok = true → Encl (mkCtx N S B W) (nthT pars i) (fun _ => θ i))
    {hi lo : ℕ} {st : Bool × ℕ × ℕ × ℕ × ℕ} (hst : IntTOK S L den (parFun prog pars.length θ) lo st) :
    IntTOK S L den (parFun prog pars.length θ) lo (intTPStep (mkCtx N S B W) p L den prog pars hi st) := by
  unfold IntTOK at hst ⊢
  intro hok
  have hok' : (st.1 && Nat.blt st.2.1 hi
      && (lastT (tmProg (mkCtx N S B W) p prog (cellTM (mkCtx N S B W) den st.2.1 hi :: pars))).ok
      && (integTM (mkCtx N S B W) L
        (lastT (tmProg (mkCtx N S B W) p prog (cellTM (mkCtx N S B W) den st.2.1 hi :: pars)))).1) = true := hok
  simp only [Bool.and_eq_true, Nat.blt_eq] at hok'
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hok'
  obtain ⟨hI, hB⟩ := hst h1
  exact cell_update hg hL hden (measurable_parFun prog pars.length θ) h2
    (lastT_okP hg hN hπ prog hpar den st.2.1 hi h2.le h3) h4 hI hB

/-- **Soundness of the integral over a chain of cells, with parameters.** -/
theorem intTP_sound (hg : Good N S B W) (hN : 1 ≤ N) {p : TPar}
    (hπ : |Real.pi - (p.piM : ℝ) / 2 ^ S| ≤ (p.piD : ℝ) / 2 ^ S) {L den : ℕ} (hL : 0 < L) (hden : 0 < den)
    {prog : List Ex} {pars : List TM} {θ : ℕ → ℝ}
    (hpar : ∀ i, (nthT pars i).ok = true → Encl (mkCtx N S B W) (nthT pars i) (fun _ => θ i)) {lo : ℕ} :
    ∀ (l : List ℕ) (st : Bool × ℕ × ℕ × ℕ × ℕ), IntTOK S L den (parFun prog pars.length θ) lo st →
      IntTOK S L den (parFun prog pars.length θ) lo (intTP (mkCtx N S B W) p L den prog pars l st) := by
  intro l
  induction l with
  | nil => intro st h; exact h
  | cons x l ih =>
    intro st h
    rw [intTP_cons]
    exact ih _ (intTPStep_sound hg hN hπ hL hden hpar h)

/-- **The integral of an expression with parameters over a chain of cells that begins at the position `lo`.** -/
theorem intTP_bounds (hg : Good N S B W) (hN : 1 ≤ N) {p : TPar}
    (hπ : |Real.pi - (p.piM : ℝ) / 2 ^ S| ≤ (p.piD : ℝ) / 2 ^ S) {L den : ℕ} (hL : 0 < L) (hden : 0 < den)
    {prog : List Ex} {pars : List TM} {θ : ℕ → ℝ}
    (hpar : ∀ i, (nthT pars i).ok = true → Encl (mkCtx N S B W) (nthT pars i) (fun _ => θ i)) {lo : ℕ}
    {l : List ℕ} (h : (intTP (mkCtx N S B W) p L den prog pars l (true, lo, 0, 0, 0)).1 = true) :
    IntervalIntegrable (parFun prog pars.length θ) volume ((lo : ℝ) / den)
        (((intTP (mkCtx N S B W) p L den prog pars l (true, lo, 0, 0, 0)).2.1 : ℝ) / den) ∧
      |(∫ x in ((lo : ℝ) / den)..(((intTP (mkCtx N S B W) p L den prog pars l (true, lo, 0, 0, 0)).2.1 : ℝ)
            / den), parFun prog pars.length θ x) * ((den : ℝ) * L * 2 ^ S)
        - (((intTP (mkCtx N S B W) p L den prog pars l (true, lo, 0, 0, 0)).2.2.1 : ℝ)
          - ((intTP (mkCtx N S B W) p L den prog pars l (true, lo, 0, 0, 0)).2.2.2.1 : ℝ))|
      ≤ ((intTP (mkCtx N S B W) p L den prog pars l (true, lo, 0, 0, 0)).2.2.2.2 : ℝ) :=
  intTP_sound hg hN hπ hL hden hpar l _ (intTOK_start S L den _ lo) h

/-- A bound for the integral of `g` over `[x₀, x₁]`, where `g s = f (c s)`, as a bound for the integral of `f`
over `[c x₀, c x₁]`. -/
theorem scale_integral {f g : ℝ → ℝ} {c x₀ x₁ K D R : ℝ} (hc : 0 < c) (hle : x₀ ≤ x₁)
    (hint : IntervalIntegrable g volume x₀ x₁) (hbnd : |(∫ s in x₀..x₁, g s) * K - D| ≤ R)
    (hfun : ∀ s ∈ Set.Icc x₀ x₁, g s = f (c * s)) :
    IntervalIntegrable f volume (c * x₀) (c * x₁) ∧
      |(∫ α in (c * x₀)..(c * x₁), f α) * K - c * D| ≤ c * R := by
  have hae : ∀ᵐ s ∂(volume.restrict (Set.uIoc x₀ x₁)), g s = f (c * s) := by
    refine (ae_restrict_iff' measurableSet_uIoc).mpr (Filter.Eventually.of_forall fun s hs => ?_)
    rw [Set.uIoc_of_le hle] at hs
    exact hfun s ⟨hs.1.le, hs.2⟩
  have hg : IntervalIntegrable (fun s => f (c * s)) volume x₀ x₁ := hint.congr_ae hae
  have hI : ∫ s in x₀..x₁, g s = ∫ s in x₀..x₁, f (c * s) :=
    intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hae)
  have hcv : ∫ α in (c * x₀)..(c * x₁), f α = c * ∫ s in x₀..x₁, f (c * s) := by
    rw [intervalIntegral.integral_comp_mul_left (fun x => f x) hc.ne', smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hc.ne', one_mul]
  constructor
  · have h := hg.comp_mul_left (c := c⁻¹)
    have e : (fun x => f (c * (c⁻¹ * x))) = f := by
      funext x
      rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    rw [e, div_inv_eq_mul, div_inv_eq_mul, mul_comm x₀, mul_comm x₁] at h
    exact h
  · rw [hcv, ← hI]
    have e : c * (∫ s in x₀..x₁, g s) * K - c * D = c * ((∫ s in x₀..x₁, g s) * K - D) := by ring
    rw [e, abs_mul, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left hbnd hc.le

/-- A parameter in a ball: the constant model with the radius as its error encloses every value of the ball. -/
theorem par_one (hg : Good N S B W) {mag dq : ℕ} {ε : ℝ} (hε : |ε - (mag : ℝ) / 2 ^ S| ≤ (dq : ℝ) / 2 ^ S)
    (i : ℕ) : (nthT [constTM (mkCtx N S B W) false mag dq] i).ok = true →
      Encl (mkCtx N S B W) (nthT [constTM (mkCtx N S B W) false mag dq] i) (fun _ => (fun _ : ℕ => ε) i) := by
  cases i with
  | zero =>
    intro hok
    refine constTM_sound hg false mag dq ε ?_ hok
    rw [if_neg Bool.false_ne_true]
    exact hε
  | succ j =>
    intro hok
    exact absurd hok Bool.false_ne_true

end CAP.TaylorModel
