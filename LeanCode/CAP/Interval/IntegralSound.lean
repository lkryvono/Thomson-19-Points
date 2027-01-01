module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import CAP.Interval.JetSound

/-!
# E19: the integral of an expression over a chain of boxes, soundness

* `integral_box`: if `g` has a derivative on `[c - ρ, c + ρ]` that stays within `R` of a number `D`, then `g` is
  integrable there and its integral differs from `2ρ g(c)` by at most `2 R ρ²`. (The function
  `g(x) - g(c) - D (x - c)` vanishes at `c` and has a derivative of absolute value at most `R`.)
* `lastFun prog`: the function of the last expression of a list of expressions that use the variable `0` and the
  earlier expressions as variables.
* `intB_sound`: if `intB` accepts a chain of boxes from the position `lo`, then `lastFun prog` is integrable from
  `lo` to the end `hi` of the chain, and `|I · 4 ^ p - (Sp - Sn)| ≤ R` for its integral `I` and the three numbers
  of the result.
-/

@[expose] public section

namespace CAP.Interval

open MeasureTheory

/-- **The integral over a box.** -/
theorem integral_box {g g' : ℝ → ℝ} {c ρ D R : ℝ} (hρ : 0 ≤ ρ)
    (hd : ∀ x ∈ Set.Icc (c - ρ) (c + ρ), HasDerivAt g (g' x) x)
    (hb : ∀ x ∈ Set.Icc (c - ρ) (c + ρ), |g' x - D| ≤ R) :
    IntervalIntegrable g volume (c - ρ) (c + ρ) ∧
      |(∫ x in (c - ρ)..(c + ρ), g x) - 2 * ρ * g c| ≤ 2 * R * ρ ^ 2 := by
  have hle : c - ρ ≤ c + ρ := by linarith
  have hcont : ContinuousOn g (Set.uIcc (c - ρ) (c + ρ)) := by
    rw [Set.uIcc_of_le hle]
    exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable g volume (c - ρ) (c + ρ) := hcont.intervalIntegrable
  refine ⟨hint, ?_⟩
  have hc : c ∈ Set.Icc (c - ρ) (c + ρ) := ⟨by linarith, by linarith⟩
  have hR : 0 ≤ R := le_trans (abs_nonneg _) (hb c hc)
  have key : ∀ x ∈ Set.Icc (c - ρ) (c + ρ), |g x - (g c + D * (x - c))| ≤ R * ρ := by
    intro x hx
    have hderiv : ∀ y ∈ Set.Icc (c - ρ) (c + ρ),
        HasDerivWithinAt (fun y => g y - D * y) (g' y - D) (Set.Icc (c - ρ) (c + ρ)) y := by
      intro y hy
      have h1 : HasDerivAt (fun y : ℝ => D * y) D y := by simpa using (hasDerivAt_id' y).const_mul D
      exact ((hd y hy).sub h1).hasDerivWithinAt
    have hbound : ∀ y ∈ Set.Icc (c - ρ) (c + ρ), ‖g' y - D‖ ≤ R := fun y hy => by
      rw [Real.norm_eq_abs]
      exact hb y hy
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_Icc _ _) hc hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
    have hxc : |x - c| ≤ ρ := by
      rw [abs_le]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    calc |g x - (g c + D * (x - c))| = |g x - D * x - (g c - D * c)| := by
          congr 1
          ring
      _ ≤ R * |x - c| := h
      _ ≤ R * ρ := mul_le_mul_of_nonneg_left hxc hR
  have i2 : IntervalIntegrable (fun x : ℝ => D * (x - c)) volume (c - ρ) (c + ρ) :=
    (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _
  have i0 : IntervalIntegrable (fun _ : ℝ => g c) volume (c - ρ) (c + ρ) := intervalIntegrable_const
  have i1 : IntervalIntegrable (fun x : ℝ => g c + D * (x - c)) volume (c - ρ) (c + ρ) := i0.add i2
  have iid : IntervalIntegrable (fun x : ℝ => x) volume (c - ρ) (c + ρ) := continuous_id.intervalIntegrable _ _
  have icc : IntervalIntegrable (fun _ : ℝ => c) volume (c - ρ) (c + ρ) := intervalIntegrable_const
  have e1 : ∫ x in (c - ρ)..(c + ρ), (g c + D * (x - c)) = 2 * ρ * g c := by
    rw [intervalIntegral.integral_add i0 i2, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub iid icc, integral_id,
      intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  have e2 : (∫ x in (c - ρ)..(c + ρ), g x) - 2 * ρ * g c
      = ∫ x in (c - ρ)..(c + ρ), (g x - (g c + D * (x - c))) := by
    rw [intervalIntegral.integral_sub hint i1, e1]
  rw [e2]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := c - ρ) (b := c + ρ)
    (f := fun x => g x - (g c + D * (x - c))) (C := R * ρ) (fun x hx => by
      rw [Real.norm_eq_abs]
      rw [Set.uIoc_of_le hle] at hx
      exact key x ⟨hx.1.le, hx.2⟩)
  rw [Real.norm_eq_abs] at h
  have e3 : |c + ρ - (c - ρ)| = 2 * ρ := by
    rw [show c + ρ - (c - ρ) = 2 * ρ by ring, abs_of_nonneg (by linarith)]
  rw [e3] at h
  calc |∫ x in (c - ρ)..(c + ρ), (g x - (g c + D * (x - c)))| ≤ R * ρ * (2 * ρ) := h
    _ = 2 * R * ρ ^ 2 := by ring

/-! ## The function of a list of expressions -/

/-- The real number of a position. -/
noncomputable def posR (p B c : ℕ) : ℝ := ((c : ℝ) - B) / 2 ^ p

/-- The function of the last expression of a list, in the variable `0`. -/
noncomputable def lastFun (prog : List Ex) : ℝ → ℝ := progFun prog 1 (fun _ y => y) prog.length

/-- Its derivative. -/
noncomputable def lastDer (prog : List Ex) : ℝ → ℝ := progDer prog 1 (fun _ y => y) (fun _ _ => 1) prog.length

theorem length_jetProg (p B T : ℕ) : ∀ (l : List Ex) (env : List Jet),
    (jetProg p B T l env).length = env.length + l.length := by
  intro l
  induction l with
  | nil => intro env; rfl
  | cons t l ih =>
    intro env
    rw [jetProg_cons, ih, length_snocJ, List.length_cons]
    omega

theorem lastJ_eq_nthJ : ∀ (l : List Jet), lastJ l = nthJ l (l.length - 1) := by
  intro l
  induction l with
  | nil => rfl
  | cons x t ih =>
    cases t with
    | nil => rfl
    | cons y t =>
      show lastJ (y :: t) = nthJ (x :: y :: t) ((y :: t).length)
      rw [ih]
      rfl

theorem varJ_ok {p B b r : ℕ} {x : ℝ} (hx : Enc p B b r x) (i : ℕ) :
    JetOK p B (nthJ [varJ p B b r] i) (fun y => y) 1 (posR p B b) x := by
  have hS : (0 : ℝ) < 2 ^ p := by positivity
  cases i with
  | zero =>
    refine ⟨fun _ => ?_, fun _ => hx, fun _ => hasDerivAt_id' x, ?_⟩
    · show |posR p B b * 2 ^ p - ((b : ℝ) - B)| ≤ ((0 : ℕ) : ℝ)
      unfold posR
      rw [div_mul_cancel₀ _ hS.ne']
      simp
    · have h := natB_sound p B 1
      rwa [Nat.cast_one] at h
  | succ j => exact JetOK.bad

/-- The jet of the last expression on a box is correct for `lastFun`. -/
theorem lastJ_ok {p B T b r : ℕ} (prog : List Ex) {x : ℝ} (hx : Enc p B b r x) :
    JetOK p B (lastJ (jetProg p B T prog [varJ p B b r])) (lastFun prog) (lastDer prog x) (posR p B b) x := by
  have h := jetProg_sound (T := T) prog [varJ p B b r] (fun _ y => y) (fun _ _ => 1) (varJ_ok hx) prog.length
  have e : [varJ p B b r].length + prog.length - 1 = prog.length := by
    rw [List.length_singleton]
    omega
  rw [lastJ_eq_nthJ, length_jetProg, e]
  exact h

/-! ## The chain of boxes -/

theorem intB_nil (p B T : ℕ) (prog : List Ex) (st : Bool × ℕ × ℕ × ℕ × ℕ) : intB p B T prog [] st = st := rfl

theorem intB_cons (p B T : ℕ) (prog : List Ex) (x : ℕ × ℕ) (l : List (ℕ × ℕ)) (st : Bool × ℕ × ℕ × ℕ × ℕ) :
    intB p B T prog (x :: l) st = intB p B T prog l (intStep p B T prog x.1 x.2 st) := rfl

/-- The property of a state of the chain that began at the position `lo`. -/
def IntOK (p B : ℕ) (g : ℝ → ℝ) (lo : ℕ) (st : Bool × ℕ × ℕ × ℕ × ℕ) : Prop :=
  st.1 = true → IntervalIntegrable g volume (posR p B lo) (posR p B st.2.1) ∧
    |(∫ x in (posR p B lo)..(posR p B st.2.1), g x) * (2 ^ p) ^ 2 - ((st.2.2.1 : ℝ) - (st.2.2.2.1 : ℝ))|
      ≤ (st.2.2.2.2 : ℝ)

theorem monus_sub_cast (a b : ℕ) : ((a - b : ℕ) : ℝ) - ((b - a : ℕ) : ℝ) = (a : ℝ) - b := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h, Nat.sub_eq_zero_of_le h, Nat.cast_zero, sub_zero]
  · rw [Nat.cast_sub h, Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_sub, neg_sub]

theorem intStep_sound {p B T : ℕ} {prog : List Ex} {b r lo : ℕ} {st : Bool × ℕ × ℕ × ℕ × ℕ}
    (hst : IntOK p B (lastFun prog) lo st) : IntOK p B (lastFun prog) lo (intStep p B T prog b r st) := by
  unfold IntOK at hst ⊢
  intro hok
  have hS : (0 : ℝ) < 2 ^ p := by positivity
  have hok' : (st.1 && Nat.beq b (st.2.1 + r) && (lastJ (jetProg p B T prog [varJ p B b r])).1.2.2
      && (lastJ (jetProg p B T prog [varJ p B b r])).2.2.2.2) = true := hok
  simp only [Bool.and_eq_true] at hok'
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hok'
  obtain ⟨hI, hB⟩ := hst h1
  have hbR : (b : ℝ) = (st.2.1 : ℝ) + r := by exact_mod_cast Nat.eq_of_beq_eq_true h2
  show IntervalIntegrable (lastFun prog) volume (posR p B lo) (posR p B (b + r)) ∧
    |(∫ x in (posR p B lo)..(posR p B (b + r)), lastFun prog x) * (2 ^ p) ^ 2
        - (((st.2.2.1 + 2 * r * ((lastJ (jetProg p B T prog [varJ p B b r])).1.1 - B) : ℕ) : ℝ)
          - ((st.2.2.2.1 + 2 * r * (B - (lastJ (jetProg p B T prog [varJ p B b r])).1.1) : ℕ) : ℝ))|
      ≤ ((st.2.2.2.2 + (2 * r * (lastJ (jetProg p B T prog [varJ p B b r])).1.2.1
          + (2 * (lastJ (jetProg p B T prog [varJ p B b r])).2.2.2.1 * (r * r)) >>> p + 1) : ℕ) : ℝ)
  generalize hJ : lastJ (jetProg p B T prog [varJ p B b r]) = J at h3 h4 ⊢
  -- the box
  have hr0 : (0 : ℝ) ≤ (r : ℝ) / 2 ^ p := by positivity
  have hlo : posR p B st.2.1 = posR p B b - (r : ℝ) / 2 ^ p := by
    unfold posR
    rw [hbR]
    ring
  have hhi : posR p B (b + r) = posR p B b + (r : ℝ) / 2 ^ p := by
    unfold posR
    push_cast
    ring
  have hbox : ∀ x ∈ Set.Icc (posR p B b - (r : ℝ) / 2 ^ p) (posR p B b + (r : ℝ) / 2 ^ p), Enc p B b r x := by
    intro x hx
    show |x * 2 ^ p - ((b : ℝ) - B)| ≤ r
    have e : x * 2 ^ p - ((b : ℝ) - B) = (x - posR p B b) * 2 ^ p := by
      unfold posR
      field_simp
    rw [e, abs_mul, abs_of_pos hS]
    have h5 : |x - posR p B b| ≤ (r : ℝ) / 2 ^ p := by
      rw [abs_le]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    calc |x - posR p B b| * 2 ^ p ≤ (r : ℝ) / 2 ^ p * 2 ^ p := mul_le_mul_of_nonneg_right h5 hS.le
      _ = r := div_mul_cancel₀ _ hS.ne'
  have hjet : ∀ x ∈ Set.Icc (posR p B b - (r : ℝ) / 2 ^ p) (posR p B b + (r : ℝ) / 2 ^ p),
      JetOK p B J (lastFun prog) (lastDer prog x) (posR p B b) x := fun x hx => by
    rw [← hJ]
    exact lastJ_ok prog (hbox x hx)
  have hd : ∀ x ∈ Set.Icc (posR p B b - (r : ℝ) / 2 ^ p) (posR p B b + (r : ℝ) / 2 ^ p),
      HasDerivAt (lastFun prog) (lastDer prog x) x := fun x hx => (hjet x hx).2.2.1 h4
  have hbd : ∀ x ∈ Set.Icc (posR p B b - (r : ℝ) / 2 ^ p) (posR p B b + (r : ℝ) / 2 ^ p),
      |lastDer prog x - ((J.2.2.1 : ℝ) - B) / 2 ^ p| ≤ (J.2.2.2.1 : ℝ) / 2 ^ p := by
    intro x hx
    have h5 : |lastDer prog x * 2 ^ p - ((J.2.2.1 : ℝ) - B)| ≤ J.2.2.2.1 := (hjet x hx).2.2.2 h4
    have e : lastDer prog x - ((J.2.2.1 : ℝ) - B) / 2 ^ p
        = (lastDer prog x * 2 ^ p - ((J.2.2.1 : ℝ) - B)) / 2 ^ p := by
      field_simp
    rw [e, abs_div, abs_of_pos hS]
    exact div_le_div_of_nonneg_right h5 hS.le
  obtain ⟨hint, hbnd⟩ := integral_box hr0 hd hbd
  have hc : posR p B b ∈ Set.Icc (posR p B b - (r : ℝ) / 2 ^ p) (posR p B b + (r : ℝ) / 2 ^ p) :=
    ⟨by linarith, by linarith⟩
  have hvc : |lastFun prog (posR p B b) * 2 ^ p - ((J.1.1 : ℝ) - B)| ≤ J.1.2.1 := (hjet _ hc).1 h3
  -- the new state
  rw [hhi]
  rw [hlo] at hI hB
  refine ⟨hI.trans hint, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hI hint]
  have hm := monus_sub_cast J.1.1 B
  have hfl : ((2 * J.2.2.2.1 * (r * r) : ℕ) : ℝ) / 2 ^ p
      < (((2 * J.2.2.2.1 * (r * r)) >>> p : ℕ) : ℝ) + 1 := by
    rw [Nat.shiftRight_eq_div_pow]
    have h := div_lt_floor_add_one (2 * J.2.2.2.1 * (r * r)) (2 ^ p) (Nat.two_pow_pos p)
    push_cast at h ⊢
    exact h
  -- the two parts of the box
  have a1 : |((∫ x in (posR p B b - (r : ℝ) / 2 ^ p)..(posR p B b + (r : ℝ) / 2 ^ p), lastFun prog x)
        - 2 * ((r : ℝ) / 2 ^ p) * lastFun prog (posR p B b)) * (2 ^ p) ^ 2|
      ≤ ((2 * J.2.2.2.1 * (r * r) : ℕ) : ℝ) / 2 ^ p := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 ^ p) ^ 2)]
    calc |(∫ x in (posR p B b - (r : ℝ) / 2 ^ p)..(posR p B b + (r : ℝ) / 2 ^ p), lastFun prog x)
            - 2 * ((r : ℝ) / 2 ^ p) * lastFun prog (posR p B b)| * (2 ^ p) ^ 2
        ≤ (2 * ((J.2.2.2.1 : ℝ) / 2 ^ p) * ((r : ℝ) / 2 ^ p) ^ 2) * (2 ^ p) ^ 2 :=
          mul_le_mul_of_nonneg_right hbnd (by positivity)
      _ = ((2 * J.2.2.2.1 * (r * r) : ℕ) : ℝ) / 2 ^ p := by
          push_cast
          field_simp
  have a2 : |2 * ((r : ℝ) / 2 ^ p) * lastFun prog (posR p B b) * (2 ^ p) ^ 2 - 2 * (r : ℝ) * ((J.1.1 : ℝ) - B)|
      ≤ 2 * (r : ℝ) * (J.1.2.1 : ℝ) := by
    have e : 2 * ((r : ℝ) / 2 ^ p) * lastFun prog (posR p B b) * (2 ^ p) ^ 2 - 2 * (r : ℝ) * ((J.1.1 : ℝ) - B)
        = 2 * (r : ℝ) * (lastFun prog (posR p B b) * 2 ^ p - ((J.1.1 : ℝ) - B)) := by
      field_simp
    rw [e, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (r : ℝ))]
    exact mul_le_mul_of_nonneg_left hvc (by positivity)
  push_cast
  rw [abs_le] at hB a1 a2 ⊢
  constructor <;> nlinarith [hB.1, hB.2, a1.1, a1.2, a2.1, a2.2, hfl, hm]

/-- **Soundness of the integral over a chain of boxes.** -/
theorem intB_sound {p B T : ℕ} {prog : List Ex} {lo : ℕ} : ∀ (l : List (ℕ × ℕ)) (st : Bool × ℕ × ℕ × ℕ × ℕ),
    IntOK p B (lastFun prog) lo st → IntOK p B (lastFun prog) lo (intB p B T prog l st) := by
  intro l
  induction l with
  | nil => intro st h; exact h
  | cons x l ih =>
    intro st h
    rw [intB_cons]
    exact ih _ (intStep_sound h)

/-- The state before the first box. -/
theorem intOK_start (p B : ℕ) (g : ℝ → ℝ) (lo : ℕ) : IntOK p B g lo (true, lo, 0, 0, 0) := by
  unfold IntOK
  intro _
  refine ⟨IntervalIntegrable.refl, ?_⟩
  show |(∫ x in (posR p B lo)..(posR p B lo), g x) * (2 ^ p) ^ 2 - (((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ))| ≤ ((0 : ℕ) : ℝ)
  rw [intervalIntegral.integral_same]
  simp

/-- **The integral of an expression over a chain of boxes that begins at the position `lo`.** -/
theorem intB_bounds {p B T : ℕ} {prog : List Ex} {lo : ℕ} {l : List (ℕ × ℕ)}
    (h : (intB p B T prog l (true, lo, 0, 0, 0)).1 = true) :
    IntervalIntegrable (lastFun prog) volume (posR p B lo) (posR p B (intB p B T prog l (true, lo, 0, 0, 0)).2.1) ∧
      |(∫ x in (posR p B lo)..(posR p B (intB p B T prog l (true, lo, 0, 0, 0)).2.1), lastFun prog x)
          * (2 ^ p) ^ 2
        - (((intB p B T prog l (true, lo, 0, 0, 0)).2.2.1 : ℝ) - ((intB p B T prog l (true, lo, 0, 0, 0)).2.2.2.1 : ℝ))|
      ≤ ((intB p B T prog l (true, lo, 0, 0, 0)).2.2.2.2 : ℝ) :=
  intB_sound l _ (intOK_start p B _ lo) h

end CAP.Interval
