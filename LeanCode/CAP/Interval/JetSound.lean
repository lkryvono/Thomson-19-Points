module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import CAP.Interval.ExprSound
public import CAP.Interval.Jet

/-!
# E6 and E19: jets of expressions, soundness

`JetOK p B J g d x₀ x`: the jet `J` is correct for the function `g` at the centre `x₀` and at the point `x`, where
`d` is the derivative of `g` at `x`: the first ball contains `g x₀`, the second `g x`, the third `d`, each if its
flag holds, and the flag of the third implies that `g` has the derivative `d` at `x`.

`Ex.deval ρ ρ' e` is the derivative of the expression `e`, for the values `ρ` and the derivatives `ρ'` of the
variables. `Ex.jet_sound`: if the jets of the variables are correct for functions `ρ i` with the derivatives
`ρ' i`, then the jet of an expression is correct for the function that the expression names, with the derivative
`Ex.deval`. `jetProg_sound`: the same for a list of expressions that use the earlier ones as variables.
-/

@[expose] public section

namespace CAP.Interval

/-! ## Flags -/

theorem fneg_flag {B : ℕ} {x : ℕ × ℕ × Bool} (h : (fneg B x).2.2 = true) : x.2.2 = true := (fsub_flag h).2

theorem zero_fenc (p B : ℕ) : FEnc p B (B, 0, true) 0 := by
  intro _
  show |(0 : ℝ) * 2 ^ p - ((B : ℝ) - B)| ≤ ((0 : ℕ) : ℝ)
  simp

theorem fneg_sound {p B : ℕ} {x : ℕ × ℕ × Bool} {v : ℝ} (hx : FEnc p B x v) : FEnc p B (fneg B x) (-v) := by
  have h := fsub_sound (zero_fenc p B) hx
  rwa [zero_sub] at h

/-! ## Correct jets -/

/-- The jet `J` is correct for the function `g` at the centre `x₀` and at the point `x`, with the derivative `d`
at `x`. -/
def JetOK (p B : ℕ) (J : Jet) (g : ℝ → ℝ) (d x₀ x : ℝ) : Prop :=
  FEnc p B J.1 (g x₀) ∧ FEnc p B J.2.1 (g x) ∧ (J.2.2.2.2 = true → HasDerivAt g d x) ∧ FEnc p B J.2.2 d

theorem JetOK.bad {p B : ℕ} {g : ℝ → ℝ} {d x₀ x : ℝ} : JetOK p B badJ g d x₀ x := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> exact absurd (show false = true from h) (by decide)

theorem JetOK.const {p B : ℕ} {c : ℕ × ℕ × Bool} {v : ℝ} (hc : FEnc p B c v) (x₀ x : ℝ) :
    JetOK p B (cjet B c) (fun _ => v) 0 x₀ x :=
  ⟨hc, hc, fun _ => hasDerivAt_const x v, zero_fenc p B⟩

theorem JetOK.add {p B : ℕ} {J K : Jet} {g h : ℝ → ℝ} {d e x₀ x : ℝ} (hJ : JetOK p B J g d x₀ x)
    (hK : JetOK p B K h e x₀ x) :
    JetOK p B (fadd B J.1 K.1, fadd B J.2.1 K.2.1, fadd B J.2.2 K.2.2) (fun y => g y + h y) (d + e) x₀ x := by
  refine ⟨fadd_sound hJ.1 hK.1, fadd_sound hJ.2.1 hK.2.1, fun hf => ?_, fadd_sound hJ.2.2.2 hK.2.2.2⟩
  obtain ⟨f1, f2⟩ := fadd_flag hf
  exact (hJ.2.2.1 f1).add (hK.2.2.1 f2)

theorem JetOK.sub {p B : ℕ} {J K : Jet} {g h : ℝ → ℝ} {d e x₀ x : ℝ} (hJ : JetOK p B J g d x₀ x)
    (hK : JetOK p B K h e x₀ x) :
    JetOK p B (fsub B J.1 K.1, fsub B J.2.1 K.2.1, fsub B J.2.2 K.2.2) (fun y => g y - h y) (d - e) x₀ x := by
  refine ⟨fsub_sound hJ.1 hK.1, fsub_sound hJ.2.1 hK.2.1, fun hf => ?_, fsub_sound hJ.2.2.2 hK.2.2.2⟩
  obtain ⟨f1, f2⟩ := fsub_flag hf
  exact (hJ.2.2.1 f1).sub (hK.2.2.1 f2)

theorem JetOK.mul {p B : ℕ} {J K : Jet} {g h : ℝ → ℝ} {d e x₀ x : ℝ} (hJ : JetOK p B J g d x₀ x)
    (hK : JetOK p B K h e x₀ x) :
    JetOK p B (jmul p B J K) (fun y => g y * h y) (d * h x + g x * e) x₀ x := by
  refine ⟨fmul_sound hJ.1 hK.1, fmul_sound hJ.2.1 hK.2.1, fun hf => ?_,
    fadd_sound (fmul_sound hJ.2.2.2 hK.2.1) (fmul_sound hJ.2.1 hK.2.2.2)⟩
  obtain ⟨f1, f2⟩ := fadd_flag hf
  exact (hJ.2.2.1 (fmul_flag f1).1).mul (hK.2.2.1 (fmul_flag f2).2)

theorem JetOK.inv {p B : ℕ} {K : Jet} {h : ℝ → ℝ} {e x₀ x : ℝ} (hK : JetOK p B K h e x₀ x) :
    JetOK p B (jinv p B K) (fun y => (h y)⁻¹) (-(e * ((h x)⁻¹ * (h x)⁻¹))) x₀ x := by
  refine ⟨finv_sound hK.1, finv_sound hK.2.1, fun hf => ?_,
    fneg_sound (fmul_sound hK.2.2.2 (fmul_sound (finv_sound hK.2.1) (finv_sound hK.2.1)))⟩
  have f1 := fmul_flag (fneg_flag hf)
  have hne : h x ≠ 0 := finv_ne_zero hK.2.1 (fmul_flag f1.2).1
  refine ((hK.2.2.1 f1.1).inv hne).congr_deriv ?_
  field_simp

theorem JetOK.pow {p B : ℕ} {J : Jet} {g : ℝ → ℝ} {d x₀ x : ℝ} (hJ : JetOK p B J g d x₀ x) (n : ℕ) :
    JetOK p B (fpow p B J.1 n, fpow p B J.2.1 n, fmul p B (fmul p B (natB p B n) (fpow p B J.2.1 (Nat.pred n))) J.2.2)
      (fun y => g y ^ n) ((n : ℝ) * g x ^ (n - 1) * d) x₀ x := by
  refine ⟨fpow_sound hJ.1 n, fpow_sound hJ.2.1 n, fun hf => ?_,
    fmul_sound (fmul_sound (natB_sound p B n) (fpow_sound hJ.2.1 (Nat.pred n))) hJ.2.2.2⟩
  exact (hJ.2.2.1 (fmul_flag hf).2).pow n

theorem JetOK.cos {p B T : ℕ} {J : Jet} {g : ℝ → ℝ} {d x₀ x : ℝ} (hJ : JetOK p B J g d x₀ x) :
    JetOK p B (fcosA p B T J.1, fcosA p B T J.2.1, fneg B (fmul p B (fsinA p B T J.2.1) J.2.2))
      (fun y => Real.cos (g y)) (-(Real.sin (g x) * d)) x₀ x := by
  refine ⟨fcosA_sound hJ.1, fcosA_sound hJ.2.1, fun hf => ?_, fneg_sound (fmul_sound (fsinA_sound hJ.2.1) hJ.2.2.2)⟩
  refine ((hJ.2.2.1 (fmul_flag (fneg_flag hf)).2).cos).congr_deriv ?_
  ring

theorem JetOK.sin {p B T : ℕ} {J : Jet} {g : ℝ → ℝ} {d x₀ x : ℝ} (hJ : JetOK p B J g d x₀ x) :
    JetOK p B (fsinA p B T J.1, fsinA p B T J.2.1, fmul p B (fcosA p B T J.2.1) J.2.2)
      (fun y => Real.sin (g y)) (Real.cos (g x) * d) x₀ x :=
  ⟨fsinA_sound hJ.1, fsinA_sound hJ.2.1, fun hf => (hJ.2.2.1 (fmul_flag hf).2).sin,
    fmul_sound (fcosA_sound hJ.2.1) hJ.2.2.2⟩

theorem JetOK.expn {p B : ℕ} {J : Jet} {g : ℝ → ℝ} {d x₀ x : ℝ} (hJ : JetOK p B J g d x₀ x) :
    JetOK p B (fexpnA p B J.1, fexpnA p B J.2.1, fneg B (fmul p B (fexpnA p B J.2.1) J.2.2))
      (fun y => Real.exp (-(g y))) (-(Real.exp (-(g x)) * d)) x₀ x := by
  refine ⟨fexpnA_sound hJ.1, fexpnA_sound hJ.2.1, fun hf => ?_, fneg_sound (fmul_sound (fexpnA_sound hJ.2.1) hJ.2.2.2)⟩
  refine (((hJ.2.2.1 (fmul_flag (fneg_flag hf)).2).neg).exp).congr_deriv ?_
  simp only [Pi.neg_apply]
  ring

/-! ## The derivative of an expression -/

/-- The derivative of an expression, for the values `ρ` and the derivatives `ρ'` of the variables. Square roots,
maxima, logarithms and inverse sines have the value `0` here; their jets have no flags. -/
noncomputable def Ex.deval (ρ ρ' : ℕ → ℝ) : Ex → ℝ
  | .var i => ρ' i
  | .nat _ => 0
  | .rat _ _ => 0
  | .pi => 0
  | .fact _ => 0
  | .add a b => a.deval ρ ρ' + b.deval ρ ρ'
  | .sub a b => a.deval ρ ρ' - b.deval ρ ρ'
  | .mul a b => a.deval ρ ρ' * b.eval ρ + a.eval ρ * b.deval ρ ρ'
  | .div a b => a.deval ρ ρ' * (b.eval ρ)⁻¹ + a.eval ρ * (-(b.deval ρ ρ' * ((b.eval ρ)⁻¹ * (b.eval ρ)⁻¹)))
  | .pow a n => (n : ℝ) * a.eval ρ ^ (n - 1) * a.deval ρ ρ'
  | .sqrt _ _ => 0
  | .cos a => -(Real.sin (a.eval ρ) * a.deval ρ ρ')
  | .sin a => Real.cos (a.eval ρ) * a.deval ρ ρ'
  | .max _ _ => 0
  | .e => 0
  | .log _ _ => 0
  | .asin _ _ _ => 0
  | .expn a => -(Real.exp (-(a.eval ρ)) * a.deval ρ ρ')

/-- **Soundness of the jet of an expression.** -/
theorem Ex.jet_sound {p B T : ℕ} {env : List Jet} {ρ ρ' : ℕ → ℝ → ℝ} {x₀ x : ℝ}
    (hρ : ∀ i, JetOK p B (nthJ env i) (ρ i) (ρ' i x) x₀ x) : ∀ t : Ex,
    JetOK p B (t.jet p B T env) (fun y => t.eval (fun i => ρ i y))
      (t.deval (fun i => ρ i x) (fun i => ρ' i x)) x₀ x := by
  intro t
  induction t with
  | var i => exact hρ i
  | nat n => exact JetOK.const (natB_sound p B n) x₀ x
  | rat a d => exact JetOK.const (ratB_sound p B a d) x₀ x
  | pi => exact JetOK.const (piB_sound p B) x₀ x
  | fact n =>
    have e : ((factN n : ℕ) : ℝ) = (n.factorial : ℝ) := by rw [factN_eq]
    have h := natB_sound p B (factN n)
    rw [e] at h
    exact JetOK.const h x₀ x
  | add a b iha ihb => exact iha.add ihb
  | sub a b iha ihb => exact iha.sub ihb
  | mul a b iha ihb => exact iha.mul ihb
  | div a b iha ihb =>
    have h := iha.mul ihb.inv
    exact h
  | pow a n ih => exact ih.pow n
  | sqrt a t ih => exact JetOK.bad
  | cos a ih => exact ih.cos
  | sin a ih => exact ih.sin
  | max a b iha ihb => exact JetOK.bad
  | e => exact JetOK.const (eB_sound p B) x₀ x
  | log a N ih => exact JetOK.bad
  | asin a w ρ ih => exact JetOK.bad
  | expn a ih => exact ih.expn

/-! ## Lists of expressions -/

theorem nthJ_nil (i : ℕ) : nthJ [] i = badJ := rfl

theorem nthJ_cons_zero (x : Jet) (l : List Jet) : nthJ (x :: l) 0 = x := rfl

theorem nthJ_cons_succ (x : Jet) (l : List Jet) (i : ℕ) : nthJ (x :: l) (i + 1) = nthJ l i := rfl

theorem snocJ_nil (x : Jet) : snocJ [] x = [x] := rfl

theorem snocJ_cons (y : Jet) (l : List Jet) (x : Jet) : snocJ (y :: l) x = y :: snocJ l x := rfl

theorem length_snocJ (l : List Jet) (x : Jet) : (snocJ l x).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons y l ih => rw [snocJ_cons, List.length_cons, List.length_cons, ih]

/-- The entries of a list with one more entry behind it. -/
theorem nthJ_snocJ (x : Jet) : ∀ (l : List Jet) (i : ℕ),
    nthJ (snocJ l x) i = if i < l.length then nthJ l i else if i = l.length then x else badJ := by
  intro l
  induction l with
  | nil =>
    intro i
    cases i with
    | zero => rfl
    | succ j => rfl
  | cons y l ih =>
    intro i
    cases i with
    | zero => rfl
    | succ j =>
      rw [snocJ_cons, nthJ_cons_succ, ih j, nthJ_cons_succ, List.length_cons]
      simp only [Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]

theorem jetProg_nil (p B T : ℕ) (env : List Jet) : jetProg p B T [] env = env := rfl

theorem jetProg_cons (p B T : ℕ) (t : Ex) (l : List Ex) (env : List Jet) :
    jetProg p B T (t :: l) env = jetProg p B T l (snocJ env (t.jet p B T env)) := rfl

/-- The functions of a list of expressions that use the earlier ones as variables: the variable `i` below `n`
is `ρ i`, and the variable `n + k` is the expression `k` of the list. -/
noncomputable def progFun : List Ex → ℕ → (ℕ → ℝ → ℝ) → ℕ → ℝ → ℝ
  | [], _, ρ => ρ
  | t :: l, n, ρ => progFun l (n + 1) (fun i => if i = n then fun y => t.eval (fun j => ρ j y) else ρ i)

/-- The derivatives of the functions of `progFun`. -/
noncomputable def progDer : List Ex → ℕ → (ℕ → ℝ → ℝ) → (ℕ → ℝ → ℝ) → ℕ → ℝ → ℝ
  | [], _, _, ρ' => ρ'
  | t :: l, n, ρ, ρ' => progDer l (n + 1) (fun i => if i = n then fun y => t.eval (fun j => ρ j y) else ρ i)
      (fun i => if i = n then fun y => t.deval (fun j => ρ j y) (fun j => ρ' j y) else ρ' i)

/-- **Soundness of the jets of a list of expressions.** -/
theorem jetProg_sound {p B T : ℕ} {x₀ x : ℝ} : ∀ (l : List Ex) (env : List Jet) (ρ ρ' : ℕ → ℝ → ℝ),
    (∀ i, JetOK p B (nthJ env i) (ρ i) (ρ' i x) x₀ x) →
    ∀ i, JetOK p B (nthJ (jetProg p B T l env) i) (progFun l env.length ρ i)
      (progDer l env.length ρ ρ' i x) x₀ x := by
  intro l
  induction l with
  | nil => intro env ρ ρ' h i; exact h i
  | cons t l ih =>
    intro env ρ ρ' h i
    rw [jetProg_cons]
    have key := ih (snocJ env (t.jet p B T env))
      (fun i => if i = env.length then fun y => t.eval (fun j => ρ j y) else ρ i)
      (fun i => if i = env.length then fun y => t.deval (fun j => ρ j y) (fun j => ρ' j y) else ρ' i) ?_ i
    · rw [length_snocJ] at key
      exact key
    · intro j
      rw [nthJ_snocJ]
      by_cases h1 : j < env.length
      · rw [if_pos h1, if_neg (Nat.ne_of_lt h1), if_neg (Nat.ne_of_lt h1)]
        exact h j
      · rw [if_neg h1]
        by_cases h2 : j = env.length
        · rw [if_pos h2, if_pos h2, if_pos h2]
          exact Ex.jet_sound h t
        · rw [if_neg h2]
          exact JetOK.bad

end CAP.Interval
