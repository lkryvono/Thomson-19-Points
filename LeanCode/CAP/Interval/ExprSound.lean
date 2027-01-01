module

public import CAP.Interval.ElemSound
public import CAP.Interval.ExpSound
public import CAP.Interval.Expr

/-!
# E6, interval arithmetic: expressions with balls, soundness

`Ex.eval ρ e` is the real number of the expression `e` for the values `ρ` of the variables. `Ex.ball_sound`: if
the values of the variables lie in their balls, the value of an expression lies in its ball. `ltB_sound`: an
inequality that the test accepts holds.
-/

@[expose] public section

namespace CAP.Interval

/-- The real number of an expression. -/
noncomputable def Ex.eval (ρ : ℕ → ℝ) : Ex → ℝ
  | .var i => ρ i
  | .nat n => (n : ℝ)
  | .rat a d => (a : ℝ) / (d : ℝ)
  | .pi => Real.pi
  | .fact n => (n.factorial : ℝ)
  | .add a b => a.eval ρ + b.eval ρ
  | .sub a b => a.eval ρ - b.eval ρ
  | .mul a b => a.eval ρ * b.eval ρ
  | .div a b => a.eval ρ / b.eval ρ
  | .pow a n => a.eval ρ ^ n
  | .sqrt a _ => Real.sqrt (a.eval ρ)
  | .cos a => Real.cos (a.eval ρ)
  | .sin a => Real.sin (a.eval ρ)
  | .max a b => Max.max (a.eval ρ) (b.eval ρ)
  | .e => Real.exp 1
  | .log a _ => Real.log (a.eval ρ)
  | .asin a _ _ => Real.arcsin (a.eval ρ)
  | .expn a => Real.exp (-(a.eval ρ))

theorem factN_eq (n : ℕ) : factN n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (n + 1) * factN n = (n + 1).factorial
    rw [ih, Nat.factorial_succ]

theorem fpow_sound {p B : ℕ} {x : ℕ × ℕ × Bool} {v : ℝ} (hx : FEnc p B x v) :
    ∀ n : ℕ, FEnc p B (fpow p B x n) (v ^ n) := by
  intro n
  induction n with
  | zero =>
    have := natB_sound p B 1
    rw [Nat.cast_one] at this
    rw [pow_zero]
    exact this
  | succ n ih =>
    rw [pow_succ]
    exact fmul_sound ih hx

/-- **Soundness of the ball of an expression.** -/
theorem Ex.ball_sound {p B T : ℕ} {env : List (ℕ × ℕ × Bool)} {ρ : ℕ → ℝ}
    (hρ : ∀ i, FEnc p B (nthB env i) (ρ i)) : ∀ t : Ex, FEnc p B (t.ball p B T env) (t.eval ρ) := by
  intro t
  induction t with
  | var i => exact hρ i
  | nat n => exact natB_sound p B n
  | rat a d => exact ratB_sound p B a d
  | pi => exact piB_sound p B
  | fact n =>
    show FEnc p B (natB p B (factN n)) (n.factorial : ℝ)
    rw [factN_eq]
    exact natB_sound p B n.factorial
  | add a b iha ihb => exact fadd_sound iha ihb
  | sub a b iha ihb => exact fsub_sound iha ihb
  | mul a b iha ihb => exact fmul_sound iha ihb
  | div a b iha ihb =>
    show FEnc p B (fmul p B (a.ball p B T env) (finv p B (b.ball p B T env))) (a.eval ρ / b.eval ρ)
    rw [div_eq_mul_inv]
    exact fmul_sound iha (finv_sound ihb)
  | pow a n ih => exact fpow_sound ih n
  | sqrt a t ih => exact fsqrt_sound ih
  | cos a ih => exact fcosA_sound ih
  | sin a ih => exact fsinA_sound ih
  | max a b iha ihb => exact fmax_sound iha ihb
  | e => exact eB_sound p B
  | log a N ih => exact flog_sound ih
  | asin a w ρ ih => exact fasin_sound ih
  | expn a ih => exact fexpnA_sound ih

/-- **Soundness of the test of an inequality.** -/
theorem ltB_sound {p B T : ℕ} {env : List (ℕ × ℕ × Bool)} {ρ : ℕ → ℝ}
    (hρ : ∀ i, FEnc p B (nthB env i) (ρ i)) {e₁ e₂ : Ex} (h : ltB p B T env e₁ e₂ = true) :
    e₁.eval ρ < e₂.eval ρ := by
  have := posB_sound (fsub_sound (Ex.ball_sound (T := T) hρ e₂) (Ex.ball_sound (T := T) hρ e₁)) h
  linarith

/-- The balls of the variables for one variable. -/
theorem env_one {p B : ℕ} {x : ℕ × ℕ × Bool} {v : ℝ} (hx : FEnc p B x v) (ρ : ℕ → ℝ) (h0 : ρ 0 = v) :
    ∀ i, FEnc p B (nthB [x] i) (ρ i) := by
  intro i
  cases i with
  | zero => rw [h0]; exact hx
  | succ j => intro hf; cases hf

/-- **An inequality between two expressions in one variable on an interval**, from a chain of boxes: if `coverB`
accepts the boxes for the positions from `lo` to `hi`, the inequality holds at every `x` with a position
`x 2 ^ p + B` between them. -/
theorem ltCover_sound {p B T : ℕ} {e₁ e₂ : Ex} {l : List (ℕ × ℕ)} {lo hi : ℕ}
    (h : coverB (ltBoxB p B T e₁ e₂) l lo hi = true) (x : ℝ) (h1 : (lo : ℝ) ≤ x * 2 ^ p + B)
    (h2 : x * 2 ^ p + B ≤ hi) : e₁.eval (fun _ => x) < e₂.eval (fun _ => x) := by
  obtain ⟨y, _, hy1, hy2⟩ := coverB_sound h (x * 2 ^ p + B) h1 h2
  have henc : FEnc p B (y.1, y.2, true) x := FEnc.of_enc (enc_of_box hy2)
  exact ltB_sound (env_one henc (fun _ => x) rfl) hy1

/-- No variables. -/
theorem env_nil (p B : ℕ) (ρ : ℕ → ℝ) : ∀ i, FEnc p B (nthB [] i) (ρ i) := by
  intro i hf
  cases hf

end CAP.Interval
