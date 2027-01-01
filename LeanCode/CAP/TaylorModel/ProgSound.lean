module

public import CAP.TaylorModel.Prog
public import CAP.TaylorModel.TrigSound
public import CAP.TaylorModel.CellsSound
public import CAP.Interval.IntegralSound

/-!
# E19, integrals by Taylor models: soundness of the models of a list of expressions

* `Ex.tm_sound`: if the models of the variables enclose functions `ρ i` on `[-1, 1]`, then the model of an
  expression encloses the function `t ↦ e.eval (ρ · t)`. A model counts only if its flag holds.
* `tmProg_sound`: the models of a list of expressions enclose the functions `progFun` of the list, composed with
  the map `φ` from `[-1, 1]` onto the cell.
* `lastT_ok`: on the cell `[lo / den, hi / den]` the last model encloses `t ↦ lastFun prog (φ t)` with
  `φ t = (lo + hi) / (2 den) + (hi - lo) / (2 den) t`.
-/

@[expose] public section

namespace CAP.TaylorModel

open CAP.Interval (Ex factN progFun lastFun)

variable {N S B W : ℕ}

/-! ## Lists of models -/

theorem nthT_nil (i : ℕ) : nthT [] i = badTM := rfl

theorem nthT_cons_zero (x : TM) (l : List TM) : nthT (x :: l) 0 = x := rfl

theorem nthT_cons_succ (x : TM) (l : List TM) (i : ℕ) : nthT (x :: l) (i + 1) = nthT l i := rfl

theorem snocT_nil (x : TM) : snocT [] x = [x] := rfl

theorem snocT_cons (y : TM) (l : List TM) (x : TM) : snocT (y :: l) x = y :: snocT l x := rfl

theorem length_snocT (l : List TM) (x : TM) : (snocT l x).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons y l ih => rw [snocT_cons, List.length_cons, List.length_cons, ih]

/-- The entries of a list with one more entry behind it. -/
theorem nthT_snocT (x : TM) : ∀ (l : List TM) (i : ℕ),
    nthT (snocT l x) i = if i < l.length then nthT l i else if i = l.length then x else badTM := by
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
      rw [snocT_cons, nthT_cons_succ, ih j, nthT_cons_succ, List.length_cons]
      simp only [Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]

theorem tmProg_nil (c : Ctx) (p : TPar) (env : List TM) : tmProg c p [] env = env := rfl

theorem tmProg_cons (c : Ctx) (p : TPar) (t : Ex) (l : List Ex) (env : List TM) :
    tmProg c p (t :: l) env = tmProg c p l (snocT env (t.tm c p env)) := rfl

theorem length_tmProg (c : Ctx) (p : TPar) : ∀ (l : List Ex) (env : List TM),
    (tmProg c p l env).length = env.length + l.length := by
  intro l
  induction l with
  | nil => intro env; rfl
  | cons t l ih =>
    intro env
    rw [tmProg_cons, ih, length_snocT, List.length_cons]
    omega

theorem lastT_eq_nthT : ∀ (l : List TM), lastT l = nthT l (l.length - 1) := by
  intro l
  induction l with
  | nil => rfl
  | cons x t ih =>
    cases t with
    | nil => rfl
    | cons y t =>
      show lastT (y :: t) = nthT (x :: y :: t) ((y :: t).length)
      rw [ih]
      rfl

/-! ## The operations -/

theorem const_exact (S n : ℕ) :
    |(n : ℝ) - (if false then -((n * 2 ^ S : ℕ) : ℝ) else ((n * 2 ^ S : ℕ) : ℝ)) / 2 ^ S|
      ≤ ((0 : ℕ) : ℝ) / 2 ^ S := by
  have h2S : (2 : ℝ) ^ S ≠ 0 := by positivity
  have e : (((n * 2 ^ S : ℕ) : ℝ)) / 2 ^ S = n := by
    push_cast
    rw [mul_div_assoc, div_self h2S, mul_one]
  rw [if_neg Bool.false_ne_true, e, sub_self, abs_zero]
  positivity

theorem divN_ok {c : Ctx} {k tol : ℕ} {F D : TM} (h : (divN c k tol F D).ok = true) :
    F.ok = true ∧ D.ok = true := by
  have h1 := mul_ok (show (mul c F (invN c k tol D)).ok = true from h)
  have h2 := recip_ok (show (recip c D (newton c D tol k (inv0 c D))).ok = true from h1.2)
  exact ⟨h1.1, (mul_ok h2.2).2⟩

theorem powT_zero (c : Ctx) (A : TM) : powT c A 0 = constTM c false c.twoS 0 := rfl

theorem powT_one (c : Ctx) (A : TM) : powT c A 1 = A := rfl

theorem powT_succ_succ (c : Ctx) (A : TM) (n : ℕ) : powT c A (n + 2) = mul c (powT c A (n + 1)) A := rfl

/-- **Soundness of the power.** The model of the base counts only if the exponent is positive. -/
theorem powT_sound (hg : Good N S B W) {A : TM} {f : ℝ → ℝ} (hA : A.ok = true → Encl (mkCtx N S B W) A f) :
    ∀ n : ℕ, (powT (mkCtx N S B W) A n).ok = true →
      Encl (mkCtx N S B W) (powT (mkCtx N S B W) A n) (fun t => f t ^ n) := by
  intro n
  cases n with
  | zero =>
    intro hok
    rw [powT_zero] at hok ⊢
    exact (constTM_sound hg false (2 ^ S) 0 (1 : ℝ) (by simp) hok).congr (fun t _ => (pow_zero _).symm)
  | succ n =>
    induction n with
    | zero =>
      intro hok
      rw [powT_one] at hok ⊢
      exact (hA hok).congr (fun t _ => (pow_one _).symm)
    | succ n ih =>
      intro hok
      rw [powT_succ_succ] at hok ⊢
      have h1 := mul_ok hok
      exact (mul_sound hg (ih h1.1) (hA h1.2) hok).congr (fun t _ => (pow_succ (f t) (n + 1)).symm)

/-! ## The model of an expression -/

/-- **Soundness of the model of an expression.** -/
theorem _root_.CAP.Interval.Ex.tm_sound (hg : Good N S B W) {p : TPar}
    (hπ : |Real.pi - (p.piM : ℝ) / 2 ^ S| ≤ (p.piD : ℝ) / 2 ^ S) {env : List TM} {ρ : ℕ → ℝ → ℝ}
    (henv : ∀ i, (nthT env i).ok = true → Encl (mkCtx N S B W) (nthT env i) (ρ i)) :
    ∀ x : Ex, (x.tm (mkCtx N S B W) p env).ok = true →
      Encl (mkCtx N S B W) (x.tm (mkCtx N S B W) p env) (fun t => x.eval (fun j => ρ j t)) := by
  intro x
  induction x with
  | var i => exact henv i
  | nat n =>
    intro hok
    exact constTM_sound hg false (n * 2 ^ S) 0 (n : ℝ) (const_exact S n) hok
  | rat a d =>
    intro hok
    have h := constTM_sound hg false (ratMag (mkCtx N S B W) a d) 1 (qval (false, a, d))
      (ratMag_err (false, a, d)) hok
    refine h.congr (fun t _ => ?_)
    show qval (false, a, d) = (a : ℝ) / d
    simp [qval]
  | pi =>
    intro hok
    refine constTM_sound hg false p.piM p.piD Real.pi ?_ hok
    rw [if_neg Bool.false_ne_true]
    exact hπ
  | fact n =>
    intro hok
    have h := constTM_sound hg false (factN n * 2 ^ S) 0 ((factN n : ℕ) : ℝ) (const_exact S (factN n)) hok
    refine h.congr (fun t _ => ?_)
    show ((factN n : ℕ) : ℝ) = (n.factorial : ℝ)
    rw [CAP.Interval.factN_eq]
  | add a b iha ihb =>
    intro hok
    have h1 : (add (mkCtx N S B W) (a.tm (mkCtx N S B W) p env) (b.tm (mkCtx N S B W) p env)).ok = true := hok
    have h2 := add_ok h1
    exact refresh_sound hg (add_sound (iha h2.1) (ihb h2.2) h1)
  | sub a b iha ihb =>
    intro hok
    have h1 : (add (mkCtx N S B W) (a.tm (mkCtx N S B W) p env)
        (neg (mkCtx N S B W) (b.tm (mkCtx N S B W) p env))).ok = true := hok
    have h2 := add_ok h1
    have hb : (b.tm (mkCtx N S B W) p env).ok = true := h2.2
    exact (refresh_sound hg (add_sound (iha h2.1) (neg_sound (ihb hb)) h1)).congr
      (fun t _ => (sub_eq_add_neg _ _).symm)
  | mul a b iha ihb =>
    intro hok
    have h1 : (mul (mkCtx N S B W) (a.tm (mkCtx N S B W) p env) (b.tm (mkCtx N S B W) p env)).ok = true := hok
    have h2 := mul_ok h1
    exact refresh_sound hg (mul_sound hg (iha h2.1) (ihb h2.2) h1)
  | div a b iha ihb =>
    intro hok
    have h1 : (divN (mkCtx N S B W) p.kN p.tol (a.tm (mkCtx N S B W) p env)
        (b.tm (mkCtx N S B W) p env)).ok = true := hok
    have h2 := divN_ok h1
    exact refresh_sound hg (divN_sound hg (iha h2.1) (ihb h2.2) p.kN p.tol h1).2
  | pow a n ih =>
    intro hok
    have h1 : (powT (mkCtx N S B W) (a.tm (mkCtx N S B W) p env) n).ok = true := hok
    exact refresh_sound hg (powT_sound hg ih n h1)
  | sqrt a t ih =>
    intro hok
    exact absurd hok Bool.false_ne_true
  | cos a ih =>
    intro hok
    have h1 : (cosTM (mkCtx N S B W) p.nT (a.tm (mkCtx N S B W) p env)).ok = true := hok
    exact refresh_sound hg (cosTM_sound hg (ih (cosTM_ok h1)) p.nT h1)
  | sin a ih =>
    intro hok
    have h1 : (sinTM (mkCtx N S B W) p.nT (a.tm (mkCtx N S B W) p env)).ok = true := hok
    exact refresh_sound hg (sinTM_sound hg (ih (sinTM_ok h1)) p.nT h1)
  | max a b iha ihb =>
    intro hok
    exact absurd hok Bool.false_ne_true
  | e =>
    intro hok
    exact absurd hok Bool.false_ne_true
  | log a n ih =>
    intro hok
    exact absurd hok Bool.false_ne_true
  | asin a w r ih =>
    intro hok
    exact absurd hok Bool.false_ne_true
  | expn a ih =>
    intro hok
    have h1 : (expTM (mkCtx N S B W) p.nE p.jE (neg (mkCtx N S B W) (a.tm (mkCtx N S B W) p env))).ok = true :=
      hok
    have ha : (a.tm (mkCtx N S B W) p env).ok = true := (expTM_ok h1).2.1
    exact refresh_sound hg (expTM_sound hg (neg_sound (ih ha)) p.nE p.jE h1)

/-! ## Lists of expressions -/

/-- **Soundness of the models of a list of expressions**, on a cell that is the image of `[-1, 1]` under `φ`. -/
theorem tmProg_sound (hg : Good N S B W) {p : TPar}
    (hπ : |Real.pi - (p.piM : ℝ) / 2 ^ S| ≤ (p.piD : ℝ) / 2 ^ S) (φ : ℝ → ℝ) :
    ∀ (l : List Ex) (env : List TM) (ρ : ℕ → ℝ → ℝ),
      (∀ i, (nthT env i).ok = true → Encl (mkCtx N S B W) (nthT env i) (fun t => ρ i (φ t))) →
      ∀ i, (nthT (tmProg (mkCtx N S B W) p l env) i).ok = true →
        Encl (mkCtx N S B W) (nthT (tmProg (mkCtx N S B W) p l env) i)
          (fun t => progFun l env.length ρ i (φ t)) := by
  intro l
  induction l with
  | nil => intro env ρ h i; exact h i
  | cons t l ih =>
    intro env ρ h i
    rw [tmProg_cons]
    have key := ih (snocT env (t.tm (mkCtx N S B W) p env))
      (fun i => if i = env.length then fun y => t.eval (fun j => ρ j y) else ρ i) ?_ i
    · rw [length_snocT] at key
      exact key
    · intro j
      rw [nthT_snocT]
      by_cases h1 : j < env.length
      · rw [if_pos h1, if_neg (Nat.ne_of_lt h1)]
        exact h j
      · rw [if_neg h1]
        by_cases h2 : j = env.length
        · rw [if_pos h2, if_pos h2]
          exact Ex.tm_sound hg hπ (ρ := fun j y => ρ j (φ y)) h t
        · rw [if_neg h2]
          intro hbad
          exact absurd hbad Bool.false_ne_true

/-- The model of the variable on a cell. -/
theorem cell_env (hg : Good N S B W) (hN : 1 ≤ N) (den lo hi : ℕ) (hlh : lo ≤ hi) (i : ℕ) :
    (nthT [cellTM (mkCtx N S B W) den lo hi] i).ok = true →
      Encl (mkCtx N S B W) (nthT [cellTM (mkCtx N S B W) den lo hi] i)
        (fun t => (fun (_ : ℕ) (y : ℝ) => y) i
          (((lo : ℝ) + hi) / (2 * den) + ((hi : ℝ) - lo) / (2 * den) * t)) := by
  cases i with
  | zero =>
    intro hok
    exact cellTM_sound hg hN den lo hi hlh hok
  | succ j =>
    intro hok
    exact absurd hok Bool.false_ne_true

/-- **The model of the last expression on a cell** encloses `lastFun prog` on the cell. -/
theorem lastT_ok (hg : Good N S B W) (hN : 1 ≤ N) {p : TPar}
    (hπ : |Real.pi - (p.piM : ℝ) / 2 ^ S| ≤ (p.piD : ℝ) / 2 ^ S) (prog : List Ex) (den lo hi : ℕ)
    (hlh : lo ≤ hi)
    (hok : (lastT (tmProg (mkCtx N S B W) p prog [cellTM (mkCtx N S B W) den lo hi])).ok = true) :
    Encl (mkCtx N S B W) (lastT (tmProg (mkCtx N S B W) p prog [cellTM (mkCtx N S B W) den lo hi]))
      (fun t => lastFun prog (((lo : ℝ) + hi) / (2 * den) + ((hi : ℝ) - lo) / (2 * den) * t)) := by
  have e : [cellTM (mkCtx N S B W) den lo hi].length + prog.length - 1 = prog.length := by
    rw [List.length_singleton]
    omega
  rw [lastT_eq_nthT, length_tmProg, e] at hok ⊢
  exact tmProg_sound hg hπ _ prog [cellTM (mkCtx N S B W) den lo hi] (fun _ y => y)
    (cell_env hg hN den lo hi hlh) prog.length hok

end CAP.TaylorModel
