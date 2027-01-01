module

public import CAP.Interval.Expr

/-!
# E6 and E19: jets of expressions (`Init` only)

**Statement.** For an expression in one variable and a box of the variable: a ball for the value at the centre of
the box, a ball for the values on the box, and a ball for the derivative on the box. With these three, the
integral of the function over the box lies within `ρ² · (radius of the derivative)` of `2ρ · (value at the
centre)`, for the half length `ρ` of the box (`CAP/Interval/JetSound.lean`).

A *jet* is the triple of these balls, each with its flag. `Ex.jet` computes the jet of an expression by
recursion over the term, from the jets of the variables: the rules of the derivative of a sum, a product, a
quotient, a power, the cosine, the sine and `exp (-a)`. Square roots, maxima, logarithms and inverse sines have
no jet: all their flags are false. A flag of a derivative that holds includes the flags of everything that the
rule of the derivative uses, so that it implies that the function is differentiable on the box.

`jetProg` computes the jets of a list of expressions, each of which may use the variables and the expressions
before it as further variables: a subexpression that occurs several times is evaluated once.

The functions are bit-exact with `certgen/series.py` (`ex_jet`, `jet_prog`), which was written first.
-/

@[expose] public section

namespace CAP.Interval

/-- A jet: the balls of the value at the centre, of the value on the box and of the derivative on the box. -/
abbrev Jet : Type := (Nat × Nat × Bool) × (Nat × Nat × Bool) × (Nat × Nat × Bool)

/-- The jet without flags. -/
def badJ : Jet := ((0, 0, false), (0, 0, false), (0, 0, false))

/-- The negative of a ball. -/
def fneg (B : Nat) (x : Nat × Nat × Bool) : Nat × Nat × Bool := fsub B (B, 0, true) x

/-- The jet of a constant with the ball `c`. -/
def cjet (B : Nat) (c : Nat × Nat × Bool) : Jet := (c, c, (B, 0, true))

/-- The jet of a product. -/
def jmul (p B : Nat) (x y : Jet) : Jet :=
  (fmul p B x.1 y.1, fmul p B x.2.1 y.2.1, fadd B (fmul p B x.2.2 y.2.1) (fmul p B x.2.1 y.2.2))

/-- The jet of a reciprocal. -/
def jinv (p B : Nat) (y : Jet) : Jet :=
  (finv p B y.1, finv p B y.2.1, fneg B (fmul p B y.2.2 (fmul p B (finv p B y.2.1) (finv p B y.2.1))))

/-- Entry `i` of a list of jets, and the jet without flags beyond its end. -/
noncomputable def nthJ (l : List Jet) (i : Nat) : Jet :=
  List.rec (motive := fun _ => Nat → Jet) (fun _ => badJ)
    (fun x _ ih i => Nat.rec (motive := fun _ => Jet) x (fun j _ => ih j) i) l i

/-- The jet of an expression, for the jets `env` of the variables. -/
noncomputable def Ex.jet (p B T : Nat) (env : List Jet) : Ex → Jet :=
  Ex.rec (motive := fun _ => Jet)
    (fun i => nthJ env i) (fun n => cjet B (natB p B n)) (fun a d => cjet B (ratB p B a d)) (cjet B (piB p B))
    (fun n => cjet B (natB p B (factN n)))
    (fun _ _ x y => (fadd B x.1 y.1, fadd B x.2.1 y.2.1, fadd B x.2.2 y.2.2))
    (fun _ _ x y => (fsub B x.1 y.1, fsub B x.2.1 y.2.1, fsub B x.2.2 y.2.2))
    (fun _ _ x y => jmul p B x y)
    (fun _ _ x y => jmul p B x (jinv p B y))
    (fun _ n x => (fpow p B x.1 n, fpow p B x.2.1 n,
      fmul p B (fmul p B (natB p B n) (fpow p B x.2.1 (Nat.pred n))) x.2.2))
    (fun _ _ _ => badJ)
    (fun _ x => (fcosA p B T x.1, fcosA p B T x.2.1, fneg B (fmul p B (fsinA p B T x.2.1) x.2.2)))
    (fun _ x => (fsinA p B T x.1, fsinA p B T x.2.1, fmul p B (fcosA p B T x.2.1) x.2.2))
    (fun _ _ _ _ => badJ) (cjet B (eB p B)) (fun _ _ _ => badJ) (fun _ _ _ _ => badJ)
    (fun _ x => (fexpnA p B x.1, fexpnA p B x.2.1, fneg B (fmul p B (fexpnA p B x.2.1) x.2.2)))

/-- The jet of the variable on the box `(b, r)`. -/
def varJ (p B b r : Nat) : Jet := ((b, 0, true), (b, r, true), natB p B 1)

/-- The list `l` with the entry `x` behind it. -/
noncomputable def snocJ (l : List Jet) (x : Jet) : List Jet :=
  List.rec (motive := fun _ => List Jet) [x] (fun y _ ih => y :: ih) l

/-- The jets of the expressions of the list, each of which may use the variables of `env` and the expressions
before it as further variables; the result is `env` with these jets behind it. -/
noncomputable def jetProg (p B T : Nat) : List Ex → List Jet → List Jet :=
  List.rec (motive := fun _ => List Jet → List Jet) (fun env => env)
    (fun t _ ih env => ih (snocJ env (Ex.jet p B T env t)))

/-- The last entry of a list of jets. -/
noncomputable def lastJ : List Jet → Jet :=
  List.rec (motive := fun _ => Jet) badJ (fun x t ih => List.rec (motive := fun _ => Jet) x (fun _ _ _ => ih) t)

/-! ## The integral over a chain of boxes

A state is `(ok, cur, Sp, Sn, R)`: the boxes so far follow each other without a gap from the first position to
`cur`, and the integral `I` of the last expression of the list over them satisfies
`|I · 4 ^ p - (Sp - Sn)| ≤ R`. -/

/-- One box `(b, r)`: it begins at `cur`, the flags of the value at its centre and of the derivative hold, and it
contributes `2 r` times the value at the centre; the radius grows by `2 r` times the radius of this value and by
`2 r²` times the radius of the derivative on the box. -/
noncomputable def intStep (p B T : Nat) (prog : List Ex) (b r : Nat) (st : Bool × Nat × Nat × Nat × Nat) :
    Bool × Nat × Nat × Nat × Nat :=
  (fun J : Jet =>
    (st.1 && Nat.beq b (Nat.add st.2.1 r) && J.1.2.2 && J.2.2.2.2,
      Nat.add b r,
      Nat.add st.2.2.1 (Nat.mul (Nat.mul 2 r) (Nat.sub J.1.1 B)),
      Nat.add st.2.2.2.1 (Nat.mul (Nat.mul 2 r) (Nat.sub B J.1.1)),
      Nat.add st.2.2.2.2
        (Nat.add (Nat.add (Nat.mul (Nat.mul 2 r) J.1.2.1)
          (Nat.shiftRight (Nat.mul (Nat.mul 2 J.2.2.2.1) (Nat.mul r r)) p)) 1)))
    (lastJ (jetProg p B T prog [varJ p B b r]))

/-- The integral of the last expression of `prog` over the boxes, from the state `st`. -/
noncomputable def intB (p B T : Nat) (prog : List Ex) :
    List (Nat × Nat) → (Bool × Nat × Nat × Nat × Nat) → Bool × Nat × Nat × Nat × Nat :=
  List.rec (motive := fun _ => (Bool × Nat × Nat × Nat × Nat) → Bool × Nat × Nat × Nat × Nat) (fun st => st)
    (fun x _ ih st => ih (intStep p B T prog x.1 x.2 st))

end CAP.Interval
