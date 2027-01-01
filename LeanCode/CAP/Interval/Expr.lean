module

public import CAP.Interval.Elem
public import CAP.Interval.Exp

/-!
# E6, interval arithmetic: expressions with balls (`Init` only)

**Statement.** An inequality `e₁ < e₂` between two expressions in natural numbers, quotients of natural numbers,
factorials, `π`, `e`, variables with given balls, sums, differences, products, quotients, powers, square roots,
cosines, sines, maxima, logarithms, inverse sines and exponentials `exp(-a)`.

An expression is a term of the type `Ex`. `Ex.ball` computes its ball with the operations on balls with flags,
by recursion over the term; a square root carries its witness. `ltB` tests that the ball of `e₂ - e₁` lies above
zero. The checker of `CAP/Interval/Kernel.lean` runs a program with registers; this one is for the short
expressions of a proof by interval analysis, where an inequality is stated and tested term by term.

The functions are bit-exact with `certgen/series.py` (`ex_ball`).
-/

@[expose] public section

namespace CAP.Interval

/-- An expression. -/
inductive Ex where
  /-- the variable `i` -/
  | var (i : Nat)
  /-- a natural number -/
  | nat (n : Nat)
  /-- the quotient `a / d` of natural numbers -/
  | rat (a d : Nat)
  /-- `π` -/
  | pi
  /-- the factorial of `n` -/
  | fact (n : Nat)
  | add (a b : Ex)
  | sub (a b : Ex)
  | mul (a b : Ex)
  | div (a b : Ex)
  /-- the power with the exponent `n` -/
  | pow (a : Ex) (n : Nat)
  /-- the square root, with the witness `t` of `fsqrt` -/
  | sqrt (a : Ex) (t : Nat)
  | cos (a : Ex)
  | sin (a : Ex)
  /-- the maximum -/
  | max (a b : Ex)
  /-- `e` -/
  | e
  /-- the logarithm of a number that is at least `1`, with `N` terms of its series -/
  | log (a : Ex) (N : Nat)
  /-- the inverse sine, with the witness `(w, ρ)` of `fasin` -/
  | asin (a : Ex) (w ρ : Nat)
  /-- `exp (-a)`, for a ball of `a` with a midpoint that is not negative -/
  | expn (a : Ex)

/-- Entry `i` of a list of balls, and a ball without a flag beyond its end. -/
noncomputable def nthB (l : List (Nat × Nat × Bool)) (i : Nat) : Nat × Nat × Bool :=
  List.rec (motive := fun _ => Nat → Nat × Nat × Bool) (fun _ => (0, 0, false))
    (fun x _ ih i => Nat.rec (motive := fun _ => Nat × Nat × Bool) x (fun j _ => ih j) i) l i

/-- The factorial. -/
noncomputable def factN : Nat → Nat := Nat.rec (motive := fun _ => Nat) 1 (fun n ih => Nat.mul (Nat.succ n) ih)

/-- The power of a ball. -/
noncomputable def fpow (p B : Nat) (x : Nat × Nat × Bool) : Nat → Nat × Nat × Bool :=
  Nat.rec (motive := fun _ => Nat × Nat × Bool) (natB p B 1) (fun _ ih => fmul p B ih x)

/-- The ball of an expression, for the balls `env` of the variables and the table `T` of the numbers of the
terms of the series. -/
noncomputable def Ex.ball (p B T : Nat) (env : List (Nat × Nat × Bool)) : Ex → Nat × Nat × Bool :=
  Ex.rec (motive := fun _ => Nat × Nat × Bool)
    (fun i => nthB env i) (fun n => natB p B n) (fun a d => ratB p B a d) (piB p B)
    (fun n => natB p B (factN n))
    (fun _ _ x y => fadd B x y) (fun _ _ x y => fsub B x y) (fun _ _ x y => fmul p B x y)
    (fun _ _ x y => fmul p B x (finv p B y)) (fun _ n x => fpow p B x n) (fun _ t x => fsqrt p B x t)
    (fun _ x => fcosA p B T x) (fun _ x => fsinA p B T x)
    (fun _ _ x y => fmax x y) (eB p B) (fun _ N x => flog p B N x) (fun _ w ρ x => fasin p B T x w ρ)
    (fun _ x => fexpnA p B x)

/-- The test of `e₁ < e₂`. -/
noncomputable def ltB (p B T : Nat) (env : List (Nat × Nat × Bool)) (e₁ e₂ : Ex) : Bool :=
  posB B (fsub B (Ex.ball p B T env e₂) (Ex.ball p B T env e₁))

/-- The test of `e₁ < e₂` for the variable `0` in the box `(b, r)`: the test of a chain of boxes for an
inequality between two expressions in one variable on an interval. -/
noncomputable def ltBoxB (p B T : Nat) (e₁ e₂ : Ex) (b r : Nat) : Bool := ltB p B T [(b, r, true)] e₁ e₂

end CAP.Interval
