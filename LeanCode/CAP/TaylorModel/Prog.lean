module

public import CAP.TaylorModel.Trig
public import CAP.TaylorModel.Cells
public import CAP.Interval.Expr

/-!
# E19, integrals: the integral of an expression in one variable by Taylor models (kernel code, `Init` only)

**Statement.** For a list of expressions (`CAP.Interval.Ex`) in one variable, each of which may use the
expressions before it as further variables, and for cells `[lo / den, hi / den]` that follow each other without
a gap: numbers `Sp`, `Sn`, `R` with `|I · den · L · 2^S - (Sp - Sn)| ≤ R` for the integral `I` of the function of
the last expression over the cells.

**The test.** On a cell the variable is the model of `t ↦ (lo + hi) / (2 den) + (hi - lo) / (2 den) t` on
`[-1, 1]` (`cellTM`). `Ex.tm` computes the model of an expression from the models of its variables with the
operations of `Core.lean`, `Core2.lean` and `Trig.lean`; `tmProg` runs through the list. The integral of the
polynomial of the last model over `[-1, 1]` is exact: `integTM` returns natural numbers `P`, `Q` with
`∫ = 2 (P - Q) / (L 2^S)`, for a number `L` that every odd number up to the number of coefficients divides (a
test). The error of the model, times the length of the cell, is the radius.

A cell costs a fixed number of products of long numbers, independent of the order of the models: a product of
two models is one product of natural numbers. The chain of boxes of `CAP/Interval/Jet.lean` bounds an integral to
the second order in the length of a box; a model of the order `N` bounds it to the order `N + 2`.

The functions are bit-exact with `certgen/taylor.py`, which was written first.
Soundness: `CAP/TaylorModel/ProgSound.lean`.
-/

@[expose] public section

namespace CAP.TaylorModel

open CAP.Interval (Ex factN)

/-- The parameters of the evaluation: `|π - piM 2^-S| ≤ piD 2^-S`; `nT` factors of the nested rule for the cosine
and the sine; `nE` terms of the exponential series after `jE` halvings of the argument; at most `kN` steps of
Newton's iteration for a reciprocal, with the tolerance `tol`. -/
structure TPar where
  piM : Nat
  piD : Nat
  nT : Nat
  nE : Nat
  jE : Nat
  kN : Nat
  tol : Nat

/-- A model without a meaning: its flag is false. -/
def badTM : TM := ⟨0, 0, 0, 0, false⟩

/-- Entry `i` of a list of models, and `badTM` beyond its end. -/
noncomputable def nthT (l : List TM) (i : Nat) : TM :=
  List.rec (motive := fun _ => Nat → TM) (fun _ => badTM)
    (fun x _ ih i => Nat.rec (motive := fun _ => TM) x (fun j _ => ih j) i) l i

/-- The power `A ^ n`: `1`, `A`, and then one product for each further factor. -/
noncomputable def powT (c : Ctx) (A : TM) : Nat → TM :=
  Nat.rec (motive := fun _ => TM) (constTM c false c.twoS 0)
    (fun n ih => Nat.rec (motive := fun _ => TM) A (fun _ _ => mul c ih A) n)

/-- The model of an expression, for the models `env` of the variables. The magnitudes of every result are reset
to the exact ones. Square roots, maxima, `e`, logarithms and inverse sines have no model. -/
noncomputable def _root_.CAP.Interval.Ex.tm (c : Ctx) (p : TPar) (env : List TM) : Ex → TM :=
  Ex.rec (motive := fun _ => TM)
    (fun i => nthT env i)
    (fun n => constTM c false (Nat.mul n c.twoS) 0)
    (fun a d => constTM c false (ratMag c a d) 1)
    (constTM c false p.piM p.piD)
    (fun n => constTM c false (Nat.mul (factN n) c.twoS) 0)
    (fun _ _ x y => refresh c (add c x y))
    (fun _ _ x y => refresh c (add c x (neg c y)))
    (fun _ _ x y => refresh c (mul c x y))
    (fun _ _ x y => refresh c (divN c p.kN p.tol x y))
    (fun _ n x => refresh c (powT c x n))
    (fun _ _ _ => badTM)
    (fun _ x => refresh c (cosTM c p.nT x))
    (fun _ x => refresh c (sinTM c p.nT x))
    (fun _ _ _ _ => badTM)
    badTM
    (fun _ _ _ => badTM)
    (fun _ _ _ _ => badTM)
    (fun _ x => refresh c (expTM c p.nE p.jE (neg c x)))

/-- The list `l` with the entry `x` behind it. -/
noncomputable def snocT (l : List TM) (x : TM) : List TM :=
  List.rec (motive := fun _ => List TM) [x] (fun y _ ih => y :: ih) l

/-- The models of the expressions of the list, each of which may use the variables of `env` and the expressions
before it as further variables; the result is `env` with these models behind it. -/
noncomputable def tmProg (c : Ctx) (p : TPar) : List Ex → List TM → List TM :=
  List.rec (motive := fun _ => List TM → List TM) (fun env => env)
    (fun t _ ih env => ih (snocT env (Ex.tm c p env t)))

/-- The last entry of a list of models. -/
noncomputable def lastT : List TM → TM :=
  List.rec (motive := fun _ => TM) badTM (fun x t ih => List.rec (motive := fun _ => TM) x (fun _ _ _ => ih) t)

/-! ## The integral of a model over `[-1, 1]` -/

/-- The weight of the coefficient `k`: `L / (k + 1)` for an even `k`, and `0` for an odd one. -/
def intW (L k : Nat) : Nat := cond (Nat.beq (Nat.mod k 2) 0) (Nat.div L (Nat.succ k)) 0

/-- `(ok, P, Q)` for `n` slots of the biased digits `X`, the first of which is the coefficient `k`: `P` is the sum
of the digits times their weights and `Q` the sum of the bias `H` times the weights; the flag states that
`k + 1` divides `L` for every even `k`. -/
noncomputable def intGo (W mW L H : Nat) : Nat → Nat → Nat → Bool × Nat × Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool × Nat × Nat) (fun _ _ => (true, 0, 0))
    (fun _ ih X k =>
      (fun (r : Bool × Nat × Nat) (w : Nat) =>
        (r.1 && (Nat.beq (Nat.mod k 2) 1 || Nat.beq (Nat.mul w (Nat.succ k)) L),
          Nat.add (Nat.mul (Nat.land X mW) w) r.2.1,
          Nat.add (Nat.mul H w) r.2.2))
        (ih (Nat.shiftRight X W) (Nat.succ k)) (intW L k))

/-- `(ok, P, Q)`: the integral of the polynomial of `T` over `[-1, 1]` is `2 (P - Q) / (L 2^S)`. -/
noncomputable def integTM (c : Ctx) (L : Nat) (T : TM) : Bool × Nat × Nat :=
  intGo c.W c.maskW L c.hW c.m (Nat.land (Nat.add T.v c.hb) c.maskK) 0

/-! ## The integral over a chain of cells

A state is `(ok, cur, Sp, Sn, R)`: the cells so far follow each other from the first position to `cur`, in
units of `1 / den`, and the integral `I` of the function of the last expression over them satisfies
`|I · den · L · 2^S - (Sp - Sn)| ≤ R`. -/

/-- One cell, from the position of the state to `hi`. -/
noncomputable def intTStep (c : Ctx) (p : TPar) (L den : Nat) (prog : List Ex) (hi : Nat)
    (st : Bool × Nat × Nat × Nat × Nat) : Bool × Nat × Nat × Nat × Nat :=
  (fun (T : TM) =>
    (fun (I : Bool × Nat × Nat) =>
      (st.1 && Nat.blt st.2.1 hi && T.ok && I.1,
        hi,
        Nat.add st.2.2.1 (Nat.mul (Nat.sub hi st.2.1) I.2.1),
        Nat.add st.2.2.2.1 (Nat.mul (Nat.sub hi st.2.1) I.2.2),
        Nat.add st.2.2.2.2 (Nat.mul (Nat.mul (Nat.sub hi st.2.1) T.e) L)))
      (integTM c L T))
    (lastT (tmProg c p prog [cellTM c den st.2.1 hi]))

/-- The integral of the last expression of `prog` over the cells with the ends `ends`, from the state `st`. -/
noncomputable def intT (c : Ctx) (p : TPar) (L den : Nat) (prog : List Ex) :
    List Nat → (Bool × Nat × Nat × Nat × Nat) → Bool × Nat × Nat × Nat × Nat :=
  List.rec (motive := fun _ => (Bool × Nat × Nat × Nat × Nat) → Bool × Nat × Nat × Nat × Nat) (fun st => st)
    (fun hi _ ih st => ih (intTStep c p L den prog hi st))

end CAP.TaylorModel
