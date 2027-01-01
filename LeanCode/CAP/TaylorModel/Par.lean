module

public import CAP.TaylorModel.Prog

/-!
# E19, integrals by Taylor models: lists of expressions with parameters (kernel code, `Init` only)

`intTP` is the test `intT` of `CAP/TaylorModel/Prog.lean` for a list of expressions with parameters: the
variable `0` is the variable of the integral, and the variables `1, 2, …` are the models of the list `pars`. A
parameter that is known up to a radius is a constant model with this radius as its error
(`constTM c ng mag dq`); the bounds of the test then hold for every value of the parameter in the ball. The error
of the result is of the first order in the radius, so that a long range of a parameter is covered by several
tests.

Reference: `certgen/taylor.py`. Soundness: `CAP/TaylorModel/ParSound.lean`.
-/

@[expose] public section

namespace CAP.TaylorModel

open CAP.Interval (Ex)

/-- One cell, from the position of the state to `hi`, with the parameters `pars`. -/
noncomputable def intTPStep (c : Ctx) (p : TPar) (L den : Nat) (prog : List Ex) (pars : List TM) (hi : Nat)
    (st : Bool × Nat × Nat × Nat × Nat) : Bool × Nat × Nat × Nat × Nat :=
  (fun (T : TM) =>
    (fun (I : Bool × Nat × Nat) =>
      (st.1 && Nat.blt st.2.1 hi && T.ok && I.1,
        hi,
        Nat.add st.2.2.1 (Nat.mul (Nat.sub hi st.2.1) I.2.1),
        Nat.add st.2.2.2.1 (Nat.mul (Nat.sub hi st.2.1) I.2.2),
        Nat.add st.2.2.2.2 (Nat.mul (Nat.mul (Nat.sub hi st.2.1) T.e) L)))
      (integTM c L T))
    (lastT (tmProg c p prog (cellTM c den st.2.1 hi :: pars)))

/-- The integral of the last expression of `prog` over the cells with the ends `ends`, from the state `st`, with
the parameters `pars`. -/
noncomputable def intTP (c : Ctx) (p : TPar) (L den : Nat) (prog : List Ex) (pars : List TM) :
    List Nat → (Bool × Nat × Nat × Nat × Nat) → Bool × Nat × Nat × Nat × Nat :=
  List.rec (motive := fun _ => (Bool × Nat × Nat × Nat × Nat) → Bool × Nat × Nat × Nat × Nat) (fun st => st)
    (fun hi _ ih st => ih (intTPStep c p L den prog pars hi st))

end CAP.TaylorModel
