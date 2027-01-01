module

public import CAP.TaylorModel.Par

/-!
# E19, integrals in two variables: slices of the second variable (kernel code, `Init` only)

`int2` is a test for the iterated integral of an expression in two variables over a rectangle. The variable `0`
is the variable of the inner integral, which is taken with Taylor models over a chain of cells (`intTP`), and
the variable `1` is the second variable. The range of the second variable is divided into slices. A slice is a
ball of the second variable, that is, a parameter of `intTP`: the bounds of the inner integral then hold for
every value of the second variable in the slice, and the test adds them, multiplied by the length of the slice.

The positions of the second variable are natural numbers `e` with the value `(e - off) / 2^m`. The scale of the
models is `S = m + 1 + sh`, so that the centre and the radius of a slice are multiples of `2^-S`.

The error is of the first order in the length of a slice: an inner integral that depends on the second variable
is known on a slice only up to its variation there.

Reference: `certgen/taylor.py`. Soundness: `CAP/TaylorModel/Int2Sound.lean`.
-/

@[expose] public section

namespace CAP.TaylorModel

open CAP.Interval (Ex)

/-- The model of the second variable on the slice between the positions `cur` and `hi`: the constant
`(cur + hi - 2 off) 2^sh / 2^S` with the error `(hi - cur) 2^sh / 2^S`. -/
noncomputable def sliceTM (c : Ctx) (off sh cur hi : Nat) : TM :=
  constTM c (Nat.blt (Nat.add cur hi) (Nat.mul 2 off))
    (Nat.shiftLeft (Nat.add (Nat.sub (Nat.add cur hi) (Nat.mul 2 off)) (Nat.sub (Nat.mul 2 off) (Nat.add cur hi))) sh)
    (Nat.shiftLeft (Nat.sub hi cur) sh)

/-- One slice, from the position of the state to `hi`: the inner integral over the cells `xends` from `xlo`,
for the second variable in the slice. -/
noncomputable def int2Step (c : Ctx) (p : TPar) (L den : Nat) (prog : List Ex) (xlo : Nat) (xends : List Nat)
    (off sh : Nat) (hi : Nat) (st : Bool × Nat × Nat × Nat × Nat) : Bool × Nat × Nat × Nat × Nat :=
  (fun (r : Bool × Nat × Nat × Nat × Nat) =>
    (st.1 && Nat.blt st.2.1 hi && r.1,
      hi,
      Nat.add st.2.2.1 (Nat.mul (Nat.sub hi st.2.1) r.2.2.1),
      Nat.add st.2.2.2.1 (Nat.mul (Nat.sub hi st.2.1) r.2.2.2.1),
      Nat.add st.2.2.2.2 (Nat.mul (Nat.sub hi st.2.1) r.2.2.2.2)))
    (intTP c p L den prog [sliceTM c off sh st.2.1 hi] xends (true, xlo, 0, 0, 0))

/-- The iterated integral of the last expression of `prog`: the inner integral over the cells `xends` from
`xlo`, the outer one over the slices with the ends `ends`, from the state `st`. -/
noncomputable def int2 (c : Ctx) (p : TPar) (L den : Nat) (prog : List Ex) (xlo : Nat) (xends : List Nat)
    (off sh : Nat) : List Nat → (Bool × Nat × Nat × Nat × Nat) → Bool × Nat × Nat × Nat × Nat :=
  List.rec (motive := fun _ => (Bool × Nat × Nat × Nat × Nat) → Bool × Nat × Nat × Nat × Nat) (fun st => st)
    (fun hi _ ih st => ih (int2Step c p L den prog xlo xends off sh hi st))

end CAP.TaylorModel
