module

public import CAP.Face.FastKernel

/-! # The balls of a leaf (kernel code, `Init` only)

A triangulation has a list of balls; a leaf names those with a positive multiplier by their numbers. -/

@[expose] public section
namespace CAP.Face.K
/-- the balls with the numbers `I`; `b` stands for a number that is too large -/
noncomputable def pickB (Bs : List Bq) (b : Bq) (I : List Nat) : List Bq := List.rec (motive := fun _ => List Bq) [] (fun k _ r => List.getD Bs k b :: r) I
end CAP.Face.K
