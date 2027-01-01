module

public import CAP.Face.SlabKernel

/-! # The part of the slabs that all faces of a certificate share -/

@[expose] public section
namespace CAP.Face.K
set_option linter.unusedVariables false

/-- The tables of a slab: sum of the angles, switch, sums of the quotients with the hats, the three angles. -/
structure Tb where
  (a d : Nat)
  (q : List Nat)
  (v1 v2 v3 : Nat)

noncomputable def dotN : List Nat → List Nat → Nat → Nat :=
  fun l => List.rec (motive := fun _ => List Nat → Nat → Nat) (fun _ s => s)
    (fun n _ ih qs s => List.rec (motive := fun _ => Nat) s (fun q qs' _ => ih qs' (Nat.add s (Nat.mul n q))) qs) l
/-- The base values `m A + switch + ∑ ν_h M_h` of all slabs; `H30`: the two highest bits of all lanes. -/
noncomputable def bases (H30 m : Nat) (nu : List Nat) (f : List Sl → Bool) : List Tb → Bool :=
  fun l => List.rec (motive := fun _ => (List Sl → Bool) → Bool) (fun f => f [])
    (fun t _ ih f => frc (dotN nu t.q (Nat.add (Nat.mul m t.a) t.d)) fun b => and (Nat.beq (Nat.land b H30) 0) (ih fun r => f (⟨b, t.v1, t.v2, t.v3⟩ :: r))) l f
end CAP.Face.K
