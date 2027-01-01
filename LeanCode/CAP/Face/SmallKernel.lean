module

public import CAP.Face.CutKernel
public import CAP.Face.TightKernel

/-! # A small tree in one test

The data of a triangulation, its automorphisms, its tree and all certificates are tested together. -/

@[expose] public section
namespace CAP.Face.K
set_option linter.unusedVariables false

noncomputable def allC {α : Type} (p : α → Bool) (l : List α) : Bool := List.rec true (fun a _ r => and (p a) r) l
noncomputable def mapC {α β : Type} (f : α → β) (l : List α) : List β := List.rec [] (fun a _ r => f a :: r) l
/-- `A`: automorphisms (points, edges), `t`: the tree, `xs`: its certificates, `hi`: the ends of the whole ranges. The certificates have no balls. -/
noncomputable def smallK (c : Cq) (b : Bq) (hi : Nat) (h : Hd) (A : List (List Nat × List Nat)) (t : Tr) (xs : List Ce) : Bool :=
  and (hullK h) (and (allC (fun p => autK h.E p.1 p.2) A) (and (trK (mapC Prod.snd A) t [] 0 hi List.isEmpty (mapC bxC xs)) (allC (fun x => ceK c (hqOf h) [] b x) xs)))
end CAP.Face.K
