module

public import CAP.Face.HalfTight
public import CAP.Face.SmallKernel

/-! # Certificates and small trees with the test of the second order -/

@[expose] public section
namespace CAP.Face.K
set_option linter.unusedVariables false

/-- **The test of a certificate.** `Bs`: the balls of the triangulation. -/
noncomputable def ceH (c : Cq) (k : Hk) (h : Hq) (Bs : List Bq) (b : Bq) (x : Ce) : Bool :=
  Option.rec (leafH c k h (pickB Bs b x.bs) x.lo x.hi x.l) (fun n => leafR c k h (pickB Bs b x.bs) x.lo x.hi n x.l) x.n
/-- As `smallK`. -/
noncomputable def smallH (c : Cq) (k : Hk) (b : Bq) (hi : Nat) (h : Hd) (A : List (List Nat × List Nat)) (t : Tr) (xs : List Ce) : Bool :=
  and (hullK h) (and (allC (fun p => autK h.E p.1 p.2) A) (and (trK (mapC Prod.snd A) t [] 0 hi List.isEmpty (mapC bxC xs)) (allC (fun x => ceH c k (hqOf h) [] b x) xs)))
end CAP.Face.K
