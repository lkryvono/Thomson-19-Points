module

public import CAP.Quartic.CoreKernel

/-!
# The data of all pairs (kernel code, `Init` only)

The numbers of the pairs are stored in lists by columns; `colA` tests all pairs of a column.
-/

@[expose] public section
namespace CAP.Quartic.V
open CAP CAP.Slab.K CAP.Quartic.K

/-- the entry `i` of the list `j` -/
noncomputable def pL (l : List (List (List Nat))) (i j : Nat) : List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun _ => List.nil) (fun x _ r j => Nat.rec (motive := fun _ => List Nat)
    (List.rec (motive := fun _ => Nat → List Nat) (fun _ => List.nil) (fun y _ s i => Nat.rec (motive := fun _ => List Nat) y (fun i _ => s i) i) x i) (fun j _ => r j) j) l j
/-- **All pairs `i < j` of the column `j`.** `m`: the bound for the multipliers of the distance; `c`: the contacts. -/
noncomputable def colA (D : Chart) (U : Un) (m : Nat) (c : List (List Nat)) (P : Nat → Nat → Pn) (j : Nat) : Bool := al j fun i => pairA D U m (pn c i j) i j (P i j)
end CAP.Quartic.V
