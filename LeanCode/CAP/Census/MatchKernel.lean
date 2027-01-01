module

public import CAP.Census.Kernel
public import CAP.Slice.Kernel

/-!
# A final path and a given triangulation: the kernel code

The lane `k` of the numbers `fs` holds the steps of a path. `M` holds, with five bits for every label, the vertices of a given triangulation; `A` is its adjacency: the bit `N i + j` belongs to the
directed edge from `i` to `j`. The test computes the adjacency of the path in the vertices `M` and compares.
-/

@[expose] public section
namespace CAP.Census
open CAP CAP.Slice

/-- the vertex of the label `i` -/
def vt (M i : Nat) : Nat := Nat.mod (Nat.shiftRight M (Nat.mul 5 i)) 32
def eb (N x y : Nat) : Nat := Nat.shiftLeft 1 (Nat.add (Nat.mul N x) y)
/-- the edges of the triangle in the step `w` -/
def tb3 (N M w a : Nat) : Nat :=
  Nat.lor (eb N (vt M (Nat.mod w 32)) (vt M (Nat.mod (Nat.div w 32) 32))) (Nat.lor (eb N (vt M (Nat.mod (Nat.div w 32) 32)) (vt M (Nat.mod (Nat.div w 1024) 32)))
    (Nat.lor (eb N (vt M (Nat.mod (Nat.div w 1024) 32)) (vt M (Nat.mod w 32))) a))
/-- the steps around the vertex 0 -/
def rw3 (δ r : Nat) : Nat := Nat.add (Nat.mul 32 (Nat.succ r)) (Nat.add (Nat.mul 1024 (Nat.succ (Nat.mod (Nat.succ r) δ))) 32768)
noncomputable def adR (N M δ n : Nat) : Nat := Nat.rec 0 (fun r a => tb3 N M (rw3 δ r) a) n
/-- the adjacency of a path; the bit 15 of every step has to be set -/
noncomputable def adP (N M k : Nat) (fs : List Nat) (f : Nat → Bool) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun a => f a) (fun X _ ih a => frc (slot 32 X k) fun w => and (Nat.beq (Nat.mod (Nat.div w 32768) 2) 1) (frc (tb3 N M w a) ih)) fs
/-- the vertices of the labels `0, …, n - 1` are different and below `N`; `s`: the vertices so far -/
noncomputable def pmK (N M n : Nat) : Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun i ih s => and (Nat.blt (vt M i) N) (and (Nat.beq (Nat.land s (Nat.shiftLeft 1 (vt M i))) 0) (ih (Nat.lor s (Nat.shiftLeft 1 (vt M i)))))) n 0
/-- **The test of one path.** -/
noncomputable def matK (N δ M k : Nat) (fs : List Nat) (A : Nat) : Bool := and (pmK N M N) (adP N M k fs (fun a => Nat.beq a A) (adR N M δ δ))
/-- the adjacency of a list of edges -/
noncomputable def adE (N : Nat) (E : List (Nat × Nat)) : Nat := List.rec 0 (fun p _ a => Nat.lor (eb N p.1 p.2) (Nat.lor (eb N p.2 p.1) a)) E

/-- the place of the lane `k` among `32 m` triangulations -/
def plc (m k : Nat) : Nat := Nat.add (Nat.mul 32 (Nat.mod k m)) (Nat.div k m)
/-- no path below `n` has a bit in `U` -/
noncomputable def freeK (m U n : Nat) : Bool := Nat.rec true (fun k ih => and (Nat.beq (Nat.mod (Nat.shiftRight U (plc m k)) 2) 0) ih) n
/-- **The paths of a group that a table leaves**: `(k, M, h)` with the number of the path, its vertices and the number of its triangulation. `A h`: adjacency, `n`: number of the paths, `U`: the places of the
paths without a treatment. -/
noncomputable def leftK {α : Type} (A : α → Nat) (N δ m n : Nat) (fs : List Nat) (l : List (Nat × Nat × α)) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun U => or (Nat.beq U 0) (freeK m U n))
    (fun x _ ih U => and (Nat.blt x.1 (Nat.mul 32 m)) (and (matK N δ x.2.1 x.1 fs (A x.2.2)) (frc (Nat.xor U (Nat.shiftLeft 1 (plc m x.1))) ih))) l
end CAP.Census
