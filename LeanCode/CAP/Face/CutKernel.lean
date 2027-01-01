module

public import CAP.Face.FastKernel

/-! # Trees over the ranges of the edges, in one test

A tree cuts the ranges of the edges at nodes, and a certificate can tighten a box. The certificates come in the order of the tree, or a box is the image of a part of an earlier
box under an automorphism of the triangulation. -/

@[expose] public section
namespace CAP.Face.K
set_option linter.unusedVariables false

/-- `tig a`: a certificate tightens the box; `cut e c a b`: the range of the edge `e` is divided at the node `c`; `mir g k`: the image under the automorphism `g` lies in the `k`-th of the boxes that are
closed at this place, the last one first. -/
inductive Tr where
  | leaf
  | tig (a : Tr)
  | cut (e c : Nat) (a b : Tr)
  | mir (g k : Nat)

/-- `Bs`: boxes of the certificates `(lo, hi, lo', hi')`, `env`: closed boxes. The rest of the certificates goes to `f`. -/
noncomputable def trK (G : List (List Nat)) (t : Tr) : List (Nat × Nat) → Nat → Nat → (List (Nat × Nat × Nat × Nat) → Bool) → List (Nat × Nat × Nat × Nat) → Bool :=
  Tr.rec (motive := fun _ => List (Nat × Nat) → Nat → Nat → (List (Nat × Nat × Nat × Nat) → Bool) → List (Nat × Nat × Nat × Nat) → Bool)
    (fun _ lo hi f Bs => List.rec (motive := fun _ => Bool) false (fun b Bs' _ => and (Nat.beq b.1 lo) (and (Nat.beq b.2.1 hi) (and (Nat.beq b.2.2.2 0) (f Bs')))) Bs)
    (fun _ ia env lo hi f Bs => List.rec (motive := fun _ => Bool) false (fun b Bs' _ => and (Nat.beq b.1 lo) (and (Nat.beq b.2.1 hi) (ia env b.2.2.1 b.2.2.2 f Bs'))) Bs)
    (fun e c _ _ ia ib env lo hi f Bs => and (Nat.blt c 255) (frc (set8 hi e (Nat.succ c)) fun hi' => frc (set8 lo e c) fun lo' =>
      ia env lo hi' (fun Bs' => ib ((lo, hi') :: env) lo' hi f Bs') Bs))
    (fun g k env lo hi f Bs => and (and (Nat.blt g G.length) (Nat.blt k env.length)) (and (inK 51 (List.getD G g []) lo hi (List.getD env k (0, 0)).1 (List.getD env k (0, 0)).2) (f Bs)))
    t

/-! ### Automorphisms -/
/-- the pair `a, b` in the order of the edges -/
def srt (a b : Nat) : Nat × Nat := cond (Nat.ble a b) (a, b) (b, a)
def bpr (p q : Nat × Nat) : Bool := and (Nat.beq p.1 q.1) (Nat.beq p.2 q.2)
/-- `m` is an automorphism of the triangulation: a permutation of the points that maps the edge `e` to the edge `g e` -/
noncomputable def autK (E : List (Nat × Nat)) (m g : List Nat) : Bool :=
  and (and (allN 19 fun i => Nat.blt (sl m i) 19) (and (nodK m 0) (Nat.beq m.length 19)))
    (and (and (nodK g 0) (Nat.beq g.length 51)) (allN 51 fun e => and (Nat.blt (sl g e) 51)
      (bpr (srt (sl m (List.getD E e (0, 0)).1) (sl m (List.getD E e (0, 0)).2)) (List.getD E (sl g e) (0, 0)))))
/-- the matrix `D` is invariant under `m` -/
noncomputable def invK (m : List Nat) (D : Nat) : Bool := allN 19 fun i => allN 19 fun j => Nat.beq (lnS D (64 * (20 * sl m i + sl m j))) (lnS D (64 * (20 * i + j)))
end CAP.Face.K
