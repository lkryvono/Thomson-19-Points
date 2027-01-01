module

public import CAP.Face.HalfKernel
public import CAP.Face.TightKernel

/-! # Tightened boxes with the test of the second order

As in `TightKernel.lean` the test marks the *free* nodes `fl ≤ a < fh` of every edge, and one certificate shortens the ranges of all edges at the same time. Here the vectors of the edges are raised by `δ` at
the free nodes, and the bounds of the faces by `3 δ`: at a node that is not free a face exceeds its bound by `δ`. So the test of the faces stays as it is, with the means of the neighbouring nodes. In the sum
the bounds count `102 δ`, and the two faces of the edge that leaves its new range give `2 δ` back. -/

@[expose] public section
namespace CAP.Face.K
set_option linter.unusedVariables false

local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul

/-- `δ` at the free nodes of an edge; `O5`: ones in 50 lanes -/
def freV (O5 δ a b : Nat) : Nat := δ *' (Nat.mod O5 (Nat.pow 2 (32 *' b)) -' Nat.mod O5 (Nat.pow 2 (32 *' a)))
/-- the numbers that are added to the vectors of both sides of the first `n` edges -/
noncomputable def freT (O5 δ fl fh n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun e z => z +' Nat.shiftLeft (freV O5 δ (l8 fl e) (l8 fh e) *' (1 +' Nat.pow 2 1600)) (3200 *' e)) n
/-- `X'` are the raised vectors, and they stay below `2^28` -/
noncomputable def raiK (O5 δ fl fh X X' : Nat) : Bool :=
  and (Nat.ble δ 268435456) (frc (4026531840 *' O5) fun H => allN 51 fun e => frc (freV O5 δ (l8 fl e) (l8 fh e)) fun z =>
    and (frc (v32 X' (xb e true)) fun v => and (Nat.beq v (v32 X (xb e true) +' z)) (noB v H)) (frc (v32 X' (xb e false)) fun v => and (Nat.beq v (v32 X (xb e false) +' z)) (noB v H)))
/-- the raised bounds of the faces stay below `2^31` -/
noncomputable def lowK (Ks δ : Nat) : Bool := allN 34 fun k => Nat.blt (ln Ks k +' 3 *' δ) 2147483648
/-- **The test of a tightened box with the conditions of the second order.** -/
noncomputable def leafR (c : Cq) (k : Hk) (h : Hq) (Bs : List Bq) (lo hi : Nat) (n : Tn) (l : Lq) : Bool :=
  and (and (relT lo hi n.fl n.fh n.lo' n.hi') (lowK l.Ks n.δ)) (and (headH c k hi l) (balS (fun a1 b1 a2 k0 => matsF c l a1 b1 a2 fun S => outsF c.og S l.ks (fun sN =>
    frc (shF c.sc l.n0 l.n1 l.n2 l.n3 l.n4 l.n5 l.l l.l') fun sh => edgH c.eg c.sc k.O5 sh S l.tr (fun X => frc X fun X => and (noB X c.hX)
      (basF c.H30 l.m l.n0 l.n1 l.n2 l.n3 l.n4 l.n5 (fun sl => frc (X +' freT k.O5 n.δ n.fl n.fh 51) fun X' => and (raiK k.O5 n.δ n.fl n.fh X X')
        (frc (lamH c.sc k l.m l.l') fun LV => hsOf c.LL k LV fun hs => facsH c.LL k.O5 hs sl l.d X' lo hi l.tu l.Ks (fun sK =>
          Nat.ble ((((c.U2 +' k0) +' sK *' 16777216) +' diagS S.h *' 16777216) +' c.P2 *' (19 *' l.m +' sum19 l.d)) ((sN *' 524288 +' c.os) -' n.δ *' 1677721600)) h.F 0)) c.tq)) h.E l.kn lo hi 0) h.N 0)
    (List.zip l.mu Bs) 0 0 0 0 0))
end CAP.Face.K
