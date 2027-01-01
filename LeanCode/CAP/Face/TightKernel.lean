module

public import CAP.Face.BallKernel

/-! # The fast test of a tightened box

A certificate whose bound `v` lies below the target `U` still says something: a configuration of the box with an energy below `U` has all its edges in the parts of the ranges where the
faces do not exceed their least values. The test marks the *free* nodes `fl ≤ a < fh` of every edge. At the other nodes of an edge both faces of the edge have to exceed their bounds by `δ`, and the sum of
all bounds has to reach the target up to `2 δ`. So the products of the edges lie in a smaller box, and one certificate shortens the ranges of all edges at the same time. -/

@[expose] public section
namespace CAP.Face.K
set_option linter.unusedVariables false

local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
local infixl:75 " >>' " => Nat.shiftRight

/-- the first `k` slabs of the list: the matrix `C1` for the nodes with a bit from `a1` to `a2`, `C0` for the others -/
noncomputable def slbT (M O C0 C1 a1 a2 d1 d2 d3 X : Nat) (l : List Sm) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun k => Nat.beq k 0)
    (fun s _ ih k => Nat.rec (motive := fun _ => Bool) true
      (fun k' _ => and (allB (s.b +' (d1 *' s.v1 +' (d2 *' s.v2 +' (d3 *' s.v3 +' (cond (and (Nat.ble a1 s.c) (Nat.blt s.c a2)) C1 C0 +' b32 X s.c *' O))))) M) (ih k')) k) l
/-- a face: the bound is `K`, and `K - δ` if one of the three nodes is not free -/
noncomputable def facT (L : Lay) (l : List Sm) (d XX lo hi fl fh δ : Nat) (q : Fq) (K : Nat) : Bool :=
  frc (b32 d q.d1) fun d1 => frc (b32 d q.d2) fun d2 => frc (b32 d q.d3) fun d3 => and (and (Nat.ble δ K) (Nat.ble (d1 +' (d2 +' d3)) 1024))
    (frc (b8 lo q.r1) fun a0 => frc (b8 hi q.r1 -' a0) fun k => frc (matK L (v32 XX q.x2) (v32 XX q.x3) (K -' δ)) fun C0 =>
      frc (C0 +' δ *' (maskK L (b8 fl q.r2) (b8 fh q.r2) (b8 fl q.r3) (b8 fh q.r3) >>' 31)) fun C1 =>
        frc (maskK L (b8 lo q.r2) (b8 hi q.r2) (b8 lo q.r3) (b8 hi q.r3)) fun M => frc (v32 XX q.x1) fun X =>
          frc (32 *' b8 fl q.r1) fun a1 => frc (32 *' b8 fh q.r1) fun a2 => drpF (fun l => slbT M L.O C0 C1 a1 a2 d1 d2 d3 X l k) a0 l)
noncomputable def facsT (L : Lay) (l : List Sm) (d XX lo hi fl fh δ tu Ks : Nat) (f : Nat → Bool) (F : List Fz) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun s => f s)
    (fun q _ ih s => and (trnF q (fun q' => facT L l d XX lo hi fl fh δ q' (b32 Ks q.k)) (Nat.mod (tu >>' q.t) 4)) (ih (s +' b32 Ks q.k))) F
/-- the free nodes and the new ranges `lo', hi'`: a cell that leaves the new range of an edge has no free node -/
noncomputable def relT (lo hi fl fh lo' hi' : Nat) : Bool :=
  allN 51 fun e => and (and (Nat.ble (l8 fl e) (l8 fh e)) (Nat.ble (l8 fh e) (l8 hi e)))
    (and (or (Nat.ble (l8 lo' e) (l8 lo e)) (Nat.blt (l8 lo' e) (l8 fl e))) (or (Nat.ble (l8 hi e) (l8 hi' e)) (Nat.blt (l8 fh e) (l8 hi' e))))
/-- The numbers of a tightened box beside those of a leaf. -/
structure Tn where
  (fl fh δ lo' hi' : Nat)
/-- **The fast test of a tightened box.** -/
noncomputable def leafT (c : Cq) (h : Hq) (Bs : List Bq) (lo hi : Nat) (n : Tn) (l : Lq) : Bool :=
  and (relT lo hi n.fl n.fh n.lo' n.hi') (and (headF c hi l) (balS (fun a1 b1 a2 k0 => matsF c l a1 b1 a2 fun S => outsF c.og S l.ks (fun sN =>
    frc (shF c.sc l.n0 l.n1 l.n2 l.n3 l.n4 l.n5 l.l l.l') fun sh => edgF c.eg sh S l.tr (fun X => frc X fun X => and (noB X c.hX)
      (basF c.H30 l.m l.n0 l.n1 l.n2 l.n3 l.n4 l.n5 (fun sl => facsT c.LL sl l.d X lo hi n.fl n.fh n.δ l.tu l.Ks (fun sK =>
        Nat.ble ((((c.U2 +' k0) +' sK *' 16777216) +' diagS S.h *' 16777216) +' c.P2 *' (19 *' l.m +' sum19 l.d)) ((sN *' 524288 +' c.os) +' n.δ *' 33554432)) h.F 0) c.tq)) h.E l.kn 0) h.N 0)
    (List.zip l.mu Bs) 0 0 0 0 0))
/-! ### Certificates -/
/-- A certificate: its box, the numbers of its balls, the numbers of a tightened box if it does not close the box, the numbers of the fast test. -/
structure Ce where
  (lo hi : Nat) (bs : List Nat) (n : Option Tn) (l : Lq)
/-- **The test of a certificate.** `Bs`: the balls of the triangulation. -/
noncomputable def ceK (c : Cq) (h : Hq) (Bs : List Bq) (b : Bq) (x : Ce) : Bool :=
  Option.rec (leafF c h (pickB Bs b x.bs) x.lo x.hi x.l) (fun n => leafT c h (pickB Bs b x.bs) x.lo x.hi n x.l) x.n
/-- the box of a certificate and the box that remains; the second one is empty for a leaf -/
noncomputable def bxC (x : Ce) : Nat × Nat × Nat × Nat := (x.lo, x.hi, Option.rec (0, 0) (fun n => (n.lo', n.hi')) x.n)
end CAP.Face.K
