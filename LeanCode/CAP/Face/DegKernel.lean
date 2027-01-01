module

public import CAP.Face.TreeKernel
public import CAP.Face.FastKernel

/-! # The types of the faces around a vertex of large degree

`P` is a vertex of largest degree. The labels of the points: 0 is `P`; 1, 2 are its short neighbours (the product with `P` is at least the node `n0`), 3, 4 the long ones, 5, 6 the other points; the second
label of a pair belongs to the points of degree at least 6 if the certificate distinguishes them. The *flag* of a label is 0, 1, 2 or 3. A corner of a triangle has a label, and behind the opposite side lies
a point with a *colour*, which depends on the flags of the side. The tests of all types of triangles are leaves of fictitious triangulations: their points are the labels and their edges are the transfers. -/

@[expose] public section
namespace CAP.Face.K

def flg (i : Nat) : Nat := Nat.div (Nat.succ i) 2
/-- the colour of a point with the flag `h` at a side with the flags `f`, `g` -/
def clr (f g h : Nat) : Nat := cond (or (Nat.beq f 0) (Nat.beq g 0)) (Nat.sub h 1) (cond (Nat.beq h 0) 0 (cond (Nat.beq h 3) 2 1))
/-- the number of a kind of sides -/
def knd (f g : Nat) : Nat := List.getD [8, 0, 1, 8, 0, 2, 3, 5, 1, 3, 4, 6, 8, 5, 6, 7] (Nat.add (Nat.mul 4 f) g) 8
/-- the number of the transfer for the colours `a`, `b` at the two triangles; the number of a multiple of 4 stands for equal colours -/
def slo (f g a b : Nat) : Nat := Nat.add (Nat.mul 4 (knd f g)) (cond (Nat.beq a b) 0 (Nat.add a b))
/-- the edges of the fictitious triangulations: labels for the kinds of sides -/
def degE : List (Nat × Nat) :=
  [(0, 1), (0, 1), (0, 1), (0, 1), (0, 3), (0, 3), (0, 3), (0, 3), (1, 2), (1, 2), (1, 2), (1, 2), (1, 3), (1, 3), (1, 3), (1, 3), (3, 4), (3, 4), (3, 4), (3, 4),
   (1, 5), (1, 5), (1, 5), (1, 5), (3, 5), (3, 5), (3, 5), (3, 5), (5, 6), (5, 6), (5, 6), (5, 6), (5, 6), (5, 6), (5, 6), (5, 6), (5, 6), (5, 6), (5, 6), (5, 6), (5, 6), (5, 6), (5, 6), (5, 6),
   (5, 6), (5, 6), (5, 6), (5, 6), (5, 6), (5, 6), (5, 6)]
/-- the pairs that are no edges: the first seven for the kinds of pairs, the others only for the last test of a leaf -/
def degN : List (Nat × Nat) := (0, 5) :: (1, 2) :: (1, 3) :: (3, 4) :: (1, 5) :: (3, 5) :: List.replicate 130 (5, 6)

/-- a type: the labels of the corners, the colours behind the opposite sides -/
structure Ty where
  (i1 i2 i3 b1 b2 b3 : Nat)
/-- a type as a face -/
def fdD (t : Ty) : Fd :=
  ⟨t.i1, t.i2, t.i3, slo (flg t.i2) (flg t.i3) (clr (flg t.i2) (flg t.i3) (flg t.i1)) t.b1, slo (flg t.i1) (flg t.i3) (clr (flg t.i1) (flg t.i3) (flg t.i2)) t.b2,
    slo (flg t.i1) (flg t.i2) (clr (flg t.i1) (flg t.i2) (flg t.i3)) t.b3, Nat.ble (clr (flg t.i2) (flg t.i3) (flg t.i1)) t.b1, Nat.ble (clr (flg t.i1) (flg t.i3) (flg t.i2)) t.b2,
    Nat.ble (clr (flg t.i1) (flg t.i2) (flg t.i3)) t.b3⟩
def hdD (ts : List Ty) : Hd := ⟨degE, ts.map fdD, degN⟩

/-! ### All types -/
/-- `b` can lie behind a side with the flags `f`, `g` whose triangle has a third point with the colour `a` -/
def okS (f g a b : Nat) : Bool :=
  cond (or (Nat.beq f 0) (Nat.beq g 0)) (Nat.ble b 1) (cond (or (Nat.beq f 3) (Nat.beq g 3)) (and (Nat.ble 1 b) (Nat.ble b 2)) (and (Nat.ble b 2) (or (Nat.blt 0 a) (Nat.blt 0 b))))
/-- `al`: the labels that occur -/
def okT (al : List Bool) (i1 i2 i3 b1 b2 b3 : Nat) : Bool :=
  and (and (List.getD al i1 false) (and (List.getD al i2 false) (List.getD al i3 false)))
    (and (or (Nat.blt 0 i1) (and (Nat.blt 0 i2) (and (Nat.ble (flg i2) 2) (Nat.ble (flg i3) 2))))
      (and (okS (flg i2) (flg i3) (clr (flg i2) (flg i3) (flg i1)) b1) (and (okS (flg i1) (flg i3) (clr (flg i1) (flg i3) (flg i2)) b2) (okS (flg i1) (flg i2) (clr (flg i1) (flg i2) (flg i3)) b3))))
/-- the test `p` for all types with labels in increasing order -/
noncomputable def allT (al : List Bool) (p : Nat → Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  allN 7 fun i1 => allN 7 fun i2 => or (Nat.blt i2 i1) (allN 7 fun i3 => or (Nat.blt i3 i2) (allN 3 fun b1 => allN 3 fun b2 => allN 3 fun b3 =>
    or (not (okT al i1 i2 i3 b1 b2 b3)) (p i1 i2 i3 b1 b2 b3)))
/-- a number for a type -/
def tyN (i1 i2 i3 b1 b2 b3 : Nat) : Nat := Nat.add (Nat.mul 27 (Nat.add (Nat.mul 49 i1) (Nat.add (Nat.mul 7 i2) i3))) (Nat.add (Nat.mul 9 b1) (Nat.add (Nat.mul 3 b2) b3))
/-- the bits of the types of a list -/
noncomputable def tyB (ts : List Ty) : Nat := List.rec 0 (fun t _ r => Nat.lor (Nat.shiftLeft 1 (tyN t.i1 t.i2 t.i3 t.b1 t.b2 t.b3)) r) ts
/-- every type is in the list with the bits `S` -/
noncomputable def covT (al : List Bool) (S : Nat) : Bool := allT al fun i1 i2 i3 b1 b2 b3 => Nat.beq (Nat.mod (Nat.shiftRight S (tyN i1 i2 i3 b1 b2 b3)) 2) 1

/-! ### The numbers of the corners -/
/-- The numbers of a certificate, unit `2^-26`: `h` for the pairs of flags (16 entries), `q0` for the corners of the triangles without `P` and for `P`, `q1` for the other corners of the triangles with `P`. -/
structure Dn where
  (h q0 q1 : List Nat)
def hh4 (n : Dn) (f g : Nat) : Nat := List.getD n.h (Nat.add (Nat.mul 4 f) g) 0
/-- the number of the corner with the label `i` in a triangle, `p`: the triangle contains `P` -/
def qq (n : Dn) (p : Bool) (i : Nat) : Nat := cond p (List.getD n.q1 i 0) (List.getD n.q0 i 0)
def phi (n : Dn) (t : Ty) : Nat :=
  Nat.add (Nat.add (hh4 n (flg t.i2) (flg t.i3)) (Nat.add (hh4 n (flg t.i1) (flg t.i3)) (hh4 n (flg t.i1) (flg t.i2))))
    (Nat.add (qq n (Nat.beq t.i1 0) t.i1) (Nat.add (qq n (Nat.beq t.i1 0) t.i2) (qq n (Nat.beq t.i1 0) t.i3)))
/-- the bounds of a part of the types reach the numbers of the corners -/
noncomputable def phiK (n : Dn) (Ks : Nat) (ts : List Ty) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun t _ ih b => and (Nat.ble (Nat.add (phi n t) (b32 Ks b)) 2147483648) (ih (Nat.add b 32))) ts
end CAP.Face.K
