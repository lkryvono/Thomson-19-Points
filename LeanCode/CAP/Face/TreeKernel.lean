module

public import CAP.Face.PieceTop

/-! # Trees over the ranges of the edges

A box is given by two numbers with lanes of 8 bits: the first node `lo` and the end `hi` of the range of every edge. The triangulation is fixed:
`Hd` holds what all certificates of a hull share. A leaf holds the numbers of `Pc` in a short form. -/

@[expose] public section
namespace CAP.Face.K
set_option linter.unusedVariables false

local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
local infixl:75 " >>' " => Nat.shiftRight

/-- lane `i` of 8 bits -/
def l8 (T i : Nat) : Nat := Nat.mod (T >>' (8 *' i)) 256
/-- a face: corners, for the opposite edges their numbers and signs -/
structure Fd where
  (x1 x2 x3 e1 e2 e3 : Nat) (s1 s2 s3 : Bool)
/-- A triangulation: edges, faces, pairs that are no edges. -/
structure Hd where
  (E : List (Nat × Nat)) (F : List Fd) (N : List (Nat × Nat))

/-- the face with the bound `k`, turned such that the side `t` is the first one -/
def turn (f : Fd) (t k : Nat) : Fa :=
  Nat.rec (motive := fun _ => Fa) ⟨f.x1, f.x2, f.x3, f.e1, f.e2, f.e3, f.s1, f.s2, f.s3, k⟩ (fun t' _ =>
    Nat.rec (motive := fun _ => Fa) ⟨f.x2, f.x3, f.x1, f.e2, f.e3, f.e1, f.s2, f.s3, f.s1, k⟩ (fun _ _ => ⟨f.x3, f.x1, f.x2, f.e3, f.e1, f.e2, f.s3, f.s1, f.s2, k⟩) t') t

/-- A leaf: weights, matrices by columns (`La`), shared vectors, and lists for the edges (`sy`: numbers of the systems of knots, `tr`: transfers), the outer
pairs (`kn`) and the faces (`tu`: turns, `kf`: bounds). -/
structure Lf where
  (m : Nat) (nu : List Nat) (d : Nat) (La : List (List Nat)) (sh : Sh) (sy tr kn tu kf : List Nat)

noncomputable def edsK (lo hi : Nat) (E : List (Nat × Nat)) : Nat → List Nat → List Nat → List Ed :=
  List.rec (motive := fun _ => Nat → List Nat → List Nat → List Ed) (fun _ _ _ => [])
    (fun e _ ih i s t => ⟨e.1, e.2, l8 lo i, l8 hi i, List.headD s 0, List.headD t 0⟩ :: ih (Nat.succ i) (List.tail s) (List.tail t)) E
/-- the certificate of a leaf -/
noncomputable def pcOf (h : Hd) (lo hi : Nat) (c : Lf) : Pc :=
  ⟨c.m, c.nu, c.d, c.La, [], c.sh, edsK lo hi h.E 0 c.sy c.tr, List.zipWith (fun p k => (p.1, p.2, k)) h.N c.kn,
    List.zipWith (fun f p => turn f p.1 p.2) h.F (List.zip c.tu c.kf)⟩

/-- **The final inequality.** `U2`: upper bound of `2^51 U`, `P2` of `2 π 2^40`; the offsets of the sides are paid. -/
def finK (U2 P2 os nf m : Nat) (sN sF a b w : Nat) : Bool :=
  Nat.ble (((U2 +' a *' 16777216) +' (nf *' (3 *' os))) +' P2 *' (19 *' m +' w)) ((2 *' sN +' sF *' 16777216) +' b *' 16777216)
/-- constants of the final test: masks for the columns, `U2`, `P2`, offset of a side in the unit `2^-50` -/
structure Fk where
  (M U2 P2 os : Nat)
/-- **The whole test of a leaf.** -/
noncomputable def leafK (K : Ct) (k : Fk) (h : Hd) (lo hi : Nat) (c : Lf) : Bool :=
  and (and (laOK 19 k.M c.La) (and (Nat.blt c.sh.bas (Nat.pow 2 3200)) (and (Nat.blt c.sh.lc (Nat.pow 2 3200))
    (and (Nat.beq c.kn.length h.N.length) (and (Nat.beq c.tu.length h.F.length) (Nat.beq c.kf.length h.F.length))))))
    (pieceK K (pcOf h lo hi c) (finK k.U2 k.P2 k.os h.F.length c.m))

/-! ### The test of a triangulation -/
/-- the numbers of the list are different; `S`: bit set of the numbers before -/
noncomputable def nodK : List Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun x _ ih S => and (Nat.beq (Nat.land (S >>' x) 1) 0) (frc (Nat.lor S (Nat.pow 2 x)) ih))
def cdE (p : Nat × Nat) : Nat := 19 *' p.1 +' p.2
def cdF (f : Fd) : Nat := 361 *' f.x1 +' (19 *' f.x2 +' f.x3)
def inc (f : Fd) : List Nat := [2 *' f.e1 +' cond f.s1 1 0, 2 *' f.e2 +' cond f.s2 1 0, 2 *' f.e3 +' cond f.s3 1 0]
/-- the edge `e` is the pair `a, b` -/
def isD (E : List (Nat × Nat)) (e a b : Nat) : Bool := (fun q => and (Nat.beq q.1 a) (Nat.beq q.2 b)) (List.getD E e (0, 0))
def okP (p : Nat × Nat) : Bool := and (Nat.blt p.1 p.2) (Nat.blt p.2 19)
def okF (E : List (Nat × Nat)) (f : Fd) : Bool :=
  and (and (Nat.blt f.x1 f.x2) (and (Nat.blt f.x2 f.x3) (Nat.blt f.x3 19)))
    (and (and (Nat.blt f.e1 51) (and (Nat.blt f.e2 51) (Nat.blt f.e3 51))) (and (isD E f.e1 f.x2 f.x3) (and (isD E f.e2 f.x1 f.x3) (isD E f.e3 f.x1 f.x2))))
noncomputable def hullK (h : Hd) : Bool :=
  and (and (h.E.all okP) (and (h.N.all okP) (nodK ((h.E ++ h.N).map cdE) 0)))
    (and (and (Nat.beq h.E.length 51) (and (Nat.beq h.N.length 120) (Nat.beq h.F.length 34)))
      (and (h.F.all (okF h.E)) (and (nodK (h.F.map cdF) 0) (nodK (h.F.flatMap inc) 0))))

/-! ### Steps of a tree -/
/-- the lane `e` of `T` is replaced by `c` -/
def set8 (T e c : Nat) : Nat := (T -' l8 T e *' Nat.pow 2 (8 *' e)) +' c *' Nat.pow 2 (8 *' e)
/-- `(lo, hi)` is contained in the image of `(lo', hi')` under the permutation `g` of the edges: edge `e` goes to `g e` -/
noncomputable def inK (n : Nat) (g : List Nat) (lo hi lo' hi' : Nat) : Bool :=
  allN n fun e => and (Nat.ble (l8 lo' (sl g e)) (l8 lo e)) (Nat.ble (l8 hi e) (l8 hi' (sl g e)))
end CAP.Face.K
