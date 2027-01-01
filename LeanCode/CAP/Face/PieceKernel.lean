module

public import CAP.Face.BaseKernel
public import CAP.Face.OuterKernel
public import CAP.Face.RowKernel

/-! # A certificate for one triangulation

The certificate proves a lower bound of the energy of all configurations whose hull is the given triangulation and whose edges have products in
given ranges of the grid. Its numbers: a common weight `m` of all angles and a rest `d` for every point (unit `2^-10`), the multiplier `ν` of
the convexity at the edges on six hats (unit `2^-10`), matrices `Λ_l Λ_lᵀ` for the Legendre polynomials of the degrees `l = 1, …` (columns with
entries in the unit `2^-13`), a transfer for every edge (values at the knots), and the bounds of the faces and of the pairs that are no edges. -/

@[expose] public section
namespace CAP.Face.K
set_option linter.unusedVariables false

local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
local infixl:75 " >>' " => Nat.shiftRight

/-- lane `i` of 64 bits -/
def lw (T i : Nat) : Nat := Nat.mod (Nat.shiftRight T (64 *' i)) 18446744073709551616

/-! ### The harmonic part -/
/-- `∑_r λ_r (i) C_r` and `∑_r λ_r (i)` over the columns of a degree; the entries have the offset `2^13` -/
noncomputable def colS (i : Nat) (f : Nat → Nat → Nat → Bool) (l : List Nat) : Nat → Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Bool) (fun s t n => f s t n)
    (fun C _ ih s t n => frc (lw C i) fun x => frc (s +' x *' C) fun s' => frc (t +' x) fun t' => frc (Nat.succ n) fun n' => ih s' t' n') l
/-- the rows of the point `i`, one for every degree: `P = ∑_r λ_r (i) C_r + r 2^26 + A`, `q = 2^13 ∑_r λ_r (i) + a`; `(A, a)` are further terms -/
noncomputable def rowS (O i : Nat) (La : List (List Nat)) : List (Nat × Nat) → (List (Nat × Nat) → Bool) → Bool :=
  List.rec (motive := fun _ => List (Nat × Nat) → (List (Nat × Nat) → Bool) → Bool) (fun _ f => f [])
    (fun l _ ih ad f => colS i (fun s t n => frc (s +' ((n *' 67108864) *' O +' (List.headD ad (0, 0)).1)) fun P => frc (8192 *' t +' (List.headD ad (0, 0)).2) fun q =>
      ih (List.tail ad) fun r => f ((P, q) :: r)) l 0 0 0) La
/-- the rows of all points, the last point first in the recursion -/
noncomputable def rowsS (O : Nat) (La : List (List Nat)) (Ad : List (List (Nat × Nat))) (n : Nat) (f : List (List (Nat × Nat)) → Bool) : Bool :=
  Nat.rec (motive := fun _ => (List (List (Nat × Nat)) → Bool) → Bool) (fun f => f [])
    (fun i ih f => rowS O i La (List.getD Ad i []) fun r => ih fun R => f (R ++ [r])) n f
/-- coefficients of the pair `i, j`: `s_l = p_l - q_l` -/
def psK (r : List (Nat × Nat)) (j : Nat) : List Nat := r.map fun x => lw x.1 j
def qsK (r r' : List (Nat × Nat)) : List Nat := List.zipWith (fun x y => x.2 +' y.2) r r'
def rowAt (R : List (List (Nat × Nat))) (i : Nat) : List (Nat × Nat) := List.getD R i []

/-! ### Transfers -/
/-- `∑_k τ_k H_k` and `∑_k (2^16 - 1 - τ_k) H_k`; `τ` has lanes of 16 bits -/
noncomputable def knK (f : Nat → Nat → Bool) (H : List Nat) : Nat → Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Bool) (fun _ s t => f s t)
    (fun h _ ih τ s t => frc (Nat.mod τ 65536) fun x => frc (s +' x *' h) fun s' => frc (t +' (65535 -' x) *' h) fun t' => frc (τ >>' 16) fun τ' => ih τ' s' t') H

/-- An edge: its ends, the ranges `lo ≤ a < hi` of its nodes, the number of the system of knots, the values at the knots. -/
structure Ed where
  (y z lo hi ks tr : Nat)
/-- A face: its corners, for the opposite edges their numbers and signs, and its bound (`2^31` minus the constant of the test). -/
structure Fa where
  (x1 x2 x3 e1 e2 e3 : Nat) (s1 s2 s3 : Bool) (k : Nat)

/-- the vectors of the two faces at every edge -/
noncomputable def edgesK (c : Lo) (sh : Sh) (cst : Nat) (T : List Lg) (Ks : List (List Nat)) (R : List (List (Nat × Nat))) (f : List (Nat × Nat) → Bool)
    (E : List Ed) : Bool :=
  List.rec (motive := fun _ => (List (Nat × Nat) → Bool) → Bool) (fun f => f [])
    (fun e _ ih f => sideK c sh cst T (psK (rowAt R e.y) e.z) (qsK (rowAt R e.y) (rowAt R e.z)) fun X =>
      knK (fun s t => frc (X +' s) fun a => frc (X +' t) fun b => ih fun r => f ((a, b) :: r)) (List.getD Ks e.ks []) e.tr 0 0) E f

/-- the pairs that are no edges: `(y, z, k)`, sum of the bounds `k` -/
noncomputable def outersK (o : Ou) (T : List Lg) (R : List (List (Nat × Nat))) (l : List (Nat × Nat × Nat)) : Nat → (Nat → Bool) → Bool :=
  List.rec (motive := fun _ => Nat → (Nat → Bool) → Bool) (fun s f => f s)
    (fun p _ ih s f => and (outerK o T (psK (rowAt R p.1) p.2.1) (qsK (rowAt R p.1) (rowAt R p.2.1)) p.2.2) (frc (s +' p.2.2) fun s' => ih s' f)) l

def pick (XL : List (Nat × Nat)) (e : Nat) (s : Bool) : Nat := cond s (List.getD XL e (0, 0)).1 (List.getD XL e (0, 0)).2
def edAt (E : List Ed) (e : Nat) : Ed := List.getD E e ⟨0, 0, 0, 0, 0, 0⟩
/-- the edge `e` has the ends `a, b` -/
def isE (E : List Ed) (e a b : Nat) : Bool := (fun q => or (and (Nat.beq q.y a) (Nat.beq q.z b)) (and (Nat.beq q.y b) (Nat.beq q.z a))) (edAt E e)
/-- all faces; sum of the bounds -/
noncomputable def facesK (LL : Lay) (H4 : Nat) (l : List Sl) (d : Nat) (XL : List (Nat × Nat)) (E : List Ed) (F : List Fa) : Nat → (Nat → Bool) → Bool :=
  List.rec (motive := fun _ => Nat → (Nat → Bool) → Bool) (fun s f => f s)
    (fun a _ ih s f => and (and (isE E a.e1 a.x2 a.x3) (and (isE E a.e2 a.x1 a.x3) (and (isE E a.e3 a.x1 a.x2) (Nat.ble a.k 2147483648))))
      (and (faceT LL H4 l (ln d a.x1) (ln d a.x2) (ln d a.x3) (pick XL a.e1 a.s1) (pick XL a.e2 a.s2) (pick XL a.e3 a.s3) (2147483648 -' a.k)
        (edAt E a.e1).lo (edAt E a.e1).hi (edAt E a.e2).lo (edAt E a.e2).hi (edAt E a.e3).lo (edAt E a.e3).hi)
        (frc (s +' a.k) fun s' => ih s' f))) F

/-! ### The vectors that all sides share -/
/-- The rows of the axis in lanes of 64 bits: `1/r`, its curvature, credit, node. -/
structure Rt where
  (I C e x : Nat)
/-- position of the node `a` in the vectors of `SideKernel.lean` -/
def nlK (a : Nat) : Nat := Nat.div a 2 +' 25 *' Nat.mod a 2
/-- loss at the node `a`: what is missing in `bas`; `U`: values of the multiplier -/
def losN (off : Nat) (sh : Sh) (t : Rt) (U a : Nat) : Nat := (lw t.I a +' off) -' (lw sh.bas (nlK a) +' lw U a *' 4194304)
/-- loss on the interval `i` -/
def losI (far : Nat) (sh : Sh) (t : Rt) (U i : Nat) : Nat :=
  ((lw t.C i +' (Nat.div (((lw U i -' lw U (Nat.succ i)) *' (lw t.x (Nat.succ i) -' lw t.x i)) *' 262144) far +' 1)) +' lw sh.lc (nlK i)) -' 9223372036854775808
noncomputable def shT (n far m off : Nat) (t : Rt) (sh : Sh) (U : Nat) : Bool :=
  and (allN 50 fun a => and (Nat.blt (lw sh.bas a) 36028797018963968) (and (Nat.ble 4611686018427387904 (lw sh.lc a)) (Nat.blt (lw sh.lc a) 13835058055282163712)))
    (and (allN n fun a => Nat.ble (lw sh.bas (nlK a) +' lw U a *' 4194304) (lw t.I a +' off))
      (allN (Nat.pred n) fun i => frc (losI far sh t U i) fun l => and (Nat.ble ((1024 *' m) *' lw t.e i) l)
        (and (Nat.ble l (losN off sh t U i)) (Nat.ble l (losN off sh t U (Nat.succ i))))))
end CAP.Face.K
