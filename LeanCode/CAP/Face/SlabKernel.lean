module

public import CAP.Face.CubeKernel

/-! # The test of a face on all slabs

For the nodes `a, b, c` of the three sides the number
`base a b c + d1 V a b c + d2 V b a c + d3 V c a b + X1 a + X2 b + X3 c + K` has to be at least `2^31`, for all nodes in the ranges of the sides.
A slab holds these numbers for one `a`. The vectors `X` of the sides have lanes of 32 bits; the matrix with the entries `X2 b + X3 c + K` is
formed once for all slabs. All numbers have the unit `2^-26`. -/

@[expose] public section
namespace CAP.Face.K
set_option linter.unusedVariables false

local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
local infixl:75 " >>' " => Nat.shiftRight

/-- A slab: base values and the three angle tables. -/
structure Sl where
  (b v1 v2 v3 : Nat)

/-- Constants of the layout with `n ≤ 50` nodes: ones in all lanes, in the first row, in the first column, in the lanes `51 j`, the mask of the
lanes `52 j`; masks (highest bits) of the first `k` rows and of the first `k` columns. -/
structure Lay where
  (O R1 C1 P63 Md : Nat) (Rm Cm : List Nat)

/-- the matrix with the entries `X2 b + X3 c + K` -/
def matK (L : Lay) (X2 X3 K : Nat) : Nat := Nat.land (X2 *' L.P63) L.Md *' L.R1 +' (X3 *' L.C1 +' K *' L.O)
/-- mask of the rows `lo ≤ b < hi` and of the columns `lo' ≤ c < hi'` -/
def maskK (L : Lay) (lo hi lo' hi' : Nat) : Nat := Nat.land (sl L.Rm hi -' sl L.Rm lo) (sl L.Cm hi' -' sl L.Cm lo')
def slabT (M O C d1 d2 d3 X : Nat) (s : Sl) : Bool :=
  (fun T => Nat.beq (Nat.land T M) M) (s.b +' (d1 *' s.v1 +' (d2 *' s.v2 +' (d3 *' s.v3 +' (C +' Nat.mod X 4294967296 *' O)))))
/-- `k` slabs after the first `j`; `X` is the vector of the first side -/
noncomputable def slabsT (M O C d1 d2 d3 : Nat) (l : List Sl) : Nat → Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Bool) (fun _ k _ => Nat.beq k 0)
    (fun s _ ih j k X => Nat.rec (motive := fun _ => Bool)
      (Nat.rec (motive := fun _ => Bool) true (fun k' _ => and (slabT M O C d1 d2 d3 X s) (frc (X >>' 32) fun X' => ih 0 k' X')) k)
      (fun j' _ => frc (X >>' 32) fun X' => ih j' k X') j) l
/-- the entries of a vector are below `2^28`; `H4` has the four highest bits of 50 lanes -/
def vecOK (H4 X : Nat) : Bool := and (Nat.beq (Nat.land X H4) 0) (Nat.blt X (Nat.pow 2 1600))
/-- **The test of a face**: ranges `lo ≤ a < hi` of the nodes. -/
noncomputable def faceT (L : Lay) (H4 : Nat) (l : List Sl) (d1 d2 d3 X1 X2 X3 K a0 a1 b0 b1 c0 c1 : Nat) : Bool :=
  and (and (and (vecOK H4 X1) (and (vecOK H4 X2) (vecOK H4 X3))) (and (Nat.ble (d1 +' (d2 +' d3)) 1024) (Nat.ble K 2147483648)))
    (and (and (Nat.blt a0 a1) (and (Nat.ble a1 50) (and (Nat.blt b0 b1) (and (Nat.ble b1 50) (and (Nat.blt c0 c1) (Nat.ble c1 50))))))
      (frc (matK L X2 X3 K) fun C => frc (maskK L b0 b1 c0 c1) fun M => slabsT M L.O C d1 d2 d3 l a0 (a1 -' a0) X1))
end CAP.Face.K
