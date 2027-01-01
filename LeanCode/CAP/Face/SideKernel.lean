module

public import CAP.Face.CubeKernel

/-! # The functions of the sides in lanes

The function of a pair is `1/r - ∑ s_l P_l - 4 μ - loss`. The coefficients `s_l = p_l - q_l` of the Legendre polynomials have the unit `2^-26`.
A table is one number with 100 lanes of 64 bits: values at the 25 nodes with an even number, at the 25 nodes with an odd number, and in the
same order the curvatures on the intervals. All lanes have the unit `2^-50`. After a shift by 24 the values of the even and of the odd nodes fit
together as 50 lanes of 32 bits with the unit `2^-26`, the form of the test of a face. -/

@[expose] public section
namespace CAP.Face.K
set_option linter.unusedVariables false

local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
local infixl:75 " >>' " => Nat.shiftRight

/-- Tables of a degree for a positive and for a negative coefficient. -/
structure Lg where
  (tp tm : Nat)

/-- `∑ |s_l| table_l` and `∑ |s_l|` over the degrees -/
noncomputable def dotS (f : Nat → Nat → Bool) : List Lg → List Nat → List Nat → Nat → Nat → Bool :=
  fun l => List.rec (motive := fun _ => List Nat → List Nat → Nat → Nat → Bool) (fun _ _ s h => f s h)
    (fun t _ ih ps qs s h => List.rec (motive := fun _ => Bool) false (fun p ps' _ => List.rec (motive := fun _ => Bool) false (fun q qs' _ =>
      cond (Nat.ble q p) (frc (p -' q) fun d => and (Nat.ble d 268435456) (frc (s +' d *' t.tp) fun s' => frc (h +' d) fun h' => ih ps' qs' s' h'))
        (frc (q -' p) fun d => and (Nat.ble d 268435456) (frc (s +' d *' t.tm) fun s' => frc (h +' d) fun h' => ih ps' qs' s' h'))) qs) ps) l

/-- Data of a certificate that all pairs share: `bas` holds `1/r + offset - 4 μ - loss` (50 lanes), `lc` holds `2^63 + loss - curvatures` of the
parts that do not depend on the pair (50 lanes). -/
structure Sh where
  (bas lc : Nat)
/-- ones in 50 lanes of 64 bits, highest bits of these lanes, ones in the 32 lowest bits of 25 lanes, `2^1600`, `2^3200` -/
structure Lo where
  (O H M P1 P2 : Nat)

/-- the 50 lanes of 32 bits -/
def mrg (c : Lo) (V : Nat) : Nat := Nat.land (Nat.div (Nat.mod V c.P1) 16777216) c.M +' 4294967296 *' Nat.land (Nat.div (Nat.div V c.P1) 16777216) c.M
/-- **The function of a pair**: its values go to `f` if the curvatures are paid. `cst` is an offset. -/
noncomputable def sideK (c : Lo) (sh : Sh) (cst : Nat) (T : List Lg) (ps qs : List Nat) (f : Nat → Bool) : Bool :=
  dotS (fun R h => frc (h *' 16777216) fun h => and (Nat.ble h cst)
    (and (Nat.beq (Nat.land (sh.lc +' h *' c.O -' Nat.div R c.P2) c.H) c.H)
      (frc (sh.bas +' (Nat.mod R c.P2 +' (cst -' h) *' c.O)) fun V => frc (mrg c V) f))) T ps qs 0 0
end CAP.Face.K
