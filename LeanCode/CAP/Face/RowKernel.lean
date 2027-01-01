module

public import CAP.Face.QuotKernel

/-! # Checker for the functions of one side

The side function of an edge is `1/√(2-2t) - ∑ H_l P_l(t) - 4 μ(t)`, where `μ ≥ 0` is piecewise linear with given values at the nodes. The checker
proves lower bounds `b` at the nodes that pay for the interpolation on both neighbouring intervals. Units: `H` `2^-26`, polynomials `2^-24`, `μ`
`2^-30`, weights of the angles `2^-20`, credits `2^-30`, all sums `2^-50`; the bounds have the offset `2^57`. -/

@[expose] public section
namespace CAP.Face.K
set_option linter.unusedVariables false

local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul

/-- Data of a node and of the interval after it. `I`, `C`: inverse chord and its correction, `e`: credit of the interval, `P`, `Q`: basis functions
and their corrections, both with the offset 1. -/
structure Row where
  (x I C e : Nat)
  (P Q : List Nat)

def dot : List Nat → List Nat → Nat
  | h :: H, p :: P => h *' p +' dot H P
  | _, _ => 0
def sum : List Nat → Nat
  | [] => 0
  | h :: H => h +' sum H

/-- `1/r` at a node and its correction on the interval `x, y`. -/
def invOK (x I : Nat) : Bool := Nat.ble ((I *' I) *' (2 *' (16384 -' x))) 20769187434139310514121985316880384
def invC (x y C : Nat) : Bool :=
  Nat.ble 1 C && Nat.ble ((fun v => v *' v *' 16384) (3 *' ((y -' x) *' (y -' x)) *' 140737488355328))
    (C *' C *' (fun r => (r *' r) *' (r *' r) *' r) (2 *' (16384 -' y)))

/-- The correction of one interval: `lam` is a bound for the weights of the angles, `2 far / 2^14` for the squares of the sides from below. -/
def corr (lam far hs : Nat) (H : List Nat) (r r' : Row) (u u' : Nat) : Nat :=
  mx (lam *' r.e) ((r.C +' (dot H r.Q +' (Nat.div (((u -' u') *' (r'.x -' r.x)) *' 262144) far +' 1))) -' hs *' 16777216)
/-- The test of one node: `M` pays the corrections. -/
def nod (hs : Nat) (H : List Nat) (r : Row) (u b M : Nat) : Bool :=
  Nat.ble (b +' (dot H r.P +' (u *' 4194304 +' M))) (144115188075855872 +' (r.I +' hs *' 16777216))
/-- All nodes; `M` is the correction of the interval before the first node of the list. -/
def chk (lam far hs : Nat) (H : List Nat) : Nat → List Row → List Nat → List Nat → Bool
  | M, r :: R, u :: U, b :: B => (match R, U with
      | r' :: _, u' :: _ => (fun M' => nod hs H r u b (mx M M') && chk lam far hs H M' R U B) (corr lam far hs H r r' u u')
      | [], [] => nod hs H r u b M && (match B with | [] => true | _ => false)
      | _, _ => false)
  | _, _, _, _ => false

end CAP.Face.K
