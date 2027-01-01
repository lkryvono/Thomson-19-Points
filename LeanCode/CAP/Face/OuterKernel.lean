module

public import CAP.Face.SideKernel

/-! # The pairs that are no edges

The function of such a pair is `1/r - ∑ s_l P_l` on the interval `[-1, x_n]` of the product. The grid has the `n + 1` nodes `x_a = -1 + a h`.
A table is one number with `2 (n + 1)` lanes of 64 bits: values at the nodes, then curvatures on the intervals, both in the units of
`SideKernel.lean`. -/

@[expose] public section
namespace CAP.Face.K
set_option linter.unusedVariables false

local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul

/-- `O`, `H`: ones and highest bits of the lanes of the nodes, `P`: `2^(64 (n+1))`, `bas`: highest bits plus `1/r - loss`, `lc`: highest bits
plus loss minus the curvature of `1/r`. -/
structure Ou where
  (O H P bas lc : Nat)
/-- The function is at least `k` (unit `2^-50`) everywhere. -/
noncomputable def outerK (c : Ou) (T : List Lg) (ps qs : List Nat) (k : Nat) : Bool :=
  dotS (fun R h => frc (h *' 16777216) fun h => and (Nat.ble (h +' k) 4611686018427387904)
    (and (Nat.beq (Nat.land (c.lc +' h *' c.O -' Nat.div R c.P) c.H) c.H)
      (Nat.beq (Nat.land ((c.bas +' Nat.mod R c.P) -' (h +' k) *' c.O) c.H) c.H))) T ps qs 0 0
end CAP.Face.K
