module

public import CAP.TaylorModel.Core2

/-!
# E10, Taylor models: a function of a parameter on cells (kernel code, `Init` only)

The parameter `s` runs through a cell `[lo / den, hi / den]`, which is the image of `[-1, 1]` under
`t ↦ (lo + hi) / (2 den) + (hi - lo) / (2 den) t`. The function is

    s ↦ Σ_k w_k exp(-(s / 2) l_k),

given by pairs `(w_k, L_k)` of a weight and a Taylor model `L_k` of the number `l_k`. For
`l_k = log d_k` this is the Riesz energy `Σ_k w_k d_k^(-s/2)` of a configuration with the squared
distances `d_k` and the multiplicities `w_k`.

The checker `cellsOk` computes the Taylor model of this function on every cell and compares it with
the coefficients `v` and the error `e` of the certificate.

`sqIterR`, `expR` and `powLR` are taken from `AllS/ThomsonCompact/Target/Core.lean` of the source of
T5: the exponential by the series at `F / 2^j` and `j` squarings, with the magnitude bounds reset to
the exact magnitudes after every squaring. Without the resets the bounds of `exp F` grow like
`exp ‖F‖` for negative `F`, and the test `s < 2^B` fails for large exponents.

Reference: `certgen/taylor.py`.
-/

@[expose] public section

namespace CAP.TaylorModel

/-- `j` squarings with exact magnitude resets -/
def sqIterR (c : Ctx) : Nat → TM → TM
  | 0, H => H
  | j + 1, H => sqIterR c j (refresh c (mul c H H))

/-- `exp F = (exp (F/2^j))^(2^j)` with refreshed magnitudes (`j ≤ S`) -/
def expR (c : Ctx) (n j : Nat) (F : TM) : TM :=
  let R := sqIterR c j (refresh c (expSeries c n (smul c false (Nat.pow 2 (Nat.sub c.S j)) 0 F)))
  ⟨R.v, R.a, R.s, R.e, R.ok && Nat.ble j c.S⟩

/-- `exp(-(s/2)·l)` (`= d^(-s/2)` for `l = log d`) with `expR` -/
def powLR (c : Ctx) (nX jX : Nat) (Lg Sv : TM) : TM :=
  let R := expR c nX jX (neg c (mul c (smul c false (Nat.pow 2 (Nat.sub c.S 1)) 0 Sv) Lg))
  ⟨R.v, R.a, R.s, R.e, R.ok && Nat.ble 1 c.S⟩

/-- The model of `t ↦ (lo + hi)/(2 den) + (hi - lo)/(2 den) t`: the midpoint and the radius of the
cell are rounded down to the grid `2^-S`, which gives an error of at most two units. -/
def cellTM (c : Ctx) (den lo hi : Nat) : TM :=
  let M := ratMag c (Nat.add lo hi) (Nat.mul 2 den)
  let R := ratMag c (Nat.sub hi lo) (Nat.mul 2 den)
  let T := ofPQ c (Nat.add M (Nat.mul R (Nat.pow 2 c.W))) 0 0
  ⟨T.v, T.a, T.s, 2, T.ok && Nat.ble M c.maskW && Nat.ble R c.maskW⟩

/-- The model of `t ↦ Σ_k w_k exp(-(s(t)/2) l_k)` for the pairs `(w_k, L_k)`. -/
def energyTM (c : Ctx) (nX jX : Nat) (Sv : TM) : List (Nat × TM) → TM
  | [] => zeroTM
  | x :: L => add c (smul c false (Nat.mul x.1 c.twoS) 0 (powLR c nX jX x.2 Sv)) (energyTM c nX jX Sv L)

/-- One cell `(lo, hi, v, e)`: the model on `[lo/den, hi/den]` has the packed coefficients `v` and
an error of at most `e` units. -/
def cellOk (c : Ctx) (nX jX : Nat) (Ls : List (Nat × TM)) (den : Nat) (x : Nat × Nat × Nat × Nat) : Bool :=
  let Sv := cellTM c den x.1 x.2.1
  let T := energyTM c nX jX Sv Ls
  Sv.ok && T.ok && Nat.blt x.1 x.2.1 && Nat.beq T.v x.2.2.1 && Nat.ble T.e x.2.2.2

/-- All cells. -/
def cellsOk (c : Ctx) (nX jX : Nat) (Ls : List (Nat × TM)) (den : Nat) : List (Nat × Nat × Nat × Nat) → Bool
  | [] => true
  | x :: L => cellOk c nX jX Ls den x && cellsOk c nX jX Ls den L

/-- Every error of the list is at most `E` units. -/
def errsBelow (E : Nat) : List (Nat × Nat × Nat × Nat) → Bool
  | [] => true
  | x :: L => Nat.ble x.2.2.2 E && errsBelow E L

/-- The end points of the cells. -/
def pairs : List (Nat × Nat × Nat × Nat) → List (Nat × Nat)
  | [] => []
  | x :: L => (x.1, x.2.1) :: pairs L

end CAP.TaylorModel
