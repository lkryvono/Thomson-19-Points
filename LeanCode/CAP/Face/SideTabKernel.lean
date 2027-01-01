module

public import CAP.Face.PieceTop
public import CAP.Face.LegKernel

/-! # Tests of the tables of the sides and of the grid for the pairs that are no edges -/

@[expose] public section
namespace CAP.Face.K
set_option linter.unusedVariables false

local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
local infixl:75 " >>' " => Nat.shiftRight

def rwD (R : List Row) (i : Nat) : Row := List.getD R i ⟨0, 0, 0, 0, [], []⟩
def ndD (L : List Nd) (i : Nat) : Nd := List.getD L i ⟨0, 0, 0, 0, 0⟩
/-- one row of the axis and the interval after it; `D`: number of the degrees -/
noncomputable def axrT (D far : Nat) (L : List Nd) (R : List Row) (i : Nat) : Bool :=
  (fun r => and (Nat.beq r.x (ndD L i).x) (and (Nat.blt r.x 16384) (and (Nat.ble (r.x +' far) 16384) (and (invOK r.x r.I)
    (and (Nat.beq r.P.length (2 *' D)) (and (Nat.beq r.Q.length (2 *' D)) (valsT r.x D r.P))))))) (rwD R i)
noncomputable def gapT (D : Nat) (L : List Nd) (R : List Row) (i : Nat) : Bool :=
  (fun r r' => and (Nat.blt r.x r'.x) (and (Nat.ble (ndD L i).e r.e) (and (Nat.ble (ndD L (Nat.succ i)).e r.e) (and (invC r.x r'.x r.C) (cursT r.x r'.x D r.Q)))))
    (rwD R i) (rwD R (Nat.succ i))

/-- the lanes `j` of the tables of the degrees against a row: values, curvatures -/
noncomputable def valK (j : Nat) : List Lg → List Nat → Bool :=
  fun l => List.rec (motive := fun _ => List Nat → Bool) (fun P => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) P)
    (fun t _ ih P => List.rec (motive := fun _ => Bool) false (fun x P' _ => List.rec (motive := fun _ => Bool) false (fun y P'' _ =>
      and (Nat.beq (lw t.tp j +' x) 33554432) (and (Nat.beq (lw t.tm j +' y) 33554432) (ih P''))) P') P) l
noncomputable def curK (j : Nat) : List Lg → List Nat → Bool :=
  fun l => List.rec (motive := fun _ => List Nat → Bool) (fun P => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) P)
    (fun t _ ih P => List.rec (motive := fun _ => Bool) false (fun x P' _ => List.rec (motive := fun _ => Bool) false (fun y P'' _ =>
      and (Nat.beq (lw t.tp j) x) (and (Nat.beq (lw t.tm j) y) (and (Nat.ble x 33554432) (and (Nat.ble y 33554432) (ih P''))))) P') P) l
/-- sizes of the tables of the degrees with `M` lanes -/
noncomputable def lgT (M : Nat) (T : List Lg) : Bool := T.all fun t => and (and (Nat.blt t.tp (Nat.pow 18446744073709551616 M)) (Nat.blt t.tm (Nat.pow 18446744073709551616 M)))
  (allN M fun j => and (Nat.ble (lw t.tp j) 33554432) (Nat.ble (lw t.tm j) 33554432))

/-- a system of knots -/
noncomputable def knT (s : Nat) (H : List Nat) : Bool := and (H.all fun h => Nat.blt h (Nat.pow 2 1600))
  (allN 50 fun a => Nat.beq (List.rec (motive := fun _ => Nat) 0 (fun h _ r => ln h a +' r) H) s)

/-- the rows in lanes of 64 bits, the hats of the multiplier -/
noncomputable def rtT (R : List Row) (t : Rt) : Bool := allN 50 fun a => (fun r => and (Nat.beq (lw t.I a) r.I) (and (Nat.beq (lw t.C a) r.C)
  (and (Nat.beq (lw t.e a) r.e) (Nat.beq (lw t.x a) r.x)))) (rwD R a)
noncomputable def huT (hats HU : List Nat) : Bool := and (Nat.beq HU.length hats.length) (allN hats.length fun h =>
  and (Nat.blt (sl HU h) (Nat.pow 2 3200)) (allN 50 fun a => and (Nat.beq (lw (sl HU h) a) (1024 *' ln (sl hats h) a)) (Nat.ble (lw (sl HU h) a) 1048576)))

/-- A node of the grid for the outer pairs: `r = 2^14 (1 - x)`, `1/√(2-2x)`, its correction on the next interval, losses at the node and on the interval,
the functions and their corrections. -/
structure Gn where
  (r I C l l' : Nat)
  (P Q : List Nat)
def gnD (G : List Gn) (a : Nat) : Gn := List.getD G a ⟨0, 0, 0, 0, 0, [], []⟩
/-- node `a` of `n + 1`: rows, lanes of the tables `T` and of `bas` -/
noncomputable def onT (D : Nat) (G : List Gn) (T : List Lg) (bas a : Nat) : Bool :=
  (fun g => and (Nat.ble g.r 32768) (and (invR g.r g.I) (and (Nat.beq g.P.length (2 *' D)) (and (cond (Nat.ble 16384 g.r) (valsN (g.r -' 16384) D g.P) (valsT (16384 -' g.r) D g.P))
    (and (valK a T g.P) (frc (lw bas a) fun b => and (Nat.ble (b +' g.l) (9223372036854775808 +' g.I)) (and (Nat.ble 9223372036854775808 b) (Nat.blt b 13835058055282163712)))))))) (gnD G a)
/-- the interval `i` of `n` -/
noncomputable def oiT (D n : Nat) (G : List Gn) (T : List Lg) (lc i : Nat) : Bool :=
  (fun g g' => and (Nat.blt g'.r g.r) (and (Nat.ble 1 g'.r) (and (invS g.r g'.r g.C) (and (Nat.beq g.Q.length (2 *' D)) (and (cond (Nat.ble 16384 g'.r) (cursN (g'.r -' 16384) (g.r -' 16384) D g.Q)
    (and (Nat.ble g.r 16384) (cursT (16384 -' g.r) (16384 -' g'.r) D g.Q))) (and (curK (Nat.succ n +' i) T g.Q)
      (and (Nat.ble (lw lc i +' g.C) (9223372036854775808 +' g.l')) (and (Nat.ble g.l' g.l) (Nat.ble g.l' g'.l))))))))) (gnD G i) (gnD G (Nat.succ i))
/-- sizes of the lanes of `lc` -/
noncomputable def lcT (n lc : Nat) : Bool := allN (Nat.succ n) fun a => frc (lw lc a) fun b => and (Nat.ble 9223372036854775808 b) (Nat.blt b 13835058055282163712)
end CAP.Face.K
