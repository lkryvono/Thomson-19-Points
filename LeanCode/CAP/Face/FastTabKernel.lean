module

public import CAP.Face.FastKernel
public import CAP.Face.SideTabKernel

/-! # Tests of the constants of the fast test -/

@[expose] public section
namespace CAP.Face.K
set_option linter.unusedVariables false

local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
local infixl:75 " >>' " => Nat.shiftRight

def gt (P : List Nat) (k : Nat) : Nat := List.getD P k 0
/-- `x` is `v` copies of `1` in `n` lanes of the base `b` -/
def onesB (b n v x : Nat) : Bool := Nat.beq (x *' (b -' 1) +' v) (v *' Nat.pow b n)
def tabN (t : T6) (k : Nat) : Nat := List.getD [t.p1, t.p2, t.p3, t.p4, t.p5, t.p6] k 0
/-- the lanes `j` of six tables are the even entries of `P` -/
noncomputable def lanT (t : T6) (P : List Nat) (j : Nat) : Bool := allN 6 fun k => Nat.beq (lw (tabN t k) j) (gt P (2 *' k))
/-- `o1 P₁ + o2 (P₃ + P₅ + P₇ + P₉ + P₁₁)` -/
def odd (o1 o2 : Nat) (P : List Nat) : Nat := o1 *' gt P 1 +' o2 *' ((((gt P 3 +' gt P 5) +' gt P 7) +' gt P 9) +' gt P 11)
/-- six tables with `M` lanes -/
noncomputable def t6T (M : Nat) (t : T6) : Bool := allN 6 fun k => and (Nat.blt (tabN t k) (Nat.pow 18446744073709551616 M)) (allN M fun j => Nat.ble (lw (tabN t k) j) 33554432)
noncomputable def mcT (c : Mc) : Bool :=
  and (and (onesB 18446744073709551616 5 65535 c.M5) (and (onesB 18446744073709551616 4 65535 c.M4) (and (onesB (Nat.pow 18446744073709551616 19) 21 1 c.Sp)
    (onesB 18446744073709551616 19 1 c.O1))))
    (and (onesB (Nat.pow 18446744073709551616 20) 19 1 c.Oc) (and (Nat.beq c.Mk (18446744073709551615 *' c.Oc)) (and (Nat.beq c.OO (c.Oc *' c.O1)) (Nat.beq c.HH (9223372036854775808 *' c.OO)))))

/-! ### The shared vectors -/
def hatN (c : Sc) (k : Nat) : Nat := List.getD [c.h0, c.h1, c.h2, c.h3, c.h4, c.h5] k 0
def gapN (c : Sc) (k : Nat) : Nat := List.getD [c.g0, c.g1, c.g2, c.g3, c.g4, c.g5] k 0
/-- `∑_{h ≤ k} hat_h (a)` -/
noncomputable def cumT (hats : List Nat) (a k : Nat) : Nat := Nat.rec (motive := fun _ => Nat) (ln (gt hats 0) a) (fun k' r => r +' ln (gt hats (Nat.succ k')) a) k
/-- sizes -/
noncomputable def scT (c : Sc) : Bool :=
  and (and (Nat.blt c.BB (Nat.pow 2 6400)) (and (onesB 18446744073709551616 25 4294967295 c.M) (and (onesB 4294967296 50 2147483648 c.H) (Nat.blt c.E (Nat.pow 2 1600)))))
    (and (allN 100 fun j => and (Nat.ble 4629700416936869888 (lw c.BB j)) (Nat.ble (lw c.BB j) 9230372036854775808)) (and (allN 50 fun a => Nat.ble (ln c.E a) 2097151)
      (allN 6 fun k => and (and (Nat.blt (hatN c k) (Nat.pow 2 6400)) (Nat.blt (gapN c k) (Nat.pow 2 6400)))
        (and (allN 100 fun j => and (Nat.ble (lw (hatN c k) j) 4398046511104) (Nat.ble (lw (gapN c k) j) 4398046511104))
          (allN 50 fun j => and (Nat.beq (lw (hatN c k) (50 +' j)) 0) (Nat.beq (lw (gapN c k) j) 0))))))
/-- node `a` -/
noncomputable def scN (o1 o2 oc : Nat) (hats : List Nat) (R : List Row) (c : Sc) (a : Nat) : Bool :=
  and (allN 6 fun k => Nat.beq (lw (hatN c k) (nlK a)) (4294967296 *' ln (gt hats k) a))
    ((fun r => Nat.ble (lw c.BB (nlK a) +' odd o1 o2 r.P) (((9223372036854775808 +' r.I) +' oc) +' (o1 +' 5 *' o2) *' 16777216)) (rwD R a))
/-- interval `i` -/
noncomputable def scI (far o1 o2 : Nat) (hats : List Nat) (R : List Row) (c : Sc) (i : Nat) : Bool :=
  (fun r r' => and (Nat.ble r.e (ln c.E i)) (and (Nat.ble (((lw c.BB (50 +' nlK i) +' r.C) +' 1) +' odd o1 o2 r.Q) (9223372036854775808 +' (o1 +' 5 *' o2) *' 16777216))
    (allN 6 fun k => and (Nat.ble (cumT hats (Nat.succ i) k) (cumT hats i k))
      (Nat.ble ((((1024 *' (cumT hats i k -' cumT hats (Nat.succ i) k)) *' (r'.x -' r.x)) *' 262144)) (lw (gapN c k) (50 +' nlK i) *' far))))) (rwD R i) (rwD R (Nat.succ i))

/-! ### The axis and the grid -/
noncomputable def egT (s : Nat) (g : Eg) : Bool := and (t6T 100 g.t) (and (onesB 18446744073709551616 100 16777216 g.K) (and (onesB 18446744073709551616 100 9223372036854775808 g.H)
  (and (onesB 4294967296 50 (65535 *' s) g.F) (Nat.ble s 256))))
noncomputable def ogT (n : Nat) (g : Og) : Bool := and (t6T (2 *' n +' 2) g.t) (and (onesB 18446744073709551616 (2 *' n +' 2) 16777216 g.K) (and (onesB 18446744073709551616 (2 *' n +' 2) 9223372036854775808 g.H)
  (and (onesB 18446744073709551616 (Nat.succ n) 1 g.O) (and (Nat.blt g.B (Nat.pow 18446744073709551616 (2 *' n +' 2)))
    (allN (2 *' n +' 2) fun j => and (Nat.ble 4611686018427387904 (lw g.B j)) (Nat.blt (lw g.B j) 13835058055282163712))))))
/-- node `a` of `n + 1` -/
noncomputable def ogN (D o1 o2 : Nat) (G : List Gn) (g : Og) (a : Nat) : Bool :=
  (fun q => and (Nat.ble q.r 32768) (and (invR q.r q.I) (and (Nat.beq q.P.length (2 *' D)) (and (cond (Nat.ble 16384 q.r) (valsN (q.r -' 16384) D q.P) (valsT (16384 -' q.r) D q.P))
    (and (lanT g.t q.P a) (Nat.ble ((lw g.B a +' q.l) +' odd o1 o2 q.P) ((9223372036854775808 +' q.I) +' (o1 +' 5 *' o2) *' 16777216))))))) (gnD G a)
/-- the interval `i` of `n` -/
noncomputable def ogI (D n o1 o2 : Nat) (G : List Gn) (g : Og) (i : Nat) : Bool :=
  (fun q q' => and (Nat.blt q'.r q.r) (and (Nat.ble 1 q'.r) (and (invS q.r q'.r q.C) (and (Nat.beq q.Q.length (2 *' D)) (and (cond (Nat.ble 16384 q'.r) (cursN (q'.r -' 16384) (q.r -' 16384) D q.Q)
    (and (Nat.ble q.r 16384) (cursT (16384 -' q.r) (16384 -' q'.r) D q.Q))) (and (lanT g.t q.Q (Nat.succ n +' i))
      (and (Nat.ble ((lw g.B (Nat.succ n +' i) +' q.C) +' odd o1 o2 q.Q) ((9223372036854775808 +' q.l') +' (o1 +' 5 *' o2) *' 16777216))
        (and (Nat.ble q.l' q.l) (Nat.ble q.l' q'.l))))))))) (gnD G i) (gnD G (Nat.succ i))
end CAP.Face.K
