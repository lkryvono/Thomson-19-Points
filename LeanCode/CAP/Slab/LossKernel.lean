module

public import CAP.TaylorModel.Ops
public import CAP.Slab.Kernel

/-!
# The test of the loss table (kernel code, `Init` only)

A cell of the loss table is an inequality in the variables `u`, `z`, `w` and `s` (`CAP/Slab/Loss.lean`, `LossCell`). It is linear in `s²`, so the two ends of the range of
the chord are enough. Times `ρ³ = (1 + u z)³` it says that a polynomial is positive on a box. The box is divided by a tree, and on every part the polynomial is a Taylor model
in three variables that passes the test of positivity `pos3`. Parts where the new chord is too short are left out.
-/

@[expose] public section
namespace CAP.Slab.K
open CAP CAP.TaylorModel

/-- the context: orders 4, 2, 2 in the variables `u`, `z`, `w` -/
def cL (S B W : Nat) : Ctx := mkCtx3 4 2 2 S B W
/-- the function of a cell on a part, for the two ends of the range of the chord -/
noncomputable def lossG (c : Ctx) (q : LRow) (U Z W : TM) : Bool :=
  withTM (oneP c (mul c U Z)) fun R => withTM (rmul c U U) fun V => withTM (oneM c V) fun Q => withTM (rmul c R R) fun R2 => withTM (rmul c R2 R) fun R3 =>
  withTM (rsub c U (ratQ c 1 2 (mul c Z Q))) fun H => withTM (rmul c H H) fun H2 => withTM (rsub c (ratQ c (Int.ofNat q.al) 256 H2) (cstQ c (Int.ofNat q.be) 1024)) fun F => withTM (rmul c F F) fun F2 =>
  withTM (rmul c Q Q) fun QQ => withTM (ratQ c 3 8 (mul c QQ R3)) fun L1 => withTM (rmul c V Q) fun VQ => withTM (radd c (ratQ c 3 2 R2) (cstQ c 1 2)) fun K => withTM (rmul c VQ K) fun L2 =>
  withTM (rmul c V (rsub c (natM c 2 V) (cstQ c 1 1))) fun X => withTM (rmul c X R) fun L3 => withTM (radd c (rsub c L1 L2) L3) fun Lp => withTM (rsub c Lp (mul c R3 F2)) fun G =>
  withTM (rmul c W W) fun W2 => withTM (rsub c (ratQ c (Int.ofNat (Nat.mul 2 q.t)) 65536 R3) (natM c 4 (mul c W2 G))) fun A =>
  withTM (rmul c W (rsub c (mul c (radd c R3 (natM c 2 R2)) V) R3)) fun B =>
    and (withTM (rsub c A (ratQ c (Int.ofNat (Nat.mul q.s1 q.s1)) 33554432 B)) fun T => pos3 c 9 45 T)
      (withTM (rsub c A (ratQ c (Int.ofNat (Nat.mul q.s2 q.s2)) 33554432 B)) fun T => pos3 c 9 45 T)

/-- A division of the box: a part with the test, a part without admissible points, and the cuts of `u + 1`, `z`, `w` at a multiple of `2^-12`. -/
inductive Bt where
  | leaf
  | out
  | cu (m : Nat) (a b : Bt)
  | cz (m : Nat) (a b : Bt)
  | cw (m : Nat) (a b : Bt)

/-- the test of a box: `u + 1 ∈ [u0, u1]`, `z ∈ [z0, z1]`, `w ∈ [w0, w1]`, multiples of `2^-12` -/
noncomputable def lossB (c : Ctx) (q : LRow) (t : Bt) : Nat → Nat → Nat → Nat → Nat → Nat → Bool :=
  Bt.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Bool)
    (fun u0 u1 z0 z1 w0 w1 => withTM (rf c (addC c true c.twoS 0 (varTM c 1 4096 u0 u1))) fun U => withTM (varTM c 9 4096 z0 z1) fun Z => withTM (varTM c 45 4096 w0 w1) fun W => lossG c q U Z W)
    (fun u0 u1 z0 z1 w0 w1 => and (Nat.ble u1 4096) (Nat.blt (Nat.mul (Nat.mul 200 q.s2) (Nat.sub 16777216 (Nat.mul (Nat.sub 4096 u1) z0))) (Nat.mul 536576 16777216)))
    (fun m _ _ a b u0 u1 z0 z1 w0 w1 => and (and (Nat.blt u0 m) (Nat.blt m u1)) (and (a u0 m z0 z1 w0 w1) (b m u1 z0 z1 w0 w1)))
    (fun m _ _ a b u0 u1 z0 z1 w0 w1 => and (and (Nat.blt z0 m) (Nat.blt m z1)) (and (a u0 u1 z0 m w0 w1) (b u0 u1 m z1 w0 w1)))
    (fun m _ _ a b u0 u1 z0 z1 w0 w1 => and (and (Nat.blt w0 m) (Nat.blt m w1)) (and (a u0 u1 z0 z1 w0 m) (b u0 u1 z0 z1 m w1))) t
/-- **The test of a cell** with displacements up to `k0 / 2^12`: `zm / 2^12` is the largest `z`. -/
noncomputable def lossT (S B W k0 : Nat) (q : LRow) (zm : Nat) (t : Bt) : Bool :=
  and (and (and (Nat.ble 1 q.al) (Nat.ble q.al 576)) (and (Nat.ble 1 q.be) (Nat.ble q.be (Nat.mul 4 q.al)))) (and (and (Nat.ble 1 q.s1) (and (Nat.ble 1 zm) (Nat.ble (Nat.mul k0 4096) (Nat.mul zm q.s1))))
    (lossB (cL S B W) q t 0 8192 0 zm 0 8192))
end CAP.Slab.K
