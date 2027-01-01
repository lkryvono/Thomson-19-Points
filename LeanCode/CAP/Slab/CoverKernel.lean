module

public import CAP.Slab.Kernel

/-!
# The covering of a ball by slabs (kernel code, `Init` only)

A ball is a table `T` of inner products with a radius: all configurations `Y` with `∑ i, j, (⟪Y i, Y j⟫ - T i j)² ≤ ρ`. A slab takes the part of the ball where the linear function
`∑ i, j, w i j ⟪Y i, Y j⟫` lies between two numbers. The test `cvK` shows that the inner products of such a configuration are close to those of the centre of the slab
(a multiplier `μ` for the linear function, a number `κ` for the square), so that the aligned displacement is as small as the slab allows; `rgK` bounds the linear function.
-/

@[expose] public section
namespace CAP.Slab.K
open CAP

/-- entry of the table of a ball, lanes of 24 bits with the offset `2^22`, unit `2^-20` -/
noncomputable def tb (n T i j : Nat) : Int := rd 24 4194304 T (sy n i j)
/-- the products of the centre, unit `2^-40` -/
noncomputable def gr (D : Dat) (i j : Nat) : Int := i3 fun a => im (cc D i a) (cc D j a)
noncomputable def vv (D : Dat) (T i j : Nat) : Int := is (gr D i j) (im (of 1048576) (tb D.n T i j))
noncomputable def ss (n : Nat) (f : Nat → Nat → Int) : Int := si n fun i => si n fun j => f i j
/-- the linear function at the table, unit `2^-32`, and at the centre, unit `2^-52` -/
noncomputable def zT (D : Dat) (T : Nat) : Int := ss D.n fun i j => im (wt D i j) (tb D.n T i j)
noncomputable def zC (D : Dat) : Int := ss D.n fun i j => im (wt D i j) (gr D i j)

/-- One part of a covering: `lo`, `hi` the range of the linear function, unit `2^-32`; `κ = k / 2^q`; the multiplier `μ = ± M / 2^28`, positive with the lower end. -/
structure Cv where
  (lo hi : Int) (k q M : Nat) (sg : Bool)
/-- `(2 F R2 - R2²)`, the largest admissible distance of the products, unit `2^-80`; `F` is the frame constant of the centre, unit `2^-40` -/
noncomputable def gm (D : Dat) (F : Nat) : Int := is (of (Nat.mul 2 (Nat.mul F D.R2))) (of (Nat.mul D.R2 D.R2))
/-- **The part of a ball lies in the slab.** -/
noncomputable def cvK (D : Dat) (F T RB : Nat) (c : Cv) : Bool :=
  and (Nat.ble 1 c.k) (Int.rec (motive := fun _ => Bool) (fun _ => true) (fun _ => false)
    (is (im (of (Nat.mul (Nat.mul 4 c.k) (Nat.pow 2 c.q))) (gm D F))
      (ia (ia (of (Nat.mul (Nat.mul (Nat.mul 4 c.k) (Nat.add (Nat.pow 2 c.q) c.k)) (sh RB 40)))
          (im (of (Nat.mul (Nat.mul (Nat.mul 4 c.k) (Nat.pow 2 c.q)) (Nat.mul c.M 1048576))) (cond c.sg (is (zT D T) c.lo) (is c.hi (zT D T)))))
        (ia (im (of (Nat.pow 2 (Nat.mul 2 c.q))) (ss D.n fun i j => (fun x => im x x) (is (im (of 2) (vv D T i j)) (im (cond c.sg (of c.M) (nn c.M)) (wt D i j)))))
          (im (of (Nat.mul (Nat.mul 4 c.k) (Nat.pow 2 c.q))) (ss D.n fun i j => (fun x => im x x) (vv D T i j)))))))
/-- `0 ≤ x` -/
noncomputable def ps (x : Int) : Bool := Int.rec (motive := fun _ => Bool) (fun _ => true) (fun _ => false) x
/-- the second moments of the centre, unit `2^-40` -/
noncomputable def sm (D : Dat) (a b : Nat) : Int := si D.n fun i => im (cc D i a) (cc D i b)
/-- **The frame constant**: the matrix of the second moments minus `F` is positive semidefinite. -/
noncomputable def frK (D : Dat) (F : Nat) : Bool :=
  (fun a b c d e g => (fun p q => and (ps (is a (of 1))) (and (ps (is p (of 1))) (ps (is (im p (is (im a c) (im e e))) (im q q))))) (is (im a b) (im d d)) (is (im a g) (im d e)))
    (is (sm D 0 0) (of F)) (is (sm D 1 1) (of F)) (is (sm D 2 2) (of F)) (sm D 0 1) (sm D 0 2) (sm D 1 2)
/-- the radius of the slab is small against the frame constant -/
noncomputable def raK (D : Dat) (F : Nat) : Bool := and (Nat.ble D.R2 (Nat.mul 2 F)) (ps (is (is (of (Nat.pow (Nat.sub (Nat.mul 2 F) D.R2) 2)) (of 1)) (im (of 6) (gm D F))))
/-- the weights of the linear function: `∑ j, |w i j| v j ≤ WN v i`; the form `∑ w ⟪d i, d j⟫` is at most `WN / 2^12 |d|²` -/
noncomputable def wnK (D : Dat) (PV WN : Nat) : Bool := al D.n fun i =>
  Nat.ble (sn D.n fun j => Nat.mul (ab (wt D i j)) (Nat.succ (slot 16 PV j))) (Nat.mul WN (Nat.succ (slot 16 PV i)))
/-- **The range of the soft coordinate** for `lo ≤ ∑ w ⟪Y i, Y j⟫ ≤ hi` -/
noncomputable def rgK (D : Dat) (WN : Nat) (lo hi : Int) : Bool :=
  and (ps (is (im (of D.LM) (le D)) (im (of 524288) (ia (is (im hi (of 1048576)) (zC D)) (of (Nat.mul WN D.R2))))))
    (ps (is (im (of D.LM) (le D)) (im (of 524288) (ia (is (zC D) (im lo (of 1048576))) (of (Nat.mul WN D.R2))))))
/-- the inner slabs: the multiple of `|d|²` is paid by the constant -/
noncomputable def inK (D : Dat) : Bool := and D.kd (ps (is (ng (im D.KC (of 1024))) (of (Nat.mul D.KD D.R2))))
/-- the linear function lies between `lo` and `hi` on the whole ball -/
noncomputable def edK (D : Dat) (T RB : Nat) (lo hi : Int) : Bool :=
  (fun z W2 => and (and (ps (is z lo)) (ps (is hi z))) (and (ps (is (im (is z lo) (is z lo)) (im W2 (of RB)))) (ps (is (im (is hi z) (is hi z)) (im W2 (of RB))))))
    (zT D T) (ss D.n fun i j => im (wt D i j) (wt D i j))
/-- The linear function is `∑ i, |Y i|²`: a ball that is not divided. -/
noncomputable def dgK (D : Dat) : Bool := al D.n fun i => al D.n fun j => Nat.beq (slot 16 D.W (sy D.n i j)) (cond (Nat.beq i j) 36864 32768)
end CAP.Slab.K
