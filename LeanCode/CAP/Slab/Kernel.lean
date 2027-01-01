module

public import CAP.PSD.Direct

/-!
# The test of a slab (kernel code, `Init` only)

A slab certificate shows that a stationary configuration `Y` of `n` unit vectors close to a centre `c` has a larger energy than a given number, if one linear function of the
displacement is small (`CAP/Slab/Real.lean`). All numbers are integers with fixed units:

* coordinates of the centre `2^-20`, approximations of `1/s` `2^-44`, of `1/s³` and `1/s⁵` `2^-60`,
* the forms of the pairs `α ⟪x, e⟫² - β |e|²`: `α`, `β` `2^-22`, the bounds `τ` of the loss `2^-20`,
* the final matrix `2^-169`, in the coordinates of `d`, the soft coordinate and the constant.

The certificate gives the numbers; the kernel computes the matrix of the quadratic function `QF` and the traces of the lifting lemma. Reference: `certgen/slab.py`.
-/

@[expose] public section
namespace CAP.Slab.K
open CAP
set_option linter.unusedVariables false

/-! ### Integers -/
/-- `m - n` -/
noncomputable def sb (m n : Nat) : Int := Nat.rec (motive := fun _ => Int) (Int.ofNat (Nat.sub m n)) (fun k _ => Int.negSucc k) (Nat.sub n m)
/-- `-k` -/
noncomputable def nn (k : Nat) : Int := Nat.rec (motive := fun _ => Int) (Int.ofNat 0) (fun m _ => Int.negSucc m) k
noncomputable def ng (x : Int) : Int := Int.rec (motive := fun _ => Int) nn (fun m => Int.ofNat (Nat.succ m)) x
noncomputable def ia (x y : Int) : Int :=
  Int.rec (motive := fun _ => Int) (fun m => Int.rec (motive := fun _ => Int) (fun n => Int.ofNat (Nat.add m n)) (fun n => sb m (Nat.succ n)) y)
    (fun m => Int.rec (motive := fun _ => Int) (fun n => sb n (Nat.succ m)) (fun n => Int.negSucc (Nat.succ (Nat.add m n))) y) x
noncomputable def im (x y : Int) : Int :=
  Int.rec (motive := fun _ => Int) (fun m => Int.rec (motive := fun _ => Int) (fun n => Int.ofNat (Nat.mul m n)) (fun n => nn (Nat.mul m (Nat.succ n))) y)
    (fun m => Int.rec (motive := fun _ => Int) (fun n => nn (Nat.mul (Nat.succ m) n)) (fun n => Int.ofNat (Nat.mul (Nat.succ m) (Nat.succ n))) y) x
noncomputable def is (x y : Int) : Int := ia x (ng y)
/-- `|x|` -/
noncomputable def ab (x : Int) : Nat := Int.rec (motive := fun _ => Nat) (fun m => m) (fun m => Nat.succ m) x
/-- the number `x + 2^z`, or `2^(z+1)` if it is negative -/
noncomputable def lv (z : Nat) (x : Int) : Nat := Int.rec (motive := fun _ => Nat) (fun m => m) (fun _ => Nat.pow 2 (Nat.succ z)) (ia x (Int.ofNat (Nat.pow 2 z)))
/-- `∑ i < n, f i` -/
noncomputable def si (n : Nat) (f : Nat → Int) : Int := Nat.rec (motive := fun _ => Int) (Int.ofNat 0) (fun i r => ia r (f i)) n
noncomputable def sn (n : Nat) (f : Nat → Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun i r => Nat.add r (f i)) n
noncomputable def i3 (f : Nat → Int) : Int := ia (ia (f 0) (f 1)) (f 2)
/-- `f i` for all `i < n` -/
noncomputable def al (n : Nat) (f : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) true (fun i r => and r (f i)) n
def of (n : Nat) : Int := Int.ofNat n
/-- a lane with the offset `o` -/
noncomputable def rd (w o X k : Nat) : Int := sb (slot w X k) o
/-- the lane of a symmetric function of `i, j < m` -/
noncomputable def sy (m i j : Nat) : Nat := cond (Nat.ble i j) (Nat.add (Nat.mul m i) j) (Nat.add (Nat.mul m j) i)
/-! ### The certificate -/
/-- The numbers of a slab. `C`, `E`: centre and soft direction, `W`: weights of the linear function, `U`: approximations of `1/s`, `A`, `B`, `T`: constants of the pairs
(the points are completed by a point `n`), `P`: weights of the rows, `I`: cells of the loss table. `M1`: the final matrix, lanes of `w1` bits with the offset `2^z1`,
`M2`: the matrix with the blocks `N`, `-Cl`, `-Cl`, `K2` of the lifting lemma. -/
structure Dat where
  (n C E W U A B T P I M1 w1 z1 M2 w2 z2 : Nat)
  (Cl Ga MU OM TH CB PN KD : Nat) (kd : Bool) (KC : Int) (T0 LM ET R2 dp dq : Nat)

noncomputable def cc (D : Dat) (i a : Nat) : Int := cond (Nat.blt i D.n) (rd 22 2097152 D.C (Nat.add (Nat.mul 3 i) a)) (of 0)
noncomputable def ev (D : Dat) (i a : Nat) : Int := cond (Nat.blt i D.n) (rd 16 32768 D.E (Nat.add (Nat.mul 3 i) a)) (of 0)
noncomputable def wt (D : Dat) (i j : Nat) : Int := rd 16 32768 D.W (sy D.n i j)
/-- the linear function: `∑ j, w (i, j) c j` -/
noncomputable def lv' (D : Dat) (i a : Nat) : Int := si D.n fun j => im (wt D i j) (cc D j a)
noncomputable def uu (D : Dat) (i j : Nat) : Nat := slot 48 D.U (sy D.n i j)
noncomputable def aa (D : Dat) (i j : Nat) : Nat := slot 32 D.A (sy (Nat.succ D.n) i j)
noncomputable def be (D : Dat) (i j : Nat) : Nat := slot 32 D.B (sy (Nat.succ D.n) i j)
noncomputable def ta (D : Dat) (i j : Nat) : Nat := slot 32 D.T (sy (Nat.succ D.n) i j)
noncomputable def pw (D : Dat) (i j : Nat) : Nat := Nat.succ (slot 16 D.P (sy (Nat.succ D.n) i j))
/-- `N` and `K2`, symmetric matrices of the order `3 n` -/
noncomputable def mN (D : Dat) (i e k f : Nat) : Int :=
  cond (and (Nat.blt i D.n) (Nat.blt k D.n)) (rd D.w2 (Nat.pow 2 D.z2) D.M2 (sy (Nat.mul 6 D.n) (Nat.add (Nat.mul 3 i) e) (Nat.add (Nat.mul 3 k) f))) (of 0)
noncomputable def mK (D : Dat) (i e k f : Nat) : Int :=
  rd D.w2 (Nat.pow 2 D.z2) D.M2 (sy (Nat.mul 6 D.n) (Nat.add (Nat.mul 3 D.n) (Nat.add (Nat.mul 3 i) e)) (Nat.add (Nat.mul 3 D.n) (Nat.add (Nat.mul 3 k) f)))

/-! ### The pairs -/
noncomputable def xx (D : Dat) (i j a : Nat) : Int := is (cc D i a) (cc D j a)
/-- the square of the chord, unit `2^-40` -/
noncomputable def s2 (D : Dat) (i j : Nat) : Nat := ab (i3 fun a => im (xx D i j a) (xx D i j a))
/-- the defect of the norm, unit `2^-40` -/
noncomputable def en (D : Dat) (i : Nat) : Nat := Nat.sub 1099511627776 (ab (i3 fun a => im (cc D i a) (cc D i a)))
noncomputable def v3 (D : Dat) (i j : Nat) : Nat := Nat.shiftRight (Nat.pow (uu D i j) 3) 72
noncomputable def v5 (D : Dat) (i j : Nat) : Nat := Nat.shiftRight (Nat.pow (uu D i j) 5) 160
noncomputable def v8 (D : Dat) (i j : Nat) : Nat := Nat.sub (Nat.mul 8 (v3 D i j)) (Nat.shiftRight (Nat.mul (Nat.add (en D i) (en D j)) (v3 D i j)) 39)
noncomputable def wv (D : Dat) (i j a : Nat) : Int := is (ev D i a) (ev D j a)
/-- the form of the pair at the soft direction, unit `2^-62` -/
noncomputable def bb (D : Dat) (i j a : Nat) : Int :=
  is (im (of (aa D i j)) (im (xx D i j a) (i3 fun e => im (xx D i j e) (wv D i j e)))) (im (of (Nat.shiftLeft (be D i j) 40)) (wv D i j a))
noncomputable def eb (D : Dat) (i j : Nat) : Int := i3 fun a => im (bb D i j a) (wv D i j a)

/-! ### The final matrix -/
noncomputable def dl (a b : Nat) (x : Int) : Int := cond (Nat.beq a b) x (of 0)
def sh (x : Nat) (k : Nat) : Nat := Nat.shiftLeft x k
/-- the part of the pair `i, j` in the block of `i` -/
noncomputable def pd (D : Dat) (i j a b : Nat) : Int :=
  ia (im (of (Nat.pow 2 70)) (is (im (of (Nat.mul 6 (v5 D i j))) (im (xx D i j a) (xx D i j b))) (im (of (v3 D i j)) (ia (im (cc D i a) (xx D i j b)) (im (xx D i j a) (cc D i b))))))
    (dl a b (is (of (sh (uu D i j) 126)) (of (sh (v3 D i j) 111))))
/-- the part of the pair in the block of `i` and `j` -/
noncomputable def po (D : Dat) (i j a b : Nat) : Int :=
  ia (im (of (Nat.pow 2 70)) (ia (im (nn (Nat.mul 6 (v5 D i j))) (im (xx D i j a) (xx D i j b))) (im (of (v3 D i j)) (is (im (cc D i a) (xx D i j b)) (im (xx D i j a) (cc D j b))))))
    (dl a b (of (sh (v3 D i j) 111)))
/-- the equations of the rotations: coefficient of `d i a` -/
noncomputable def gg (D : Dat) (p q i a : Nat) : Int := is (dl a q (cc D i p)) (dl a p (cc D i q))
/-- the parts of a block that are products of two vectors, and the matrix of the lifting lemma -/
noncomputable def cm (D : Dat) (i a j b : Nat) : Int :=
  ia (is (im (of (Nat.mul D.PN 1)) (im (lv' D i a) (lv' D j b))) (im (of (sh D.TH 53)) (mK D i a j b)))
    (im (of (sh D.OM 129)) (ia (ia (im (gg D 0 1 i a) (gg D 0 1 j b)) (im (gg D 1 2 i a) (gg D 1 2 j b))) (im (gg D 2 0 i a) (gg D 2 0 j b))))
/-- the diagonal: the multiple of `|d|²` minus the errors -/
noncomputable def dg (D : Dat) : Int := is (cond D.kd (of (sh D.KD 149)) (nn (sh D.KD 149))) (of (Nat.add (sh D.n 144) (sh 1 156)))
/-- entry of two coordinates -/
noncomputable def mdd (D : Dat) (i a j b : Nat) : Int :=
  ia (cm D i a j b) (cond (Nat.beq i j)
    (ia (ia (si D.n fun k => cond (Nat.beq i k) (of 0) (pd D i k a b)) (im (nn (Nat.mul 8 D.CB)) (si (Nat.succ D.n) fun k => im (bb D i k a) (bb D i k b))))
      (ia (im (of (sh D.MU 124)) (im (cc D i a) (cc D i b))) (dl a b (dg D))))
    (ia (po D i j a b) (im (of (Nat.mul 8 D.CB)) (im (bb D i j a) (bb D i j b)))))
/-- `∑ (i, a), f i a` -/
noncomputable def s3 (D : Dat) (f : Nat → Nat → Int) : Int := si D.n fun i => i3 fun a => f i a
noncomputable def le (D : Dat) : Int := s3 D fun i a => im (lv' D i a) (ev D i a)
/-- `K2 E` -/
noncomputable def ke (D : Dat) (i a : Nat) : Int := s3 D fun j b => im (mK D i a j b) (ev D j b)
/-- entry of a coordinate and the soft coordinate -/
noncomputable def mdl (D : Dat) (i a : Nat) : Int :=
  ia (is (im (of (sh D.TH 53)) (ke D i a)) (im (of D.PN) (im (le D) (lv' D i a)))) (im (of (Nat.mul 4 D.CB)) (si (Nat.succ D.n) fun k => im (eb D i k) (bb D i k a)))
noncomputable def mll (D : Dat) : Int :=
  ia (is (im (of D.PN) (im (le D) (le D))) (im (of (sh D.TH 53)) (s3 D fun i a => im (ev D i a) (ke D i a))))
    (is (of (sh D.T0 80)) (im (of D.CB) (si (Nat.succ D.n) fun i => si (Nat.succ D.n) fun j => im (eb D i j) (eb D i j))))
/-- entry of a coordinate and the constant -/
noncomputable def mdc (D : Dat) (i a : Nat) : Int :=
  si D.n fun k => cond (Nat.beq i k) (of 0) (is (im (of (sh (uu D i k) 107)) (cc D i a)) (im (of (sh (v8 D i k) 89)) (xx D i k a)))
noncomputable def mcc (D : Dat) : Int :=
  ia (is (of (sn D.n fun i => sn D.n fun k => cond (Nat.beq i k) 0 (Nat.mul (Nat.mul 12 (uu D i k)) (Nat.pow 2 125))))
      (of (sn D.n fun i => sn D.n fun k => cond (Nat.beq i k) 0 (sh (Nat.mul (Nat.mul 3 (Nat.add (en D i) (en D k))) (uu D i k)) 85))))
    (is (im (of (Nat.pow 2 119)) D.KC) (of (Nat.add (Nat.mul D.T0 (Nat.mul D.LM D.LM)) (Nat.add (sh (Nat.mul 24 D.ET) 109) (Nat.add (sh (Nat.mul D.n D.n) 133) (sh D.n 135))))))
/-- `f` at the point and the coordinate of the index `r`; the kernel evaluates both numbers first, so that equal terms are recognized -/
noncomputable def at3 {α : Type} (r : Nat) (f : Nat → Nat → α) : α := frcN (Nat.div r 3) fun i => frcN (Nat.mod r 3) fun a => f i a
/-- the entry `r ≤ s` of the final matrix -/
noncomputable def mf (D : Dat) (r s : Nat) : Int :=
  cond (Nat.blt s (Nat.mul 3 D.n)) (at3 r fun i a => at3 s fun j b => mdd D i a j b)
    (cond (Nat.blt r (Nat.mul 3 D.n)) (cond (Nat.beq s (Nat.mul 3 D.n)) (at3 r fun i a => mdl D i a) (at3 r fun i a => mdc D i a))
      (cond (Nat.beq s (Nat.mul 3 D.n)) (mll D) (cond (Nat.beq r (Nat.mul 3 D.n)) (of 0) (mcc D))))
/-- The rows `lo ≤ r < hi` of the final matrix are in the lanes of `M1`. -/
noncomputable def finR (D : Dat) (lo hi : Nat) : Bool :=
  al (Nat.sub hi lo) fun k => frcN (Nat.add lo k) fun r => al (Nat.add (Nat.mul 3 D.n) 2) fun s => cond (Nat.ble r s)
    (and (Nat.beq (slot D.w1 D.M1 (Nat.add (Nat.mul (Nat.add (Nat.mul 3 D.n) 2) r) s)) (lv D.z1 (mf D r s))) (Nat.blt (lv D.z1 (mf D r s)) (Nat.pow 2 (Nat.succ D.z1)))) true
/-- **The final matrix is definite.** -/
noncomputable def finP (D : Dat) (P : PSD.Direct.Par) : Bool :=
  and (Nat.beq P.n (Nat.add (Nat.mul 3 D.n) 2)) (and (Nat.beq P.w D.w1) (and (Nat.beq P.z D.z1) (PSD.Direct.pd P D.M1)))

/-! ### The lifting lemma -/
/-- **The matrix of the blocks is definite**, and its blocks beside the diagonal are `-Cl` times the identity. -/
noncomputable def blkK (D : Dat) (P : PSD.Direct.Par) : Bool :=
  and (and (Nat.beq P.n (Nat.mul 6 D.n)) (and (Nat.beq P.w D.w2) (and (Nat.beq P.z D.z2) (and (Nat.ble D.Cl (Nat.pow 2 D.z2)) (Nat.ble 1 D.Cl)))))
    (and (al (Nat.mul 3 D.n) fun r => al (Nat.mul 3 D.n) fun s =>
      Nat.beq (slot D.w2 D.M2 (Nat.add (Nat.mul (Nat.mul 6 D.n) r) (Nat.add (Nat.mul 3 D.n) s))) (cond (Nat.beq r s) (Nat.sub (Nat.pow 2 D.z2) D.Cl) (Nat.pow 2 D.z2)))
      (PSD.Direct.pd P D.M2))
/-- the block of `N` for the points `i, j` against `i, l` -/
noncomputable def zz (D : Dat) (i j l e f : Nat) : Int := ia (is (mN D i e i f) (mN D i e l f)) (is (mN D j e l f) (mN D j e i f))
/-- the trace of the pairs `i, j` and `i, l`, unit `2^-124` -/
noncomputable def tr (D : Dat) (i j l : Nat) : Int :=
  (fun a b a' b' x y => ia (ia (im (im (im a a') (i3 fun e => im (x e) (y e))) (i3 fun e => im (x e) (i3 fun f => im (zz D i j l e f) (y f))))
      (ng (im (im a b') (i3 fun e => im (x e) (i3 fun f => im (zz D i j l e f) (x f))))))
    (ia (ng (im (im b a') (i3 fun e => im (y e) (i3 fun f => im (zz D i j l e f) (y f))))) (im (im b b') (i3 fun e => zz D i j l e e))))
    (of (aa D i j)) (of (sh (be D i j) 40)) (of (aa D i l)) (of (sh (be D i l) 40)) (xx D i j) (xx D i l)
noncomputable def rw (D : Dat) (i j : Nat) : Nat := cond (Nat.blt i D.n) (sn (Nat.succ D.n) fun l => Nat.mul (ab (tr D i j l)) (pw D i l)) 0
/-- the sum of the row of the pair `i, j` -/
noncomputable def rowT (D : Dat) (i j : Nat) : Bool := Nat.ble (Nat.mul 2 (Nat.add (rw D i j) (rw D j i))) (Nat.mul D.Ga (pw D i j))
/-- **The sums of the rows** of the pairs `i, j` with `lo ≤ i < hi`, `i < j ≤ n` -/
noncomputable def rowK (D : Dat) (lo hi : Nat) : Bool :=
  al (Nat.sub hi lo) fun k => frcN (Nat.add lo k) fun i => al (Nat.sub D.n i) fun q => frcN (Nat.succ (Nat.add i q)) fun j => rowT D i j

/-! ### The pairs and the constants -/
/-- A cell of the loss table: chords in `[s1, s2] / 2^12`, `al / 2^8`, `be / 2^10`, `t / 2^16`. -/
structure LRow where
  (s1 s2 al be t : Nat)
/-- the number `x` lies between `(a - 1)⁴ 2^k` and `(a + 1)⁴ 2^k` -/
noncomputable def nr (x a k : Nat) : Bool := and (Nat.ble (sh (Nat.pow (Nat.sub a 1) 4) k) x) (Nat.ble x (sh (Nat.pow (Nat.succ a) 4) k))
/-- the tests of a pair with the square of the chord `S` -/
noncomputable def prT (S U a b t : Nat) (q : LRow) : Bool :=
  and (and (Nat.ble 185817465094144 (Nat.mul 400 S)) (and (Nat.ble (Nat.mul (Nat.mul U U) S) (Nat.add (Nat.pow 2 128) (Nat.pow 2 86))) (Nat.ble (Nat.pow 2 128) (Nat.add (Nat.mul (Nat.mul U U) S) (Nat.pow 2 86)))))
    (and (and (Nat.ble (sh (Nat.mul q.s1 q.s1) 16) S) (Nat.ble S (sh (Nat.mul q.s2 q.s2) 16)))
      (and (nr (Nat.mul (Nat.pow a 4) (Nat.pow S 9)) (Nat.mul 256 q.al) 384) (and (nr (Nat.mul (Nat.pow b 4) (Nat.pow S 5)) (Nat.mul 64 q.be) 224)
        (Nat.ble (sh (Nat.pow (Nat.add q.t 80) 2) 208) (Nat.mul (Nat.pow t 2) (Nat.pow S 5))))))
noncomputable def prK (D : Dat) (T : List LRow) : Bool :=
  al D.n fun i => al D.n fun j => cond (Nat.beq i j) true (and (Nat.blt (slot 8 D.I (sy D.n i j)) T.length)
    (prT (s2 D i j) (uu D i j) (aa D i j) (be D i j) (ta D i j) (List.getD T (slot 8 D.I (sy D.n i j)) ⟨0, 0, 0, 0, 0⟩)))
/-- the tests of the points: the norm, and the square of `ν` -/
noncomputable def ptK (D : Dat) : Bool := al D.n fun i =>
  and (and (Nat.ble (ab (i3 fun a => im (cc D i a) (cc D i a))) 1099511627776) (Nat.ble 1099511627776 (Nat.add (ab (i3 fun a => im (cc D i a) (cc D i a))) 1048576)))
    (and (Nat.beq (aa D i D.n) 0) (and (Nat.ble (Nat.add (sh D.MU 34) (sh (sn D.n fun j => cond (Nat.beq i j) 0 (ta D i j)) 24)) (Nat.mul (be D i D.n) (be D i D.n)))
      (Nat.ble (Nat.mul (be D i D.n) (be D i D.n)) (Nat.pow 2 47))))
/-- the constants; `K0 = k0 / 2^12` is the range of the loss table -/
noncomputable def ctK (D : Dat) (k0 : Nat) : Bool :=
  and (and (Nat.ble 1 D.Ga) (and (Nat.ble 1 D.dp) (and (Nat.ble 1 D.dq) (Nat.ble D.R2 1099511627776))))
    (and (Nat.ble (Nat.mul 2 D.R2) (sh (Nat.mul k0 k0) 16)) (and (Nat.ble 1 (ab (le D))) (and (Nat.ble 1 D.LM)
      (and (Nat.ble (Nat.mul (Nat.mul 4 (Nat.add D.dq D.dp)) (sh (Nat.mul (Nat.mul D.Ga (Nat.mul (ab (s3 D fun i a => im (lv' D i a) (lv' D i a))) (ab (s3 D fun i a => im (ev D i a) (ev D i a))))) D.R2) 116))
          (sh (Nat.mul (Nat.mul D.TH (Nat.mul D.Cl D.Cl)) (Nat.mul D.dq (Nat.mul (ab (le D)) (ab (le D))))) 164))
        (Nat.ble (sh (Nat.mul (Nat.mul 4 (Nat.add D.dp D.dq)) (Nat.mul D.LM D.LM)) 45) (sh (Nat.mul D.CB D.dp) 80))))))
end CAP.Slab.K
