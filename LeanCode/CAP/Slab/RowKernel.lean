module

public import CAP.Slab.Kernel

/-!
# The rows of the lifting lemma with packed numbers (kernel code, `Init` only)

The trace of the pairs `i, j` and `i, l` is `∑ e f g, A (i,j) e f * Z f g * A (i,l) g e` with the block `Z` of `N`. For fixed `i, j` the products `A (i,j) * N` for all `l` are one packed
number: nine lanes for every `l`. The nine products with the entries of `A (i,l)` are then one lane of one product of two numbers. All widths are chosen so that no lane can overflow, so
the test needs no further data but bounds `RW` for the sums of the rows.
-/

@[expose] public section
namespace CAP.Slab.K
open CAP

/-- the width of a lane -/
def ww (D : Dat) : Nat := Nat.add D.w2 164
/-- positive and negative part -/
noncomputable def pp (x : Int) : Nat := Int.rec (motive := fun _ => Nat) (fun m => m) (fun _ => 0) x
noncomputable def qp (x : Int) : Nat := Int.rec (motive := fun _ => Nat) (fun _ => 0) (fun m => Nat.succ m) x
/-- the matrix of the form of a pair -/
noncomputable def fA (D : Dat) (i j e f : Nat) : Int := is (im (of (aa D i j)) (im (xx D i j e) (xx D i j f))) (dl e f (of (sh (be D i j) 40)))
/-- an entry of `N` with its offset -/
noncomputable def nN (D : Dat) (j f l g : Nat) : Nat :=
  cond (and (Nat.blt j D.n) (Nat.blt l D.n)) (slot D.w2 D.M2 (sy (Nat.mul 6 D.n) (Nat.add (Nat.mul 3 j) f) (Nat.add (Nat.mul 3 l) g))) (Nat.pow 2 D.z2)
/-- the row `(j, f)` of `N`: the entry `(l, g)` is in the lane `9 l + g` -/
noncomputable def rN (D : Dat) (j f : Nat) : Nat := sn (Nat.succ D.n) fun l => sn 3 fun g => sh (nN D j f l g) (Nat.mul (ww D) (Nat.add (Nat.mul 9 l) g))
/-- the products of the positive part of `A (i,j)` with the rows of `i` and of the negative part with the rows of `j` -/
noncomputable def gP (D : Dat) (i j p q : Nat) : Nat :=
  sn 3 fun e => sh (sn 3 fun f => Nat.add (Nat.mul (pp (fA D i j e f)) (rN D p f)) (Nat.mul (qp (fA D i j e f)) (rN D q f))) (Nat.mul (ww D) (Nat.mul 3 e))
/-- the offset in all lanes -/
noncomputable def oN (D : Dat) : Nat := sn (Nat.mul 9 (Nat.succ D.n)) fun t => sh (Nat.pow 2 (Nat.add D.w2 80)) (Nat.mul (ww D) t)
/-- the entries of the parts of `A (i,l)` in the opposite order, nine lanes for every `l` -/
noncomputable def pA (D : Dat) (i l : Nat) : Nat := sn 3 fun e => sn 3 fun g => sh (pp (fA D i l g e)) (Nat.mul (ww D) (Nat.sub 8 (Nat.add (Nat.mul 3 e) g)))
noncomputable def qA (D : Dat) (i l : Nat) : Nat := sn 3 fun e => sn 3 fun g => sh (qp (fA D i l g e)) (Nat.mul (ww D) (Nat.sub 8 (Nat.add (Nat.mul 3 e) g)))
/-- the absolute value of the trace: `b`, `c`: nine lanes of the products for `i` and for `l` -/
noncomputable def tF (w b c p q : Nat) : Nat :=
  frcN (slot w (Nat.add (Nat.mul b p) (Nat.mul c q)) 8) fun x => frcN (slot w (Nat.add (Nat.mul b q) (Nat.mul c p)) 8) fun y => Nat.add (Nat.sub x y) (Nat.sub y x)
/-- the sum of the row -/
noncomputable def rwF (D : Dat) (i j : Nat) : Nat :=
  frcN (Nat.sub (Nat.add (oN D) (gP D i j i j)) (gP D i j j i)) fun G => frcN (Nat.mul 9 (ww D)) fun W => frcN (slot W G i) fun b =>
    sn (Nat.succ D.n) fun l => Nat.mul (tF (ww D) b (slot W G l) (pA D i l) (qA D i l)) (pw D i l)
/-- **The sums of the rows** with the bounds `RW`, lanes of `v` bits -/
noncomputable def rowF (D : Dat) (v RW : Nat) : Bool :=
  and (Nat.blt D.z2 D.w2) (and (al D.n fun i => al (Nat.succ D.n) fun j => Nat.ble (rwF D i j) (slot v RW (Nat.add (Nat.mul (Nat.succ D.n) i) j)))
    (al D.n fun i => al (Nat.succ D.n) fun j => cond (Nat.blt i j)
      (Nat.ble (Nat.mul 2 (Nat.add (slot v RW (Nat.add (Nat.mul (Nat.succ D.n) i) j)) (cond (Nat.blt j D.n) (slot v RW (Nat.add (Nat.mul (Nat.succ D.n) j) i)) 0))) (Nat.mul D.Ga (pw D i j))) true))
end CAP.Slab.K
