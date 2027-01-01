module

public import CAP.Slab.Kernel
public import CAP.Core.Force

/-!
# The tests of a local bound of degree four (kernel code, `Init` only)

The bound says that the energy of `n` points on the sphere is larger than a given number if the inner products of the neighbouring points lie in given ranges and the configuration
is neither far from a centre nor in one of several excluded balls. The certificate has two parts.

* **Pairs.** For every pair of points eight symbols `1, z₁, …, z₄, r₁, r₂, s`: the scaled tangential coordinates of both points, their heights and the change of their distance.
  A polynomial `P` of degree four in `1, z₁, …, z₄` lies below the energy of the pair: the difference is a Gram form plus products of conditions with multipliers.
* **All points.** The sum of the polynomials `P` minus the bound is a Gram form in the products of the `m` symbols `1, z` of all points, plus products of conditions with multipliers.

All matrices are packed numbers with lanes of 48 bits and the offset `2^47`. Units: `2^-40`, for the multiplier of the third relation `2^-30`. Reference: `certgen/quartic.py`.
-/

@[expose] public section
namespace CAP.Quartic.K
open CAP CAP.Slab.K
set_option linter.unusedVariables false

/-- an integer as a numeral -/
noncomputable def frI {α : Type} (x : Int) (F : Int → α) : α :=
  Int.rec (motive := fun _ => α) (fun m => frcN m fun m => F (Int.ofNat m)) (fun m => frcN m fun m => F (Int.negSucc m)) x
def off : Nat := 140737488355328
/-- the number of the pair `a ≤ b` -/
noncomputable def tr (a b : Nat) : Nat := Nat.add (Nat.div (Nat.mul b (Nat.succ b)) 2) a
/-- the entry `(a, b)` of the symmetric matrix `k` of order `n` in the packed number `X`: one lane for every pair `a ≤ b` -/
noncomputable def mx (X n k a b : Nat) : Int := rd 48 off X (Nat.add (Nat.mul (tr 0 n) k) (cond (Nat.ble a b) (tr a b) (tr b a)))
/-- twice the symmetrised product of two matrices, summed over the three pairings -/
noncomputable def m6 (A B : Nat → Nat → Int) (a b c d : Nat) : Int :=
  ia (ia (ia (im (A a b) (B c d)) (im (B a b) (A c d))) (ia (im (A a c) (B b d)) (im (B a c) (A b d)))) (ia (im (A a d) (B b c)) (im (B a d) (A b c)))
/-- `x 2^k` -/
noncomputable def sl (k : Nat) (x : Int) : Int := im (of (Nat.pow 2 k)) x
/-- all ordered quadruples below `n` -/
noncomputable def al4 (n : Nat) (f : Nat → Nat → Nat → Nat → Bool) : Bool := al n fun d => al (Nat.succ d) fun c => al (Nat.succ c) fun b => al (Nat.succ b) fun a => f a b c d

/-! ### The pairs -/
/-- the weight of a symbol in the index of a monomial in `1, z₁, …, z₄`: the sums of four weights are different -/
noncomputable def om (x : Nat) : Nat := slot 8 176715989248 x
/-- the coefficients of the polynomial `P` of a pair, times three -/
noncomputable def pe (P a b c d : Nat) : Int := rd 48 off P (Nat.add (Nat.add (om a) (om b)) (Nat.add (om c) (om d)))
/-- is the symbol `1` or `s`?  how often is it `s`? -/
noncomputable def z7 (x : Nat) : Bool := or (Nat.beq x 0) (Nat.beq x 7)
noncomputable def c7 (x : Nat) : Nat := cond (Nat.beq x 7) 1 0
/-- the coefficients of the polynomial in the distance, times three; `Q`: the five numbers -/
noncomputable def qe (Q a b c d : Nat) : Int :=
  cond (and (and (z7 a) (z7 b)) (and (z7 c) (z7 d))) (rd 48 off Q (Nat.add (Nat.add (c7 a) (c7 b)) (Nat.add (c7 c) (c7 d)))) (of 0)
noncomputable def pt (P a b c d : Nat) : Int := cond (and (and (Nat.blt a 5) (Nat.blt b 5)) (and (Nat.blt c 5) (Nat.blt d 5))) (pe P a b c d) (of 0)
/-- The numbers of a pair: `G` Gram matrix (order 36), `S` five multipliers (order 8), `C` the five conditions and relations (order 8), `P` and `Q` as above. -/
structure Pair where
  (G S C P Q : Nat)
/-- twice the left side minus twice the right side, unit `2^-70`; `u`: the shifts of the five products -/
noncomputable def pres (D : Pair) (u : List Nat) (a b c d : Nat) : Int :=
  is (sl 31 (is (is (qe D.Q a b c d) (pt D.P a b c d)) (ia (ia (mx D.G 36 0 (tr a b) (tr c d)) (mx D.G 36 0 (tr a c) (tr b d))) (mx D.G 36 0 (tr a d) (tr b c)))))
    (List.rec (motive := fun _ => Nat → Int) (fun _ => of 0) (fun s _ r k => ia (sl s (m6 (mx D.C 8 k) (mx D.S 8 k) a b c d)) (r (Nat.succ k))) u 0)
noncomputable def pairK (D : Pair) (u : List Nat) (tol : Nat) : Bool := al4 8 fun a b c d => Nat.ble (ab (pres D u a b c d)) tol

/-! ### All points -/
/-- the point of a symbol (0: the constant) -/
noncomputable def pi (a : Nat) : Nat := Nat.div (Nat.succ a) 2
/-- the name of the symbol `a` in the pair of the points `i < j`, 5 if it does not occur -/
noncomputable def nm (i j a : Nat) : Nat := cond (Nat.beq a 0) 0 (cond (Nat.beq (pi a) i) (Nat.sub (Nat.add a 2) (Nat.mul 2 i)) (cond (Nat.beq (pi a) j) (Nat.sub (Nat.add a 4) (Nat.mul 2 j)) 5))
noncomputable def nth (l : List Nat) (i : Nat) : Nat := List.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun x _ r i => Nat.rec (motive := fun _ => Nat) x (fun j _ => r j) i) l i
/-- The numbers of the second part. `P`: the polynomials of the pairs, the list `j` has the pairs `(i, j)`, `i < j`; `E`: three times the bound; `G`: the Gram matrix, one number for
every `b` with the rows `(a, b)`, `a ≤ b`, from the diagonal on, lanes of 40 bits; `M`: conditions, multipliers and shifts; `L`: linear and cubic forms. -/
structure Glob where
  (m : Nat) (P : List (List Nat)) (E : Nat) (G : List Nat) (M : List (Nat × Nat × Nat)) (L : List (Nat × Nat))
noncomputable def pn (P : List (List Nat)) (i j : Nat) : Nat := List.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun x _ r j => Nat.rec (motive := fun _ => Nat) (nth x i) (fun j _ => r j) j) P j
/-- the polynomial of the pair `i < j` of points (numbered from 0) as a form in all symbols -/
noncomputable def ex (P : List (List Nat)) (i j a b c d : Nat) : Int :=
  (fun x y u v => cond (and (and (Nat.blt x 5) (Nat.blt y 5)) (and (Nat.blt u 5) (Nat.blt v 5))) (pe (pn P i j) x y u v) (of 0))
    (nm (Nat.succ i) (Nat.succ j) a) (nm (Nat.succ i) (Nat.succ j) b) (nm (Nat.succ i) (Nat.succ j) c) (nm (Nat.succ i) (Nat.succ j) d)
/-- the sum over all pairs of `N` points -/
noncomputable def exs (P : List (List Nat)) (N a b c d : Nat) : Int := si N fun j => si j fun i => ex P i j a b c d
/-- the first point that occurs -/
noncomputable def fp (p q r s : Nat) : Nat := cond (Nat.beq p 0) (cond (Nat.beq q 0) (cond (Nat.beq r 0) s r) q) p
/-- the coefficients of the sum of the polynomials, for ordered indices: at most one pair contributes if two points occur -/
noncomputable def tg (D : Glob) (N a b c d : Nat) : Int :=
  frcN (fp (pi a) (pi b) (pi c) (pi d)) fun f => frcN (pi d) fun s =>
    cond (Nat.beq f s) (cond (Nat.beq d 0) (is (exs D.P N a b c d) (of D.E)) (exs D.P N a b c d)) (ex D.P (Nat.pred f) (Nat.pred s) a b c d)
/-- `m (m + 1) / 2`; the first lane of the row `(a, b)` in the number `b` -/
noncomputable def nN (m : Nat) : Nat := tr 0 m
noncomputable def st (m b a : Nat) : Nat := Nat.sub (Nat.mul a (Nat.sub (nN m) (tr 0 b))) (Nat.div (Nat.mul a (Nat.pred a)) 2)
def o40 : Nat := 549755813888
/-- the entry of the row `(a, b)` at the pair number `q`, not left of the diagonal -/
noncomputable def ge (D : Glob) (a b q : Nat) : Int := rd 40 o40 (Nat.shiftRight (nth D.G b) (Nat.mul 40 (st D.m b a))) (Nat.sub q (tr a b))
/-- a linear times a cubic form, for ordered indices -/
noncomputable def t3 (a b c : Nat) : Nat := Nat.add (Nat.div (Nat.mul (Nat.mul c (Nat.succ c)) (Nat.add c 2)) 6) (tr a b)
noncomputable def lcK (A C a b c d : Nat) : Int :=
  ia (ia (im (rd 48 off A a) (rd 48 off C (t3 b c d))) (im (rd 48 off A b) (rd 48 off C (t3 a c d)))) (ia (im (rd 48 off A c) (rd 48 off C (t3 a b d))) (im (rd 48 off A d) (rd 48 off C (t3 a b c))))
/-- the products of the certificate, unit `2^-70`, doubled -/
noncomputable def prs (D : Glob) (a b c d : Nat) : Int :=
  ia (List.rec (motive := fun _ => Int) (of 0) (fun x _ r => ia r (sl x.2.2 (m6 (mx x.1 D.m 0) (mx x.2.1 D.m 0) a b c d))) D.M)
    (List.rec (motive := fun _ => Int) (of 0) (fun x _ r => ia r (lcK x.1 x.2 a b c d)) D.L)
/-- the three entries of the Gram matrix for the rows `r1 = (a, b)`, `r2 = (a, c)`, `r3 = (b, c)` -/
noncomputable def gs (r1 r2 r3 a b c d : Nat) : Int :=
  ia (ia (rd 40 o40 r1 (Nat.sub (tr c d) (tr a b))) (rd 40 o40 r2 (Nat.sub (tr b d) (tr a c))))
    (cond (Nat.beq c d) (rd 40 o40 r2 (Nat.sub (tr b d) (tr a c))) (rd 40 o40 r3 (Nat.sub (tr a d) (tr b c))))
/-- **The test of the coefficients** with the third index in `lo, …, lo + k - 1`; `g`: the shift of the Gram matrix. -/
noncomputable def globK (D : Glob) (N g tol lo k : Nat) : Bool := al k fun c => frcN (Nat.add lo c) fun c =>
  frcN (nth D.G c) fun Bc => al (Nat.succ c) fun b => frcN (nth D.G b) fun Bb => frcN (Nat.shiftRight Bc (Nat.mul 40 (st D.m c b))) fun r3 =>
  al (Nat.succ b) fun a => frcN (Nat.shiftRight Bb (Nat.mul 40 (st D.m b a))) fun r1 => frcN (Nat.shiftRight Bc (Nat.mul 40 (st D.m c a))) fun r2 =>
  al (Nat.sub D.m c) fun d => frcN (Nat.add c d) fun d =>
    Nat.ble (ab (is (is (sl 31 (tg D N a b c d)) (sl g (gs r1 r2 r3 a b c d))) (prs D a b c d))) tol

/-! ### Definite matrices -/
/-- the entry `x` as a lane: `2^h x + 2^z` -/
noncomputable def lne (h z : Nat) (x : Int) : Nat := ab (ia (sl h x) (of (Nat.pow 2 z)))
/-- the matrix with the entries `e p q`, `p ≤ q < n`, as one number with lanes of `w` bits -/
noncomputable def pck (n w h z : Nat) (e : Nat → Nat → Int) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun k s => frcN (Nat.sub n (Nat.succ k)) fun p => Nat.add (Nat.shiftLeft s (Nat.mul w n))
    (Nat.shiftLeft (Nat.rec (motive := fun _ => Nat) 0 (fun j r => Nat.add (Nat.shiftLeft r w) (lne h z (e p (Nat.sub n (Nat.succ j))))) (Nat.sub n p)) (Nat.mul w p))) n
/-- **The test of a small definite matrix.** Every lane is compared with the entry. -/
noncomputable def dfK (P : PSD.Direct.Par) (h : Nat) (e : Nat → Nat → Int) : Bool := frcN (pck P.n P.w h P.z e) fun A =>
  and (al P.n fun q => al (Nat.succ q) fun p => and (Int.rec (motive := fun _ => Bool) (fun _ => true) (fun _ => false) (ia (sl h (e p q)) (of (Nat.pow 2 P.z))))
    (Nat.beq (slot P.w A (Nat.add (Nat.mul P.n p) q)) (lne h P.z (e p q)))) (PSD.Direct.pd P A)

/-- a multiplier is zero or definite -/
noncomputable def orK (P : PSD.Direct.Par) (h : Nat) (e : Nat → Nat → Int) : Bool := or (al P.n fun q => al (Nat.succ q) fun p => Nat.beq (ab (e p q)) 0) (dfK P h e)

/-! ### The Gram matrix as one number, for the test of definiteness -/
/-- the entry as a lane of 96 bits: `2^40` times the entry, with the offset `2^80` -/
noncomputable def lan (r k : Nat) : Nat := Nat.add (Nat.mul 1099511627776 (slot 40 r k)) 604462909807314587353088
noncomputable def rowA (m b a : Nat) (r : Nat) : Nat :=
  frcN (tr a b) fun p => Nat.shiftLeft (Nat.rec (motive := fun _ => Nat) 0 (fun k s => Nat.add (Nat.shiftLeft s 96) (lan r (Nat.sub (Nat.sub (nN m) p) (Nat.succ k)))) (Nat.sub (nN m) p)) (Nat.mul 96 p)
/-- the rows one above the other -/
noncomputable def asm (D : Glob) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun b s => frcN (nth D.G b) fun B => Nat.rec (motive := fun _ => Nat) s
    (fun a s => frcN (Nat.shiftRight B (Nat.mul 40 (st D.m b a))) fun r => Nat.add s (Nat.shiftLeft (rowA D.m b a r) (Nat.mul (Nat.mul 96 (nN D.m)) (tr a b)))) (Nat.succ b)) D.m
/-- every lane is compared -/
noncomputable def chk (D : Glob) (A : Nat) : Bool := al D.m fun b => frcN (nth D.G b) fun B => al (Nat.succ b) fun a => frcN (Nat.shiftRight B (Nat.mul 40 (st D.m b a))) fun r =>
  frcN (slot (Nat.mul 96 (nN D.m)) A (tr a b)) fun R => al (Nat.sub (nN D.m) (tr a b)) fun k => Nat.beq (slot 96 R (Nat.add (tr a b) k)) (lan r k)
/-- **The test of the Gram matrix.** -/
noncomputable def psdK (D : Glob) (P : PSD.Direct.Par) : Bool := frcN (asm D) fun A => and (and (and (Nat.beq P.n (nN D.m)) (Nat.beq P.w 96)) (Nat.beq P.z 80)) (and (chk D A) (PSD.Direct.pd P A))
end CAP.Quartic.K
