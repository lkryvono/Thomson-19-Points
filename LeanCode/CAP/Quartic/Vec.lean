module

public import CAP.Slab.Kernel
public import CAP.Core.Force

/-!
# The coefficients of a quartic certificate, many at a time (kernel code, `Init` only)

A certificate in `n` symbols says that a quartic form is a sum of squares, plus products of conditions with multipliers, plus products of linear with cubic forms, up to a small error in every
coefficient. All coefficients with the same first two indices `a ≤ b` are the lanes of one number: the coefficient of `z_a z_b z_c z_d` is multiplied by `X^(n c + d)`, `X = 2^w`. In this
form a product of a condition with a multiplier is six products of numbers.

* A matrix is given by its entries, or as `K Kᵀ`; then its form is a sum of squares and no test of definiteness is needed.
* The Gram matrix in the products of two symbols is `L Lᵀ` as well; `L` has one number for every column, with the lanes from the diagonal on.
* All entries are stored and computed with an offset, so that only natural numbers occur; the positive and the negative terms are collected separately and subtracted once.
* Sums are nested terms and not forced: the kernel evaluates them much faster than steps with an accumulator.
-/

@[expose] public section
namespace CAP.Quartic.V
open CAP CAP.Slab.K
set_option linter.unusedVariables false

/-- `∑ d < m, f d X^(s d)` -/
noncomputable def sv (w s m : Nat) (f : Nat → Nat) : Nat := sn m fun d => Nat.shiftLeft (f d) (Nat.mul (Nat.mul w s) d)
/-- `∑ d < m, X^(s d)` -/
noncomputable def on (w s m : Nat) : Nat := Nat.div (Nat.pred (Nat.pow 2 (Nat.mul (Nat.mul w s) m))) (Nat.pred (Nat.pow 2 (Nat.mul w s)))

/-! ### Matrices -/
/-- A matrix with the offset `o`: `e x y` is the entry plus `o`; `r1 x = ∑ y, e x y X^y`, `rn x = ∑ y, e x y X^(n y)`, `fu = ∑ x y, e x y X^(n x + y)`. -/
structure Mat where
  (e : Nat → Nat → Nat) (r1 rn : Nat → Nat) (fu o : Nat)
/-- the lane of the pair `a, b` in the matrix number `k` -/
noncomputable def tr (a b : Nat) : Nat := Nat.add (Nat.div (Nat.mul b (Nat.succ b)) 2) a
noncomputable def tm (n k a b : Nat) : Nat := Nat.add (Nat.mul (tr 0 n) k) (cond (Nat.ble a b) (tr a b) (tr b a))
/-- the symmetric matrix number `k` in `X`, lanes of `u` bits with the offset `2^(u-1)`, one for every pair `a ≤ b` -/
noncomputable def de (n u X k a b : Nat) : Nat := slot u X (tm n k a b)
noncomputable def mD (w n u X k : Nat) : Mat where
  e := de n u X k
  r1 a := sv w 1 n (de n u X k a)
  rn a := sv w n n (de n u X k a)
  fu := sv w n n fun a => sv w 1 n (de n u X k a)
  o := Nat.pow 2 (Nat.pred u)
/-- the entry `(a, k)` of the factor number `j` in `X`, plus the offset; its columns -/
noncomputable def ke (n u X j a k : Nat) : Nat := slot u X (Nat.add (Nat.mul n (Nat.add (Nat.mul n j) k)) a)
noncomputable def kc (w s n u X j k : Nat) : Nat := sv w s n fun a => ke n u X j a k
/-- the sum of the columns -/
noncomputable def ks (w s n u X j : Nat) : Nat := sn n fun k => kc w s n u X j k
/-- the row `a` of `K Kᵀ` with the offset `q = n o²`, `o = 2^(u-1)` -/
noncomputable def kr (w s n u X j a : Nat) : Nat :=
  (fun o => Nat.sub (Nat.add (sn n fun k => Nat.mul (ke n u X j a k) (kc w s n u X j k)) (Nat.mul (Nat.mul (Nat.mul 2 n) (Nat.mul o o)) (on w s n)))
    (Nat.mul o (Nat.add (ks w s n u X j) (Nat.mul (sn n fun k => ke n u X j a k) (on w s n))))) (Nat.pow 2 (Nat.pred u))
/-- the matrix `K Kᵀ` -/
noncomputable def mK (w n u X j : Nat) : Mat where
  e a b := slot w (kr w 1 n u X j a) b
  r1 a := kr w 1 n u X j a
  rn a := kr w n n u X j a
  fu := (fun o => Nat.sub (Nat.add (sn n fun k => Nat.mul (kc w n n u X j k) (kc w 1 n u X j k)) (Nat.mul (Nat.mul (Nat.mul 2 n) (Nat.mul o o)) (on w 1 (Nat.mul n n))))
    (Nat.mul o (Nat.add (Nat.mul (on w n n) (ks w 1 n u X j)) (Nat.mul (ks w n n u X j) (on w 1 n))))) (Nat.pow 2 (Nat.pred u))
  o := Nat.mul n (Nat.mul (Nat.pow 2 (Nat.pred u)) (Nat.pow 2 (Nat.pred u)))
/-- a condition with its multiplier: the products -/
noncomputable def cp (w n : Nat) (A S : Mat) (a b : Nat) : Nat :=
  Nat.add (Nat.add (Nat.add (Nat.mul (A.e a b) S.fu) (Nat.mul (S.e a b) A.fu)) (Nat.add (Nat.mul (A.rn a) (S.r1 b)) (Nat.mul (S.rn a) (A.r1 b))))
    (Nat.add (Nat.add (Nat.mul (S.rn b) (A.r1 a)) (Nat.mul (A.rn b) (S.r1 a))) (Nat.mul (Nat.mul 6 (Nat.mul A.o S.o)) (on w 1 (Nat.mul n n))))
/-- the terms with one offset -/
noncomputable def ct (w n : Nat) (A : Mat) (a b : Nat) : Nat :=
  Nat.add (Nat.add A.fu (Nat.mul (A.e a b) (on w 1 (Nat.mul n n)))) (Nat.add (Nat.mul (on w n n) (Nat.add (A.r1 a) (A.r1 b))) (Nat.mul (Nat.add (A.rn a) (A.rn b)) (on w 1 n)))
noncomputable def cm (w n : Nat) (A S : Mat) (a b : Nat) : Nat := Nat.add (Nat.mul A.o (ct w n S a b)) (Nat.mul S.o (ct w n A a b))
/-- all conditions; the third number is the exponent of the unit -/
noncomputable def cl (f : Mat → Mat → Nat) (M : List (Mat × Mat × Nat)) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun x _ r => Nat.add r (Nat.shiftLeft (f x.1 x.2.1) x.2.2)) M

/-! ### The Gram matrix -/
/-- the number of the product `a ≤ b` of two of `n` symbols, row by row -/
noncomputable def rx (n a b : Nat) : Nat := Nat.add (Nat.sub (Nat.mul a n) (Nat.div (Nat.mul a (Nat.succ a)) 2)) b
/-- `∑ l_k s_k` over the first `j` columns, the column `k` from the lane `j - 1 - k` on; `l_k` is the first of these lanes -/
noncomputable def fp (w : Nat) (L : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun C _ r j => Nat.rec (motive := fun _ => Nat) 0 (fun j _ => Nat.add (r j) (Nat.mul (Nat.mod (Nat.shiftRight C (Nat.mul w j)) (Nat.pow 2 w)) (Nat.shiftRight C (Nat.mul w j)))) j) L
/-- `∑ s_k` -/
noncomputable def fs (w : Nat) (L : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun C _ r j => Nat.rec (motive := fun _ => Nat) 0 (fun j _ => Nat.add (r j) (Nat.shiftRight C (Nat.mul w j))) j) L
/-- The row `i` of `L Lᵀ` from the diagonal on: the lanes are the entries plus `2^(w-2)`. `u`: bits of the lanes of `L`, offset `2^(u-1)`; `N`: the order. -/
noncomputable def gr (w N u : Nat) (L : List Nat) (i : Nat) : Nat :=
  (fun o => Nat.sub (Nat.add (fp w L (Nat.succ i)) (Nat.mul (Nat.add (Nat.pow 2 (Nat.sub w 2)) (Nat.mul (Nat.succ i) (Nat.mul o o))) (on w 1 (Nat.sub N i))))
    (Nat.mul o (Nat.add (fs w L (Nat.succ i)) (Nat.mul (Nat.mod (fs w L (Nat.succ i)) (Nat.pow 2 w)) (on w 1 (Nat.sub N i)))))) (Nat.pow 2 (Nat.pred u))
/-- the lanes of the columns are small -/
noncomputable def lsK (w N u : Nat) (L : List Nat) : Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun C _ r m => and (Nat.beq (Nat.land C (Nat.mul (Nat.pred (Nat.pow 2 u)) (on w 1 m))) C) (r (Nat.pred m))) L N
/-- the lanes `j, …, j + m - 1` -/
noncomputable def cut (w X j m : Nat) : Nat := Nat.mod (Nat.shiftRight X (Nat.mul w j)) (Nat.pow 2 (Nat.mul w m))
/-- the three pairings for the indices `a ≤ b ≤ c` and all `d ≥ c`; every lane has three times the offset -/
noncomputable def g3 (w n : Nat) (G : Nat → Nat) (a b c : Nat) : Nat :=
  Nat.add (Nat.add (cut w (G (rx n a b)) (Nat.sub (rx n c c) (rx n a b)) (Nat.sub n c)) (cut w (G (rx n a c)) (Nat.sub (rx n b c) (rx n a c)) (Nat.sub n c)))
    (cond (Nat.beq a b) (cut w (G (rx n a c)) (Nat.sub (rx n b c) (rx n a c)) (Nat.sub n c))
      (sv w 1 (Nat.sub n c) fun d => slot w (G (rx n a (Nat.add c d))) (Nat.sub (rx n b c) (rx n a (Nat.add c d)))))
/-- `∑ c ≥ b, X^(n c + c) f c` -/
noncomputable def up (w n b : Nat) (f : Nat → Nat) : Nat := sn n fun c => cond (Nat.blt c b) 0 (Nat.shiftLeft (f c) (Nat.mul w (Nat.add (Nat.mul n c) c)))
/-- the Gram matrix for the first two indices `a ≤ b`: `∑ c ≥ b, ∑ d ≥ c` -/
noncomputable def gp (w n : Nat) (G : Nat → Nat) (a b : Nat) : Nat := up w n b (g3 w n G a b)

/-! ### The test -/
/-- the lanes `c ≥ b`, `d ≥ c` -/
noncomputable def sel (w n b : Nat) : Nat := up w n b fun c => on w 1 (Nat.sub n c)
/-- **The lanes of `P - M` with `c ≥ b`, `d ≥ c` are at least `-2^t` and less than `2^t`.** All lanes are less than `2^(w-1)` in absolute value. -/
noncomputable def tst (w n t b P M : Nat) : Bool :=
  frcN (Nat.land (Nat.sub (Nat.add P (Nat.mul (Nat.pow 2 (Nat.pred w)) (on w 1 (Nat.mul n n)))) M) (Nat.mul (Nat.pred (Nat.pow 2 w)) (sel w n b))) fun E =>
  frcN (Nat.mul (Nat.sub (Nat.pow 2 (Nat.pred w)) (Nat.pow 2 t)) (sel w n b)) fun c => and (Nat.ble c E)
    (Nat.beq (Nat.land (Nat.sub E c) (Nat.mul (Nat.pred (Nat.pow 2 (Nat.succ t))) (sel w n b))) (Nat.sub E c))
end CAP.Quartic.V
