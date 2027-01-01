module

public import CAP.Quartic.Vec
public import CAP.Quartic.ChartKernel

/-!
# The tests of a local bound of degree four (kernel code, `Init` only)

* **A pair of points**: the polynomial in the distance minus the polynomial `P` in `1, z₁, …, z₄` is a sum of squares plus the conditions times their multipliers.
* **All points**: the sum of the polynomials `P` minus the bound is a sum of squares plus the conditions times their multipliers plus linear times cubic forms.

Every multiplier of a condition is given as `K Kᵀ`, the Gram matrices as `L Lᵀ`; no test of definiteness is needed. All coefficients with the same first two indices are tested at once.
-/

@[expose] public section
namespace CAP.Quartic.V
open CAP CAP.Slab.K CAP.Quartic.K
set_option linter.unusedVariables false

/-- a bound of the coefficients of the products of the conditions -/
noncomputable def cnB (M : List (Mat × Mat × Nat)) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun x _ r => Nat.add r (Nat.shiftLeft (Nat.mul 6 (Nat.mul x.1.o x.2.1.o)) x.2.2)) M
/-- Every lane of a residual is at most `2^(w-2)`: `e`, `B1`: exponent and bound of the polynomials, `N`, `uL`: order and bits of the factor, `B2`: a further bound. -/
noncomputable def bdK (w e B1 N uL : Nat) (M : List (Mat × Mat × Nat)) (B2 : Nat) : Bool :=
  Nat.ble (Nat.add (Nat.add (Nat.shiftLeft B1 e) (Nat.mul 3 (Nat.mul N (Nat.mul (Nat.pow 2 (Nat.pred uL)) (Nat.pow 2 (Nat.pred uL)))))) (Nat.add (cnB M) B2)) (Nat.pow 2 (Nat.sub w 2))

/-! ### The pairs -/
/-- `∑ c ≥ b, ∑ d ≥ c, f c d X^(n c + d)` -/
noncomputable def tv (w n b : Nat) (f : Nat → Nat → Nat) : Nat :=
  sn n fun c => cond (Nat.blt c b) 0 (Nat.shiftLeft (sn n fun d => cond (Nat.blt d c) 0 (Nat.shiftLeft (f c d) (Nat.mul w d))) (Nat.mul (Nat.mul w n) c))
/-- the two relations `(1 + ρ)² + |u|² = 1` as symmetric matrices, lanes of 6 bits with the offset 32 -/
def nrm : Nat := 5633360648372449854164870947007231569174772472655434409358876495291407352555431465127182001352270001976073401917298942519141353504
/-- The numbers of a pair. `L`: the factor of the Gram matrix; `K`: the factors of the multipliers of the four conditions `C`, `H`: the multipliers of the three relations: the norms of
the two points and the relation `R` of the distance. -/
structure Pn where
  (L : List Nat) (K H C R P Q : Nat)
/-- The numbers of bits and the exponents of the units. -/
structure Un where
  (uL uK uC : Nat) (e t : Nat) (s0 s1 s2 s3 s4 s5 s6 : Nat)
/-- conditions and multipliers -/
noncomputable def pM (D : Pn) (U : Un) : List (Mat × Mat × Nat) :=
  [(mD 128 8 U.uC D.C 0, mK 128 8 U.uK D.K 0, U.s0), (mD 128 8 U.uC D.C 1, mK 128 8 U.uK D.K 1, U.s1), (mD 128 8 U.uC D.C 2, mK 128 8 U.uK D.K 2, U.s2), (mD 128 8 U.uC D.C 3, mK 128 8 U.uK D.K 3, U.s3),
    (mD 128 8 6 nrm 0, mD 128 8 48 D.H 0, U.s4), (mD 128 8 6 nrm 1, mD 128 8 48 D.H 1, U.s5), (mD 128 8 48 D.R 0, mD 128 8 48 D.H 2, U.s6)]
/-- three times the coefficients of the two polynomials, plus `2^47` -/
noncomputable def qr (Q a b c d : Nat) : Nat := cond (and (and (z7 a) (z7 b)) (and (z7 c) (z7 d))) (slot 48 Q (Nat.add (Nat.add (c7 a) (c7 b)) (Nat.add (c7 c) (c7 d)))) off
noncomputable def po (P a b c d : Nat) : Nat :=
  cond (and (and (Nat.blt a 5) (Nat.blt b 5)) (and (Nat.blt c 5) (Nat.blt d 5))) (slot 48 P (Nat.add (Nat.add (om a) (om b)) (Nat.add (om c) (om d)))) off
/-- **The test of a pair.** -/
noncomputable def pairV (D : Pn) (U : Un) : Bool :=
  and (and (Nat.beq (List.length D.L) 36) (lsK 128 36 U.uL D.L)) (and (bdK 128 U.e (Nat.pow 2 48) 36 U.uL (pM D U) 0)
    (al 8 fun b => al (Nat.succ b) fun a => tst 128 8 U.t b
      (Nat.add (Nat.add (Nat.shiftLeft (tv 128 8 b (qr D.Q a b)) U.e) (Nat.mul (Nat.mul 3 (Nat.pow 2 126)) (sel 128 8 b))) (cl (fun A S => cm 128 8 A S a b) (pM D U)))
      (Nat.add (Nat.add (Nat.shiftLeft (tv 128 8 b (po D.P a b)) U.e) (gp 128 8 (gr 128 36 U.uL D.L) a b)) (cl (fun A S => cp 128 8 A S a b) (pM D U)))))

/-! ### All points -/
/-- The numbers of the second part. `P`: the polynomials of the pairs, the list `j` has the pairs `(i, j)`, `i < j`; `E`: three times the bound; `L`: the factor of the Gram matrix;
`X`: `nc` conditions, `K`: the factors of their multipliers; `A`: three linear forms, `C`: three cubic forms. -/
structure Gn where
  (P : List (List Nat)) (E : Nat) (L : List Nat) (X K A C nc : Nat)
/-- bits and units; `s`: the exponents of the conditions (lanes of 8 bits) -/
structure Ug where
  (uL uK uX uA uC e t s : Nat)
noncomputable def gM (D : Gn) (U : Ug) : List (Mat × Mat × Nat) :=
  Nat.rec (motive := fun _ => List (Mat × Mat × Nat)) List.nil (fun k r => List.cons (mD 96 39 U.uX D.X k, mK 96 39 U.uK D.K k, slot 8 U.s k) r) D.nc
/-- the symbol `x` of the pair `i < j` as a symbol of all points -/
noncomputable def gx (i j x : Nat) : Nat := cond (Nat.beq x 0) 0 (cond (Nat.ble x 2) (Nat.add (Nat.mul 2 i) x) (Nat.pred (Nat.pred (Nat.add (Nat.mul 2 j) x))))
/-- `∑ g c d X^(39 c' + d')` over `b ≤ c ≤ d < 5`, `c'`, `d'` the symbols of all points; `a`, `b`: names of the first two symbols in the pair, at least 5 if they do not occur -/
noncomputable def pr2 (g : Nat → Nat → Nat) (i j a b : Nat) : Nat :=
  cond (and (Nat.blt a 5) (Nat.blt b 5))
    (sn 5 fun c => cond (Nat.blt c b) 0 (sn 5 fun d => cond (Nat.blt d c) 0 (Nat.shiftLeft (g c d) (Nat.mul 96 (Nat.add (Nat.mul 39 (gx i j c)) (gx i j d)))))) 0
/-- the sum over all pairs of points; if `b` belongs to a point, only the pairs with this point count, and if `a` belongs to another one, only one pair counts -/
noncomputable def ps (a b : Nat) (F : Nat → Nat → Nat) : Nat :=
  cond (Nat.beq (pi b) 0) (sn 19 fun j => sn j fun i => F i j)
    (cond (or (Nat.beq (pi a) 0) (Nat.beq (pi a) (pi b)))
      (sn 19 fun x => cond (Nat.beq x (Nat.pred (pi b))) 0 (cond (Nat.blt x (Nat.pred (pi b))) (F x (Nat.pred (pi b))) (F (Nat.pred (pi b)) x)))
      (F (Nat.pred (pi a)) (Nat.pred (pi b))))
noncomputable def nx (i j a : Nat) : Nat := nm (Nat.succ i) (Nat.succ j) a
/-- the coefficients of the polynomials with their offset, and the lanes that occur -/
noncomputable def tP (P : List (List Nat)) (a b : Nat) : Nat :=
  ps a b fun i j => pr2 (fun c d => slot 48 (pn P i j) (Nat.add (Nat.add (om (nx i j a)) (om (nx i j b))) (Nat.add (om c) (om d)))) i j (nx i j a) (nx i j b)
noncomputable def tO (a b : Nat) : Nat := ps a b fun i j => pr2 (fun _ _ => 1) i j (nx i j a) (nx i j b)
/-- the linear form number `k`, its vectors -/
noncomputable def la (D : Gn) (U : Ug) (k a : Nat) : Nat := slot U.uA D.A (Nat.add (Nat.mul 39 k) a)
noncomputable def lr (D : Gn) (U : Ug) (k s : Nat) : Nat := sv 96 s 39 (la D U k)
/-- `∑ d ≥ b, C a b d X^(s d)` for `a ≤ b`; `jo`: the lanes -/
noncomputable def cr (D : Gn) (U : Ug) (k s a b : Nat) : Nat :=
  Nat.shiftLeft (sv 96 s (Nat.sub 39 b) fun d => slot U.uC D.C (Nat.add (Nat.mul 10660 k) (t3 a b (Nat.add b d)))) (Nat.mul (Nat.mul 96 s) b)
noncomputable def jo (s b : Nat) : Nat := Nat.shiftLeft (on 96 s (Nat.sub 39 b)) (Nat.mul (Nat.mul 96 s) b)
/-- `∑ c ≥ a, ∑ d ≥ c, C a c d X^(39 c + d)` -/
noncomputable def cf (D : Gn) (U : Ug) (k a : Nat) : Nat := sn 39 fun c => cond (Nat.blt c a) 0 (Nat.shiftLeft (cr D U k 1 a c) (Nat.mul 3744 c))
noncomputable def hf (u : Nat) : Nat := Nat.pow 2 (Nat.pred u)
/-- linear times cubic forms: the products -/
noncomputable def lp (D : Gn) (U : Ug) (a b : Nat) : Nat :=
  Nat.add (sn 3 fun k => Nat.add (Nat.add (Nat.mul (la D U k a) (cf D U k b)) (Nat.mul (la D U k b) (cf D U k a))) (Nat.add (Nat.mul (lr D U k 39) (cr D U k 1 a b)) (Nat.mul (cr D U k 39 a b) (lr D U k 1))))
    (Nat.mul (Nat.mul 3 (Nat.mul (hf U.uA) (hf U.uC))) (Nat.add (Nat.add (sel 96 39 a) (sel 96 39 b)) (Nat.add (Nat.mul (on 96 39 39) (jo 1 b)) (Nat.mul (jo 39 b) (on 96 1 39)))))
/-- the terms with one offset -/
noncomputable def lm (D : Gn) (U : Ug) (a b : Nat) : Nat :=
  sn 3 fun k => Nat.add
    (Nat.mul (hf U.uA) (Nat.add (Nat.add (cf D U k a) (cf D U k b)) (Nat.add (Nat.mul (on 96 39 39) (cr D U k 1 a b)) (Nat.mul (cr D U k 39 a b) (on 96 1 39)))))
    (Nat.mul (hf U.uC) (Nat.add (Nat.add (Nat.mul (la D U k a) (sel 96 39 b)) (Nat.mul (la D U k b) (sel 96 39 a))) (Nat.add (Nat.mul (lr D U k 39) (jo 1 b)) (Nat.mul (jo 39 b) (lr D U k 1)))))
/-- **The test of the coefficients of all points** with the second index in `lo, …, lo + m - 1`. -/
noncomputable def globV (D : Gn) (U : Ug) (lo m : Nat) : Bool := al m fun b => frcN (Nat.add lo b) fun b => al (Nat.succ b) fun a => tst 96 39 U.t b
  (Nat.add (Nat.add (Nat.add (Nat.shiftLeft (tP D.P a b) U.e) (Nat.mul (Nat.mul 3 (Nat.pow 2 94)) (sel 96 39 b))) (cl (fun A S => cm 96 39 A S a b) (gM D U))) (lm D U a b))
  (Nat.add (Nat.add (Nat.add (Nat.shiftLeft (Nat.add (Nat.mul off (tO a b)) (cond (Nat.beq b 0) D.E 0)) U.e) (gp 96 39 (gr 96 780 U.uL D.L) a b)) (cl (fun A S => cp 96 39 A S a b) (gM D U))) (lp D U a b))
noncomputable def globB (D : Gn) (U : Ug) : Bool :=
  and (and (Nat.beq (List.length D.L) 780) (lsK 96 780 U.uL D.L)) (and (Nat.blt U.t 90)
    (bdK 96 U.e (Nat.add (Nat.mul 171 off) D.E) 780 U.uL (gM D U) (Nat.mul 12 (Nat.mul (hf U.uA) (hf U.uC)))))
end CAP.Quartic.V
