module

public import CAP.Quartic.VecKernel

/-!
# The conditions of a local bound (kernel code, `Init` only)

The points are `y_i = u₁ b₁ + u₂ b₂ + (1 + ρ) q` in the frame of the point `i` of the chart. A region that is excluded around a configuration `c` has the form
`la ∑ |v_i|² + e₁ |∑ c_i ⊗ v_i|² + ku |u|² < rb`, `v_i = q_i - c_i + u₁ b₁ + u₂ b₂`. The condition is a matrix in the symbols `1, 4 u`; the kernel compares its entries with those of the
formula. Reference: `certgen/quartic/cores.py`.
-/

@[expose] public section
namespace CAP.Quartic.V
open CAP CAP.Slab.K CAP.Quartic.K
set_option linter.unusedVariables false

/-- the frames in decimals: lanes of 22 bits, unit `2^-20`, offset `2^21` -/
noncomputable def ft (T i a k : Nat) : Int := rd 22 2097152 T (Nat.add (Nat.mul 9 i) (Nat.add (Nat.mul 3 a) k))
noncomputable def ftK (D : Chart) (T : Nat) : Bool := al 19 fun i => al 3 fun a => al 3 fun k =>
  Nat.ble (ab (is (im (ft T i a k) (of (nr D i))) (im (of 1048576) (fm D i a k)))) (nr D i)
/-- An excluded region: `C`: the centre, lanes of 22 bits; `la`, `e1` have the unit `2^-12`, `ku` `2^-20`, `rb` `2^-30`. -/
structure Core where
  (C la e1 ku rb : Nat)
noncomputable def cT (C i k : Nat) : Int := rd 22 2097152 C (Nat.add (Nat.mul 3 i) k)
noncomputable def cg (T C i l : Nat) : Int := is (ft T i 2 l) (cT C i l)
/-- the point and the coordinate of a symbol `p ≥ 1` -/
noncomputable def sp (p : Nat) : Nat := Nat.div (Nat.pred p) 2
noncomputable def sa (p : Nat) : Nat := Nat.mod (Nat.pred p) 2
/-- the coefficients of the nine linear functions `∑ c_i ⊗ v_i`, unit `2^-40`, times 4 -/
noncomputable def cw (T C k l p : Nat) : Int :=
  cond (Nat.beq p 0) (im (of 4) (si 19 fun i => im (cT C i k) (cg T C i l))) (im (cT C (sp p) k) (ft T (sp p) (sa p) l))
/-- the coefficients of `∑ |v_i|²`, unit `2^-40`, times 16 -/
noncomputable def cq (T C p q : Nat) : Int :=
  cond (Nat.beq q 0) (im (of 16) (si 19 fun i => i3 fun l => im (cg T C i l) (cg T C i l)))
    (cond (Nat.beq p 0) (im (of 4) (i3 fun l => im (cg T C (sp q) l) (ft T (sp q) (sa q) l)))
      (cond (Nat.beq (sp p) (sp q)) (i3 fun l => im (ft T (sp p) (sa p) l) (ft T (sp q) (sa q) l)) (of 0)))
/-- the entry `p ≤ q` of the matrix of the region, unit `2^-96` -/
noncomputable def ce (T : Nat) (K : Core) (p q : Nat) : Int :=
  ia (ia (im (of (Nat.shiftLeft K.la 40)) (cq T K.C p q)) (im (of K.e1) (i3 fun k => i3 fun l => im (cw T K.C k l p) (cw T K.C k l q))))
    (cond (Nat.beq p q) (cond (Nat.beq p 0) (nn (Nat.shiftLeft K.rb 66)) (of (Nat.shiftLeft K.ku 72))) (of 0))
/-- **The test of the condition number `k` in `X`** (lanes of `u` bits): unit `2^-24`. -/
noncomputable def coreK (T : Nat) (K : Core) (u X k : Nat) : Bool := al 39 fun q => al (Nat.succ q) fun p =>
  Nat.ble (ab (is (im (rd u (Nat.pow 2 (Nat.pred u)) X (tm 39 k p q)) (of (Nat.pow 2 72))) (ce T K p q))) (Nat.pow 2 72)
/-- the condition number 0 is the size -/
noncomputable def sizK (D : Chart) (u X : Nat) : Bool := al 39 fun q => al (Nat.succ q) fun p =>
  ieq (rd u (Nat.pow 2 (Nat.pred u)) X (tm 39 0 p q)) (cond (Nat.beq p q) (cond (Nat.beq p 0) (of D.R) (nn 1024)) (of 0))
/-- the alignment with the chart: the linear form number `k` is the entry `(k, k + 1)` (mod 3) of `∑ y_i ⊗ q_i - q_i ⊗ y_i`, unit `2^-30` -/
noncomputable def lnK (D : Chart) (u A : Nat) : Bool := al 3 fun k => frcN (Nat.mod (Nat.succ k) 3) fun l => and (ieq (rd u (Nat.pow 2 (Nat.pred u)) A (Nat.mul 39 k)) (of 0))
  (al 19 fun i => al 2 fun a => Nat.ble (ab (is (im (rd u (Nat.pow 2 (Nat.pred u)) A (Nat.add (Nat.mul 39 k) (Nat.add (Nat.add (Nat.mul 2 i) a) 1))) (of (Nat.mul (nr D i) (nr D i))))
    (im (of 1073741824) (is (im (fm D i a k) (fm D i 2 l)) (im (fm D i a l) (fm D i 2 k)))))) (Nat.mul (nr D i) (nr D i)))
/-- the conditions of a pair in the numbers `C` (lanes of `u` bits) and `R` -/
noncomputable def cnV (D : Chart) (u i j C R : Nat) : Bool := al 8 fun b => al (Nat.succ b) fun a =>
  and (al 4 fun k => ieq (rd u (Nat.pow 2 (Nat.pred u)) C (tm 8 k a b)) (cv D i j k a b)) (ieq (rd 48 off R (tm 8 0 a b)) (cv D i j 6 a b))
/-- the multiplier of the relation of the distance is small -/
noncomputable def hbK (H m : Nat) : Bool := al 8 fun b => al (Nat.succ b) fun a => Nat.ble (ab (rd 48 off H (tm 8 2 a b))) (Nat.pow 2 m)
/-- **The polynomial in the distance**: the quartic `q ≤ 1 / r` with double contacts at `r₁`, `r₂` and with equality at the largest distance `h`,
`1 / r - q = (r - r₁)² (r - r₂)² (h - r) / (r r₁² r₂² h)`; every coefficient of `3 q` differs by at most one unit. The contacts are the lanes of 16 bits of `c`, unit `2^-12`. -/
noncomputable def qcT (Q M b e k : Nat) (A : Int) : Bool := Nat.ble (ab (is (im (rd 48 off Q k) (of (Nat.mul b M))) (im (of (Nat.mul 3 (Nat.pow 2 e))) A))) (Nat.mul b M)
noncomputable def qcK (D : Chart) (i j Q c : Nat) : Bool :=
  frcN (ds D i j) fun s => frcN (ab (rmN D i j (hi D i j))) fun h => frcN (Nat.shiftLeft (slot 16 c 0) 28) fun r1 => frcN (Nat.shiftLeft (slot 16 c 1) 28) fun r2 =>
  frcN (Nat.add r1 r2) fun e1 => frcN (Nat.mul r1 r2) fun e2 => frcN (Nat.mul (Nat.mul e2 e2) h) fun M =>
  frcN (Nat.add (Nat.mul (Nat.mul 2 (Nat.mul e1 e2)) h) (Nat.mul e2 e2)) fun c0 => frcN (Nat.add (Nat.mul (Nat.add (Nat.mul e1 e1) (Nat.mul 2 e2)) h) (Nat.mul 2 (Nat.mul e1 e2))) fun c1 =>
  frcN (Nat.add (Nat.mul (Nat.mul 2 e1) h) (Nat.add (Nat.mul e1 e1) (Nat.mul 2 e2))) fun c2 => frcN (Nat.add h (Nat.mul 2 e1)) fun c3 =>
  and (Nat.blt 0 M) (and (and
    (qcT Q M 1 80 0 (is (of (Nat.add (Nat.add c0 (Nat.mul c2 (Nat.pow s 2))) (Nat.pow s 4))) (of (Nat.add (Nat.mul c1 s) (Nat.mul c3 (Nat.pow s 3))))))
    (qcT Q M 32 120 1 (is (of (Nat.add (Nat.mul 2 (Nat.mul c2 s)) (Nat.mul 4 (Nat.pow s 3)))) (of (Nat.add c1 (Nat.mul 3 (Nat.mul c3 (Nat.pow s 2))))))))
    (and (qcT Q M 384 160 2 (is (of (Nat.add c2 (Nat.mul 6 (Nat.pow s 2)))) (of (Nat.mul 3 (Nat.mul c3 s)))))
    (and (qcT Q M 2048 200 3 (is (of (Nat.mul 4 s)) (of c3))) (qcT Q M 4096 240 4 (of 1)))))
/-- **All tests of the pair `i < j`.** -/
noncomputable def pairA (D : Chart) (U : Un) (m c i j : Nat) (P : Pn) : Bool :=
  and (and (cnV D U.uC i j P.C P.R) (hbK P.H m)) (and (and (lmK D i j) (qcK D i j P.Q c)) (pairV P U))
end CAP.Quartic.V
