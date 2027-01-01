module

public import CAP.Quartic.Kernel

/-!
# The data of a local bound and their tests (kernel code, `Init` only)

The centre and the frames are rational: the rows `b₁, b₂, q` of the point `i` are the integers `M i` divided by `n i`, with `M Mᵀ = n²`. The symbols of a pair are
`1, 4 u_i, 4 u_j, 8 ρ_i, 8 ρ_j, 8 σ`, where `u` and `1 + ρ` are the coordinates in the frame and `σ` is the distance minus `S / 2^40`.
-/

@[expose] public section
namespace CAP.Quartic.K
open CAP CAP.Slab.K
set_option linter.unusedVariables false

def o64 : Nat := 9223372036854775808
/-- Frames `F` (lanes of 64 bits, offset `2^63`, order point, row, coordinate) and `N` (lanes of 64 bits); `R`: `16 · 2^10` times the square of the radius; `be`: the constant of the heights,
unit `2^-12`; per pair (index `19 i + j`): `S` distances (48 bits, unit `2^-40`), `L`, `H` limits of `1024 · 8 σ` (32 bits, offset `2^31`), `Tl`, `Th` limits of the inner product
(16 bits, unit `2^-14`, offset `2^15`). -/
structure Chart where
  (F N R be S L H Tl Th : Nat)
noncomputable def fm (D : Chart) (i a k : Nat) : Int := rd 64 o64 D.F (Nat.add (Nat.mul 9 i) (Nat.add (Nat.mul 3 a) k))
noncomputable def nr (D : Chart) (i : Nat) : Nat := slot 64 D.N i
noncomputable def pk2 (i j : Nat) : Nat := Nat.add (Nat.mul 19 i) j
noncomputable def ds (D : Chart) (i j : Nat) : Nat := slot 48 D.S (pk2 i j)
noncomputable def lo (D : Chart) (i j : Nat) : Int := rd 32 2147483648 D.L (pk2 i j)
noncomputable def hi (D : Chart) (i j : Nat) : Int := rd 32 2147483648 D.H (pk2 i j)
noncomputable def tl (D : Chart) (i j : Nat) : Int := rd 16 32768 D.Tl (pk2 i j)
noncomputable def th (D : Chart) (i j : Nat) : Int := rd 16 32768 D.Th (pk2 i j)
noncomputable def ieq (x y : Int) : Bool := Nat.beq (ab (is x y)) 0
/-- **The rows are orthogonal.** -/
noncomputable def frmK (D : Chart) : Bool := al 19 fun i => and (Nat.blt 0 (nr D i))
  (al 3 fun a => al 3 fun b => ieq (i3 fun k => im (fm D i a k) (fm D i b k)) (cond (Nat.beq a b) (of (Nat.mul (nr D i) (nr D i))) (of 0)))
/-- the products of the rows of two frames, times `n i n j` -/
noncomputable def ww (D : Chart) (i j a b : Nat) : Int := i3 fun k => im (fm D i a k) (fm D j b k)
/-- `x / m`, rounded towards zero -/
noncomputable def dv (x : Int) (m : Nat) : Int := Int.rec (motive := fun _ => Int) (fun n => Int.ofNat (Nat.div n m)) (fun n => nn (Nat.div (Nat.succ n) m)) x
def p40 : Nat := 1099511627776
/-- `2^40 c w (a, b)` -/
noncomputable def wr (D : Chart) (i j c a b : Nat) : Int := dv (im (of (Nat.mul c p40)) (ww D i j a b)) (Nat.mul (nr D i) (nr D j))
/-- search in a list -/
noncomputable def lk (l : List (Nat × Int)) (k : Nat) : Int := List.rec (motive := fun _ => Int) (of 0) (fun x _ r => cond (Nat.beq x.1 k) x.2 r) l
/-- the conditions and relations of a pair as symmetric matrices, for `a ≤ b`: size, distance, two heights, two norms, the relation of the distance -/
noncomputable def cv (D : Chart) (i j k a b : Nat) : Int :=
  frcN (Nat.add (Nat.mul 8 a) b) fun q => List.rec (motive := fun _ => Nat → Int) (fun _ => of 0) (fun x _ r k => Nat.rec (motive := fun _ => Int) (lk x q) (fun m _ => r m) k)
    [[(0, of D.R), (9, nn 1024), (18, nn 1024), (27, nn 1024), (36, nn 1024)],
     [(0, ng (im (lo D i j) (hi D i j))), (7, im (of 512) (ia (lo D i j) (hi D i j))), (63, nn 1048576)],
     [(5, of 4096), (9, of D.be), (18, of D.be)],
     [(6, of 4096), (27, of D.be), (36, of D.be)],
     [(5, of 8), (45, of 1), (9, of 4), (18, of 4)],
     [(6, of 8), (54, of 1), (27, of 4), (36, of 4)],
     [(11, wr D i j 4 0 0), (12, wr D i j 4 0 1), (19, wr D i j 4 1 0), (20, wr D i j 4 1 1), (1, wr D i j 16 0 2), (2, wr D i j 16 1 2), (3, wr D i j 16 2 0), (4, wr D i j 16 2 1),
      (14, wr D i j 2 0 2), (22, wr D i j 2 1 2), (29, wr D i j 2 2 0), (37, wr D i j 2 2 1), (5, wr D i j 8 2 2), (6, wr D i j 8 2 2), (46, wr D i j 1 2 2), (7, of (Nat.mul 8 (ds D i j))),
      (63, of p40), (0, ia (is (dv (of (Nat.mul 64 (Nat.mul (ds D i j) (ds D i j)))) p40) (of 140737488355328)) (wr D i j 128 2 2))]] k
/-- numbers in lanes of 48 bits -/
noncomputable def pkL (n : Nat) (e : Nat → Int) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun k s => Nat.add (Nat.shiftLeft s 48) (ab (ia (e (Nat.sub n (Nat.succ k))) (of off)))) n
/-- the pairs `a ≤ b < 8` in their order, lanes of 8 bits: `8 a + b` -/
def prs8 : Nat := 122806908220406676100993248911961398801958480023708711046943895031008060226543351824640
noncomputable def mkC (D : Chart) (i j : Nat) : Nat := pkL 252 fun t => frcN (slot 8 prs8 (Nat.mod t 36)) fun q => cv D i j (Nat.div t 36) (Nat.div q 8) (Nat.mod q 8)
/-- the matrices in the number `C` are the conditions -/
noncomputable def cnK (D : Chart) (i j C : Nat) : Bool := al 7 fun k => al 8 fun b => al (Nat.succ b) fun a => ieq (mx C 8 k a b) (cv D i j k a b)
/-- **The limits of the distance** follow from those of the inner product. With `d = S / 2^40 + L / 2^13`: `d² ≤ 2 - 2 Th`, or `d ≤ 0`; the same for `H`, `Tl`; the distance is at most
`rm = S / 2^40 + H / 2^13`. -/
noncomputable def rmN (D : Chart) (i j : Nat) (x : Int) : Int := ia (of (ds D i j)) (im (of 134217728) x)
noncomputable def ps (x : Int) : Bool := Int.rec (motive := fun _ => Bool) (fun _ => true) (fun _ => false) x
noncomputable def lmK (D : Chart) (i j : Nat) : Bool :=
  and (and (ps (rmN D i j (lo D i j))) (ps (is (im (of 147573952589676412928) (is (of 16384) (th D i j))) (im (rmN D i j (lo D i j)) (rmN D i j (lo D i j))))))
    (and (ps (rmN D i j (hi D i j))) (ps (is (im (rmN D i j (hi D i j)) (rmN D i j (hi D i j))) (im (of 147573952589676412928) (is (of 16384) (tl D i j))))))
/-- **The polynomial in the distance**: every coefficient differs by at most one unit from the coefficient of the bound of `3 / r`. -/
noncomputable def qnK (D : Chart) (i j Q : Nat) : Bool :=
  frcN (ds D i j) fun s => frcN (ab (rmN D i j (hi D i j))) fun r =>
  and (Nat.blt 0 s) (and (Nat.blt 0 r) (and (and
    (Nat.ble (ab (is (im (rd 48 off Q 0) (of s)) (of (Nat.mul 3 (Nat.pow p40 2))))) s)
    (Nat.ble (ab (ia (im (rd 48 off Q 1) (of (Nat.mul 32 (Nat.pow s 2)))) (of (Nat.mul 3 (Nat.pow p40 3))))) (Nat.mul 32 (Nat.pow s 2))))
    (and (Nat.ble (ab (is (im (rd 48 off Q 2) (of (Nat.mul 384 (Nat.pow s 3)))) (of (Nat.mul 3 (Nat.pow p40 4))))) (Nat.mul 384 (Nat.pow s 3)))
    (and (Nat.ble (ab (ia (im (rd 48 off Q 3) (of (Nat.mul 2048 (Nat.pow s 4)))) (of (Nat.mul 3 (Nat.pow p40 5))))) (Nat.mul 2048 (Nat.pow s 4)))
    (Nat.ble (ab (is (im (rd 48 off Q 4) (of (Nat.mul 4096 (Nat.mul (Nat.pow s 4) r)))) (of (Nat.mul 3 (Nat.pow p40 6))))) (Nat.mul 4096 (Nat.mul (Nat.pow s 4) r)))))))
/-- The parameters of the tests of definiteness (order 36 and order 8) with their shifts. -/
structure PP where
  (P36 : PSD.Direct.Par) (h36 : Nat) (P8 : PSD.Direct.Par) (h8 : Nat) (tol b : Nat)
/-- the shifts of the seven products -/
def u7 : List Nat := [20, 10, 17, 17, 30, 30, 0]
/-- **The test of a pair.** `G`, `S`, `P`, `Q`: Gram matrix, multipliers, polynomial, polynomial in the distance. -/
noncomputable def pairT (D : Chart) (A : PP) (i j G S P Q : Nat) : Bool := frcN (mkC D i j) fun C =>
  and (and (cnK D i j C) (and (lmK D i j) (qnK D i j Q))) (and (and (pairK ⟨G, S, C, P, Q⟩ u7 A.tol) (al 8 fun a => al 8 fun b => Nat.ble (ab (mx S 8 6 a b)) (Nat.pow 2 A.b)))
    (and (and (Nat.beq A.P36.n 36) (Nat.beq A.P8.n 8)) (and (dfK A.P36 A.h36 (mx G 36 0)) (al 4 fun k => orK A.P8 A.h8 (mx S 8 k)))))
/-- all pairs `(i, j)` with `i < j` -/
noncomputable def colK (D : Chart) (A : PP) (G S P Q : List (List Nat)) (j : Nat) : Bool := al j fun i =>
  frcN (pn G i j) fun g => frcN (pn S i j) fun s => frcN (pn P i j) fun p => frcN (pn Q i j) fun q => pairT D A i j g s p q
end CAP.Quartic.K
