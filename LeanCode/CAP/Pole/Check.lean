module

public import CAP.TaylorModel.Ops

/-!
# A certificate with one pole (kernel code, `Init` only)

A point `l` of a configuration has exactly three neighbours `c₁, c₂, c₃`, the corners, and three supporting planes pass through
`l` and two corners. Seen from `l`, an object has a direction, given by an angle, and a size:

* a free point: `τ = cot (θ/2)`, where `θ` is its distance from `l`; so `z = cos θ = 1 - 2/(1 + τ²)` and `sin θ = 2 τ/(1 + τ²)`;
* a corner: `T = tan (θ/2)`;  * a plane of the height `s`: `κ = s/√(1 - s²)`.

The certificate is a kernel `K` on the objects, `K(o, o') = Σ_k cos (k d) S_k(o, o')` with the angle `d` between the directions. Its
part for two free points is `Σ_l a_l P_l(⟨y, y'⟩)`. The kernel is positive by construction (`CAP/Pole/Positive.lean`). The other parts
are given by polynomials in `z`, `T` and `κ`, and the checks of this file are the inequalities between `K` and the energy of the
pairs, for `x = cos d`:

* `A`: `K(y, c) + α(y) ≤ 1/|y - c|` for a free point and a corner,
* `B`: `K(y, n) + β(y) ≤ 1/(3 |y - l|)` for a free point below a plane, `τ x ≤ κ`,
* `one`: `K(c, n) + ψ(c) + ψ'(n) ≤ 0` for a corner opposite to the plane,
* `three`: `K(c, c') + η(c) + η(c') ≤ 1/|c - c'|`,
* `four`: `K(n, n') + ξ(n) + ξ(n') ≤ 0`,
* `five`: the balance of a plane and a corner in it, where `x = κ T`.

**The form of the checks.** All of them say that `G ≤ 0` or `G ≤ 1/√R` for a function `G` where a function `g` is not negative. A leaf is a
box in the three variables with a kind and a multiplier `μ`: kind `0` proves `-G - μ g > 0`, and kind `1` proves `1 - R G² - μ g > 0`.
The boxes are nested lists of cuts (`runC`): cuts of the first variable, for every cell cuts of the second one, and for every
pair cuts of `x`. The models of the first variable are computed once for a cell, with a high order in a context of one variable.

The functions are bit-exact with `certgen/pole.py`. Soundness: `CAP/Pole/CheckSound.lean`.
-/

@[expose] public section

namespace CAP.Pole

open CAP.TaylorModel

/-- The data of the checks. All polynomials are lists of integers. The lists `HC`, `HN`, `CC`, `CN`, `NN` contain, for the power `j` of
the second object and for `k`, the polynomial in the first object; the units are `2^-(S + 21)` for `HC`, `HN` and `2^-(3 S)` for the
others. -/
structure PData where
  /-- the orders of the contexts -/
  N1 : Nat
  Nx : Nat
  Ny : Nat
  Nz : Nat
  S : Nat
  B : Nat
  W : Nat
  /-- the cuts are multiples of `1 / den` -/
  den : Nat
  /-- `α(y) = al/6 - β(y)` -/
  al : Int
  be : List Int
  eta : List Int
  psi : List Int
  xi : List Int
  psn : List Int
  HC : List (List (List Int))
  HN : List (List (List Int))
  CC : List (List (List Int))
  CN : List (List (List Int))
  NN : List (List (List Int))
  sC : List Int
  sN : List Int
  /-- the square of the least distance, `T₀²`, `κ₀²`, the largest `κ T`, the constant of `five`: numerators and denominators -/
  sepN : Nat
  sepD : Nat
  t2N : Nat
  t2D : Nat
  k2N : Nat
  k2D : Nat
  kxN : Nat
  kxD : Nat
  uN : Int
  uD : Nat
  /-- the normalized variables `(p t - q) / d` of the corners and of the planes -/
  cp : Nat
  cq : Nat
  cd : Nat
  np : Nat
  nq : Nat
  nd : Nat
  /-- the ends of the ranges of `τ`, `T`, `κ` and of `x + 1`, as multiples of `1 / den` -/
  tE : Nat
  cA : Nat
  cE : Nat
  nA : Nat
  nE : Nat
  xE : Nat
  x1E : Nat

/-- The context of one variable. -/
def PData.c1 (D : PData) : Ctx := mkCtx2 D.N1 0 D.S D.B D.W
/-- The context of three variables. -/
def PData.c3 (D : PData) : Ctx := mkCtx3 D.Nx D.Ny D.Nz D.S D.B D.W
def PData.s2 (D : PData) : Nat := Nat.add (Nat.mul 2 D.Nx) 1
def PData.s3 (D : PData) : Nat := Nat.mul (Nat.add (Nat.mul 2 D.Nx) 1) (Nat.add (Nat.mul 2 D.Ny) 1)

/-! ## Nested cuts -/

/-- The cells of the cuts `l` from `lo` on pass the test `f`, and the last cut satisfies `stop`. -/
noncomputable def runGo {α : Type} (f : Nat → Nat → α → Bool) (stop : Nat → Bool) (l : List (Nat × α)) (lo : Nat) : Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun lo => stop lo)
    (fun x _ ih lo => Nat.blt lo x.1 && (f lo x.1 x.2 && ih x.1)) l lo

/-- `runGo` for a list that is not empty. -/
noncomputable def runC {α : Type} (f : Nat → Nat → α → Bool) (stop : Nat → Bool) (l : List (Nat × α)) (lo : Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun _ _ _ => runGo f stop l lo) l

/-! ## A leaf -/

/-- The functions of a pair of cells: `G = Σ_k T_k(x) S_k + G0`, `R = A - B x`, `g = g0 + g1 x + g2 x²`. -/
structure Pair where
  G0 : TM
  A : TM
  B : TM
  g0 : TM
  g1 : TM
  g2 : TM

/-- The test of a leaf at the model `X` of `x`; `k1` allows the kind `1`. -/
noncomputable def leafOK (c : Ctx) (s2 s3 : Nat) (k1 : Bool) (P : Pair) (X G : TM) (kind mu : Nat) : Bool :=
  withTM (cond (Nat.beq kind 0) (neg c G)
    (withTM (rsub c P.A (mul c X P.B)) (fun R => withTM (rmul c G G) (fun Q => oneM c (mul c R Q))))) (fun f =>
      (Nat.beq kind 0 || k1) && cond (Nat.beq mu 0) (pos3 c s2 s3 f)
        (withTM (radd c P.g1 (mul c X P.g2)) (fun h => withTM (rmul c X h) (fun h => withTM (radd c P.g0 h) (fun g =>
          withTM (rsub c f (smul c false mu 0 g)) (fun f => pos3 c s2 s3 f))))))

/-- The model of `x = u - 1` for `u ∈ [lo / den, hi / den]`. -/
noncomputable def xvar (c : Ctx) (s3 den lo hi : Nat) : TM := rf c (addC c true c.twoS 0 (varTM c s3 den lo hi))

/-- The cuts of `x` for a pair of cells with the coefficients `S`. -/
noncomputable def runX (D : PData) (k1 : Bool) (xe : Nat) (P : Pair) (S : List TM) (l : List (Nat × Nat × Nat)) : Bool :=
  runC (fun lo hi t => withTM (xvar D.c3 D.s3 D.den lo hi) (fun X => withTM (radd D.c3 (clen D.c3 X S) P.G0) (fun G =>
    leafOK D.c3 D.s2 D.s3 k1 P X G t.1 t.2))) (fun e => Nat.ble xe e) l 0

/-! ## The objects -/

/-- The powers `w, w s, w s², …`, `n` of them. -/
noncomputable def powsTM {R : Type} (c : Ctx) (s : TM) (n : Nat) (w : TM) (k : List TM → R) : R :=
  Nat.rec (motive := fun _ => TM → (List TM → R) → R) (fun _ k => k [])
    (fun _ ih w k => withTM (rmul c w s) (fun w' => ih w' (fun l => k (w :: l)))) n w k

/-- `1 / (1 + t²)`. -/
noncomputable def invSq (c : Ctx) (t : TM) : TM := withTM (rmul c t t) (fun q => withTM (oneP c q) (fun q => rinv c q))

/-- The normalized variable of a corner. -/
noncomputable def PData.norC (D : PData) (t : TM) : TM :=
  withTM (ratQ D.c1 (Int.ofNat D.cp) D.cd t) (fun a => rsub D.c1 a (cstQ D.c1 (Int.ofNat D.cq) D.cd))
/-- The normalized variable of a plane. -/
noncomputable def PData.norN (D : PData) (t : TM) : TM :=
  withTM (ratQ D.c1 (Int.ofNat D.np) D.nd t) (fun a => rsub D.c1 a (cstQ D.c1 (Int.ofNat D.nq) D.nd))

/-- `s/4 - e - p/2` for the polynomials `s` (the diagonal of the kernel), `e` and `p`. -/
noncomputable def selfT (c : Ctx) (S : Nat) (t : TM) (s e p : List Int) : TM :=
  withTM (hornR c (Nat.mul 2 S) t s) (fun s => withTM (ratQ c 1 4 s) (fun s => withTM (hornE c t p) (fun p =>
    withTM (ratQ c 1 2 p) (fun p => withTM (hornE c t e) (fun e => rf c (add c s (neg c (add c e p))))))))

/-- A free point on a cell: `k [τ, 1/(1 + τ²), α, β] [σ^k H_k,j(z)]`, as models in the first variable. -/
noncomputable def freeT {R : Type} (D : PData) (H : List (List (List Int))) (lo hi : Nat)
    (k : TM → TM → TM → TM → List (List TM) → R) : R :=
  withTM (varTM D.c1 1 D.den lo hi) (fun t => withTM (invSq D.c1 t) (fun I => withTM (oneM D.c1 (add D.c1 I I)) (fun Z =>
    withTM (rmul D.c1 t I) (fun p => withTM (add D.c1 p p) (fun s => withTM (hornE D.c1 Z D.be) (fun b =>
    withTM (rf D.c1 (addC D.c1 (sgn D.al) (Nat.div (Int.natAbs D.al) 6) 1 (neg D.c1 b))) (fun a =>
    powsTM D.c1 s (List.length (List.headD H [])) (constTM D.c1 false D.c1.twoS 0) (fun pw =>
    withTM (emb D.c1 D.c3 1 D.Nx t) (fun t => withTM (emb D.c1 D.c3 1 D.Nx I) (fun I => withTM (emb D.c1 D.c3 1 D.Nx a) (fun a =>
    withTM (emb D.c1 D.c3 1 D.Nx b) (fun b =>
    mapTMM (fun x : TM × List Int => withTM (hornR D.c1 21 Z x.2) (fun h => withTM (rmul D.c1 x.1 h) (fun h => emb D.c1 D.c3 1 D.Nx h)))
      (List.map (fun r => List.zip pw r) H) (fun L => k t I a b L)))))))))))))

/-- The polynomials of the lists `H` at the model `t`, as models in the first variable. -/
noncomputable def polysT {R : Type} (D : PData) (t : TM) (H : List (List (List Int))) (k : List (List TM) → R) : R :=
  mapTMM (fun p : List Int => withTM (hornR D.c1 (Nat.mul 2 D.S) t p) (fun h => emb D.c1 D.c3 1 D.Nx h)) H k

/-- The variable `t` on a cell, its normalized form `a`, and the model `f t a`: `k a t' a' f'` with `a` in one variable and the other
three as models in the slot `sl` of the order `n`. -/
noncomputable def objT {R : Type} (D : PData) (nor : TM → TM) (sl n lo hi : Nat) (f : TM → TM → TM) (k : TM → TM → TM → TM → R) : R :=
  withTM (varTM D.c1 1 D.den lo hi) (fun t => withTM (nor t) (fun a => withTM (f t a) (fun b =>
    withTM (emb D.c1 D.c3 sl n t) (fun t' => withTM (emb D.c1 D.c3 sl n a) (fun a' => withTM (emb D.c1 D.c3 sl n b) (fun b' => k a t' a' b'))))))

/-! ## The six families -/

/-- The cuts of a family: cuts of the first variable, of the second one, and of `x`. -/
abbrev Cuts := List (Nat × List (Nat × List (Nat × Nat × Nat)))

/-- Four times the product of the two factors `1/(1 + t²)`. -/
noncomputable def fourM (c : Ctx) (I J : TM) : TM := withTM (rmul c I J) (fun p => natM c 4 p)

noncomputable def chkA (D : PData) (l : Cuts) : Bool :=
  runC (fun lo hi l2 => freeT D D.HC lo hi (fun t I a _ L =>
    runC (fun lo hi lx => objT D D.norC D.s2 D.Ny lo hi (fun t _ => invSq D.c1 t) (fun _ u v J => vecH D.c3 v L (fun S =>
      withTM (fourM D.c3 I J) (fun d => withTM (rmul D.c3 t u) (fun p => withTM (rmul D.c3 p p) (fun q => withTM (oneP D.c3 q) (fun q =>
      withTM (rmul D.c3 d q) (fun A => withTM (rmul D.c3 d (add D.c3 p p)) (fun B =>
      withTM (rsub D.c3 A (cstQ D.c3 (Int.ofNat D.sepN) D.sepD)) (fun g =>
      runX D true (Nat.mul 2 D.den) ⟨a, A, B, g, neg D.c3 B, zeroTM⟩ S lx)))))))))) (fun e => Nat.ble D.cE e) l2 D.cA))
    (fun e => Nat.ble D.tE e) l 0

noncomputable def chkB (D : PData) (l : Cuts) : Bool :=
  runC (fun lo hi l2 => freeT D D.HN lo hi (fun t I _ b L => withTM (natM D.c3 36 I) (fun A =>
    runC (fun lo hi lx => objT D D.norN D.s2 D.Ny lo hi (fun t _ => t) (fun _ u v _ => vecH D.c3 v L (fun S =>
      runX D true (Nat.mul 2 D.den) ⟨b, A, zeroTM, u, neg D.c3 t, zeroTM⟩ S lx))) (fun e => Nat.ble D.nE e) l2 D.nA)))
    (fun e => Nat.ble D.tE e) l 0

noncomputable def chk1 (D : PData) (l : Cuts) : Bool :=
  runC (fun lo hi l2 => objT D D.norC 1 D.Nx lo hi (fun _ a => hornE D.c1 a D.psi) (fun a _ _ p => polysT D a D.CN (fun L =>
    runC (fun lo hi lx => objT D D.norN D.s2 D.Ny lo hi (fun _ a => hornE D.c1 a D.psn) (fun _ _ v q => vecH D.c3 v L (fun S =>
      withTM (radd D.c3 p q) (fun G => runX D false D.x1E ⟨G, zeroTM, zeroTM, zeroTM, zeroTM, zeroTM⟩ S lx))))
      (fun e => Nat.ble D.nE e) l2 D.nA))) (fun e => Nat.ble D.cE e) l D.cA

/-- `1 - k (t² + u²)`, `2 k t u`, `-1` for `k = n / d`: the Gram determinant as a polynomial in `x`. -/
noncomputable def gramT {R : Type} (c : Ctx) (n d : Nat) (q p : TM) (k : TM → TM → TM → R) : R :=
  withTM (ratQ c (Int.ofNat n) d q) (fun a => withTM (oneM c a) (fun a => withTM (ratQ c (Int.ofNat (Nat.mul 2 n)) d p) (fun b =>
    withTM (constTM c true c.twoS 0) (fun e => k a b e))))

noncomputable def chk3 (D : PData) (l : Cuts) : Bool :=
  runC (fun lo1 hi l2 => objT D D.norC 1 D.Nx lo1 hi (fun t _ => invSq D.c1 t) (fun a t _ I => withTM (hornE D.c1 a D.eta) (fun e =>
    withTM (emb D.c1 D.c3 1 D.Nx e) (fun e => polysT D a D.CC (fun L =>
    runC (fun lo hi lx => objT D D.norC D.s2 D.Ny lo hi (fun t _ => invSq D.c1 t) (fun a u v J => withTM (hornE D.c1 a D.eta) (fun f =>
      withTM (emb D.c1 D.c3 D.s2 D.Ny f) (fun f => vecH D.c3 v L (fun S =>
      withTM (rmul D.c3 t t) (fun a => withTM (rmul D.c3 u u) (fun b => withTM (radd D.c3 a b) (fun q => withTM (rmul D.c3 t u) (fun p =>
      withTM (fourM D.c3 I J) (fun d => withTM (rmul D.c3 d q) (fun A => withTM (rmul D.c3 d (add D.c3 p p)) (fun B =>
      withTM (radd D.c3 e f) (fun G => gramT D.c3 D.k2N D.k2D q p (fun g0 g1 g2 =>
      runX D true D.xE ⟨G, A, B, g0, g1, g2⟩ S lx))))))))))))))
      (fun e => Nat.ble D.cE e) l2 lo1))))) (fun e => Nat.ble D.cE e) l D.cA

noncomputable def chk4 (D : PData) (l : Cuts) : Bool :=
  runC (fun lo1 hi l2 => objT D D.norN 1 D.Nx lo1 hi (fun _ a => hornE D.c1 a D.xi) (fun a t _ e => polysT D a D.NN (fun L =>
    runC (fun lo hi lx => objT D D.norN D.s2 D.Ny lo hi (fun _ a => hornE D.c1 a D.xi) (fun _ u v f => vecH D.c3 v L (fun S =>
      withTM (rmul D.c3 t t) (fun a => withTM (rmul D.c3 u u) (fun b => withTM (radd D.c3 a b) (fun q => withTM (rmul D.c3 t u) (fun p =>
      withTM (radd D.c3 e f) (fun G => gramT D.c3 D.t2N D.t2D q p (fun g0 g1 g2 =>
      runX D false D.xE ⟨G, zeroTM, zeroTM, g0, g1, g2⟩ S lx)))))))))
      (fun e => Nat.ble D.nE e) l2 lo1))) (fun e => Nat.ble D.nE e) l D.nA

/-- The balance of a corner and a plane that contains it: `x = κ T`, one leaf for a pair of cells. -/
noncomputable def chk5 (D : PData) (l : Cuts) : Bool :=
  runC (fun lo1 hi l2 => objT D D.norC 1 D.Nx lo1 hi (fun t _ => invSq D.c1 t) (fun a t _ I => withTM (selfT D.c1 D.S a D.sC D.eta D.psi) (fun e =>
    withTM (emb D.c1 D.c3 1 D.Nx e) (fun e => polysT D a D.CN (fun L =>
    withTM (rmul D.c3 t t) (fun a => withTM (rmul D.c3 a I) (fun a => withTM (natM D.c3 16 a) (fun A =>
    runC (fun lo hi lx => objT D D.norN D.s2 D.Ny lo hi (fun _ a => selfT D.c1 D.S a D.sN D.xi D.psn) (fun _ u v f => vecH D.c3 v L (fun S =>
      withTM (rmul D.c3 t u) (fun X => withTM (radd D.c3 e f) (fun G => withTM (radd D.c3 G (cstQ D.c3 D.uN D.uD)) (fun G0 =>
      withTM (rsub D.c3 (cstQ D.c3 (Int.ofNat D.kxN) D.kxD) X) (fun g => withTM (radd D.c3 (clen D.c3 X S) G0) (fun G =>
      List.rec (motive := fun _ => Bool) false (fun x _ _ =>
        leafOK D.c3 D.s2 D.s3 true ⟨G0, A, zeroTM, g, zeroTM, zeroTM⟩ X G x.2.1 x.2.2) lx))))))))
      (fun e => Nat.ble (Nat.mul D.kxN (Nat.mul D.den D.den)) (Nat.mul D.kxD (Nat.mul lo1 e))) l2 D.nA))))))))
    (fun e => Nat.ble D.cE e) l D.cA

end CAP.Pole
