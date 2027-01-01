module

public import CAP.Face.TreeKernel

/-! # The fast test of a leaf

The kernel evaluates a nested expression of big numbers quickly, and a step of a recursion slowly. So the matrices `Λ_l Λ_lᵀ` are sums of products of
packed columns, the coefficients of a pair are lanes of these numbers, and the vectors of all sides lie in one number.

Coefficients: `s_l (i, j)` has the unit `2^-26`; the lane `20 i + j` of `S_l` holds `s_l` plus an offset. A table of a degree holds for every node
`2^24 (1 + P_l)`, rounded up, and for every interval the correction for the curvature of `-P_l`. A certificate may contain multiples of squared distances
to given configurations (*balls*): then it bounds `E - ∑ λ_b (G_b - ρ_b)`. -/

@[expose] public section
namespace CAP.Face.K
set_option linter.unusedVariables false

local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
local infixl:75 " >>' " => Nat.shiftRight

/-- all bits of `H` are set in `x` -/
def allB (x H : Nat) : Bool := Nat.beq (Nat.land x H) H
/-- no bit of `H` is set in `x` -/
def noB (x H : Nat) : Bool := Nat.beq (Nat.land x H) 0

/-! ### Matrices -/
/-- Constants for vectors of 19 lanes and matrices of 19 rows with 20 lanes of 64 bits (the last lane of a row is zero). `M5`, `M4`: `2^16 - 1` in 5 and in 4 lanes, `Sp`, `Mk`: spread of a vector to the
first column, `O1`: ones in 19 lanes, `Oc`: ones in the first column, `OO`: ones, `HH`: highest bits, `Mh`: bits that have to vanish outside the diagonal. -/
structure Mc where
  (M5 M4 Sp Mk O1 Oc OO HH Mh : Nat)
/-- a column of 19 entries with 16 bits as 19 lanes of 64 bits -/
def ex (c : Mc) (C : Nat) : Nat :=
  Nat.land C c.M5 +' (Nat.shiftLeft (Nat.land (C >>' 16) c.M5) 320 +' (Nat.shiftLeft (Nat.land (C >>' 32) c.M5) 640 +' Nat.shiftLeft (Nat.land (C >>' 48) c.M4) 960))
def spr (c : Mc) (v : Nat) : Nat := Nat.land (v *' c.Sp) c.Mk
/-- `∑ C Cᵀ`, `∑ C` and the number of the columns -/
noncomputable def sumC (c : Mc) (f : Nat → Nat → Nat → Bool) (l : List Nat) : Nat → Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Bool) (fun P q n => f P q n)
    (fun C _ ih P q n => frc (ex c C) fun v => ih (P +' spr c v *' v) (q +' v) (Nat.succ n)) l
/-- The matrix of a degree with the offset `o`, `a - b`: further terms. -/
noncomputable def matS (c : Mc) (o a b : Nat) (l : List Nat) (f : Nat → Bool) : Bool :=
  sumC c (fun P q n => and (Nat.ble n 65536) (frc q fun q => frc ((P +' ((n *' 67108864 +' o) *' c.OO +' a)) -' (8192 *' (spr c q *' c.O1 +' q *' c.Oc) +' b)) fun S =>
    and (allB S c.HH) (frc (S -' c.HH) fun S => and (noB S c.Mh) (f S)))) l 0 0 0
/-- the six matrices and their sum -/
structure S6 where
  (s1 s2 s3 s4 s5 s6 h : Nat)
def lnS (S c : Nat) : Nat := Nat.mod (S >>' c) 18446744073709551616
/-- six tables -/
structure T6 where
  (p1 p2 p3 p4 p5 p6 : Nat)
/-- `B + (∑ s_l) K - ∑ s_l table_l` for the pair with the lane at the bit `c` -/
def pairE (S : S6) (t : T6) (B K c : Nat) : Nat :=
  (B +' lnS S.h c *' K) -' (lnS S.s1 c *' t.p1 +' (lnS S.s2 c *' t.p2 +' (lnS S.s3 c *' t.p3 +' (lnS S.s4 c *' t.p4 +' (lnS S.s5 c *' t.p5 +' lnS S.s6 c *' t.p6)))))
/-- sum of the diagonal of the sum of the matrices -/
def diagS (h : Nat) : Nat :=
  lnS h 0 +' (lnS h 1344 +' (lnS h 2688 +' (lnS h 4032 +' (lnS h 5376 +' (lnS h 6720 +' (lnS h 8064 +' (lnS h 9408 +' (lnS h 10752 +' (lnS h 12096 +' (lnS h 13440 +' (lnS h 14784 +' (lnS h 16128 +' (lnS h 17472 +' (lnS h 18816 +' (lnS h 20160 +' (lnS h 21504 +' (lnS h 22848 +' (lnS h 24192))))))))))))))))))

/-! ### Balls -/
/-- `G = ∑ w (t - c)²` over the pairs: `d1 = 6 · 2^14 w (1 - c)`, `e1 = 6 · 2^14 w`, `d2 = 2^15 w`, matrices; `k`: see `BqP`. The multiplier of the ball
has the unit `3 · 2^-12`. -/
structure Bq where
  (d1 e1 d2 k : Nat)
/-- the sums over the balls of a certificate -/
noncomputable def balS (f : Nat → Nat → Nat → Nat → Bool) (l : List (Nat × Bq)) : Nat → Nat → Nat → Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Bool) (fun n a b c k => and (Nat.ble n 4096) (f a b c k))
    (fun p _ ih n a b c k => ih (n +' p.1) (a +' p.1 *' p.2.d1) (b +' p.1 *' p.2.e1) (c +' p.1 *' p.2.d2) (k +' p.1 *' p.2.k)) l

/-! ### Pairs that are no edges -/
/-- grid: tables, base, `2^24` in all lanes, ones in the lanes of the nodes, highest bits -/
structure Og where
  (t : T6) (B K O H : Nat)
def b8 (T k : Nat) : Nat := Nat.mod (T >>' k) 256
def b32 (T k : Nat) : Nat := Nat.mod (T >>' k) 4294967296
/-- A pair: the bit of its lane in the matrices, and the bit of its bound in `ks` (unit `2^-32`). -/
noncomputable def outsF (g : Og) (S : S6) (ks : Nat) (f : Nat → Bool) (cs : List (Nat × Nat)) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun s => f s)
    (fun c _ ih s => and (allB (pairE S g.t g.B g.K c.1 -' (b32 ks c.2 *' 262144) *' g.O) g.H) (ih (s +' b32 ks c.2))) cs

/-! ### The vectors that all sides share -/
/-- The first 50 lanes of a base belong to the nodes, the others to the intervals (order of `SideKernel.lean`). `BB`: base, `h0` … `h5`: hats of the multiplier,
`g0` … `g5`: losses of its slopes, `M`: `2^32 - 1` in 25 lanes of 64 bits, `H`: highest bits of 50 lanes of 32 bits, `E`: credits. -/
structure Sc where
  (BB h0 h1 h2 h3 h4 h5 g0 g1 g2 g3 g4 g5 M H E : Nat)
/-- 50 lanes of 32 bits as lanes of 64 bits: even numbers first -/
def spd (c : Sc) (v : Nat) : Nat := Nat.land v c.M +' Nat.shiftLeft (Nat.land (v >>' 32) c.M) 1600
/-- `l`: losses at the nodes, `l'`: on the intervals, lanes of 32 bits with the unit `2^-40` -/
def losOK (c : Sc) (m l l' : Nat) : Bool :=
  and (and (noB l c.H) (and (noB l' c.H) (and (Nat.beq (l >>' 1600) 0) (Nat.beq (l' >>' 1568) 0))))
    (and (allB ((l +' c.H) -' l') c.H) (and (allB ((l +' c.H) -' Nat.shiftLeft l' 32) c.H) (allB ((l' +' c.H) -' m *' c.E) c.H)))
def shF (c : Sc) (n0 n1 n2 n3 n4 n5 l l' : Nat) : Nat :=
  (c.BB +' Nat.shiftLeft (1024 *' spd c l') 3200) -' (1024 *' spd c l +' ((n0 *' c.h0 +' (n1 *' c.h1 +' (n2 *' c.h2 +' (n3 *' c.h3 +' (n4 *' c.h4 +' n5 *' c.h5))))) +'
    ((n0 -' n1) *' c.g0 +' ((n1 -' n2) *' c.g1 +' ((n2 -' n3) *' c.g2 +' ((n3 -' n4) *' c.g3 +' ((n4 -' n5) *' c.g4 +' n5 *' c.g5)))))))

/-! ### Edges -/
/-- A system of 16 hats on the 50 nodes, lanes of 32 bits. -/
structure Kn where
  (h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 : Nat)
def t16 (τ k : Nat) : Nat := Nat.mod (τ >>' k) 65536
def knV (K : Kn) (τ : Nat) : Nat :=
  t16 τ 0 *' K.h0 +' (t16 τ 16 *' K.h1 +' (t16 τ 32 *' K.h2 +' (t16 τ 48 *' K.h3 +' (t16 τ 64 *' K.h4 +' (t16 τ 80 *' K.h5 +' (t16 τ 96 *' K.h6 +' (t16 τ 112 *' K.h7 +'
  (t16 τ 128 *' K.h8 +' (t16 τ 144 *' K.h9 +' (t16 τ 160 *' K.h10 +' (t16 τ 176 *' K.h11 +' (t16 τ 192 *' K.h12 +' (t16 τ 208 *' K.h13 +' (t16 τ 224 *' K.h14 +' t16 τ 240 *' K.h15))))))))))))))
/-- axis: tables with 100 lanes, `2^24` in all lanes, highest bits of the 100 lanes, `65535 s` in 50 lanes of 32 bits; constants of `mrg` -/
structure Eg where
  (t : T6) (K H F : Nat) (lo : Lo)
def mrF (c : Lo) (V : Nat) : Nat := Nat.land (Nat.shiftRight (Nat.mod V c.P1) 24) c.M +' Nat.shiftLeft (Nat.land (Nat.shiftRight V 1624) c.M) 32
/-- the two vectors of an edge, 50 lanes of 32 bits each -/
def twoV (g : Eg) (V t : Nat) : Nat := (V +' t) +' Nat.shiftLeft ((V +' g.F) -' t) 1600
/-- `sh`: the shared vectors as one number with 100 lanes. `T`: values at the knots, 256 bits for every edge. An edge: bits of its lane in the matrices, of its vectors
in the result and of its values in `T`. The result has the vectors of the edge `e` at the bits `3200 e` and `3200 e + 1600`. -/
noncomputable def edgF (g : Eg) (sh : Nat) (S : S6) (T : Nat) (f : Nat → Bool) (cs : List (Nat × Nat × Nat)) : List Kn → Nat → Bool :=
  List.rec (motive := fun _ => List Kn → Nat → Bool) (fun _ X => f X)
    (fun c _ ih ks X => List.rec (motive := fun _ => Bool) false (fun k ks' _ =>
      frc (pairE S g.t sh g.K c.1) fun E => and (allB E g.H)
        (frc (mrF g.lo (Nat.mod E g.lo.P2)) fun V => frc (Nat.mod (T >>' c.2.2) (Nat.pow 2 256)) fun τ => frc (knV k τ) fun t => and (Nat.ble t (V +' g.F)) (ih ks' (X +' Nat.shiftLeft (twoV g V t) c.2.1)))) ks) cs

/-! ### Slabs -/
/-- tables of a slab, `c`: the bit of its node in a vector -/
structure Tq where
  (a d q0 q1 q2 q3 q4 q5 v1 v2 v3 c : Nat)
/-- a slab: base values, angles, bit of its node in a vector -/
structure Sm where
  (b v1 v2 v3 c : Nat)
noncomputable def basF (H30 m n0 n1 n2 n3 n4 n5 : Nat) (f : List Sm → Bool) (l : List Tq) : Bool :=
  List.rec (motive := fun _ => (List Sm → Bool) → Bool) (fun f => f [])
    (fun t _ ih f => frc (m *' t.a +' (t.d +' (n0 *' t.q0 +' (n1 *' t.q1 +' (n2 *' t.q2 +' (n3 *' t.q3 +' (n4 *' t.q4 +' n5 *' t.q5))))))) fun b =>
      and (noB b H30) (ih fun r => f (⟨b, t.v1, t.v2, t.v3, t.c⟩ :: r))) l f

/-! ### Faces -/
/-- A face with its first side fixed: bits of the lanes of the three weights, bits of the vectors of the three sides, bits of the ranges. -/
structure Fq where
  (d1 d2 d3 x1 x2 x3 r1 r2 r3 : Nat)
/-- A face: the three choices of the first side, the bit of its constant in `Ks`, the bit of its turn in `tu`. -/
structure Fz where
  (a b c : Fq) (k t : Nat)
def v32 (X b : Nat) : Nat := Nat.mod (X >>' b) (Nat.pow 2 1600)
/-- the first `k` slabs of the list; `X` is the vector of the first side -/
noncomputable def slbF (M O C d1 d2 d3 X : Nat) (l : List Sm) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun k => Nat.beq k 0)
    (fun s _ ih k => Nat.rec (motive := fun _ => Bool) true
      (fun k' _ => and (allB (s.b +' (d1 *' s.v1 +' (d2 *' s.v2 +' (d3 *' s.v3 +' (C +' b32 X s.c *' O))))) M) (ih k')) k) l
/-- the list without the first `k` elements -/
noncomputable def drpF (f : List Sm → Bool) (k : Nat) : List Sm → Bool :=
  Nat.rec (motive := fun _ => List Sm → Bool) (fun l => f l) (fun _ ih l => List.rec (motive := fun _ => Bool) false (fun _ l' _ => ih l') l) k
noncomputable def facF (L : Lay) (l : List Sm) (d XX lo hi : Nat) (q : Fq) (K : Nat) : Bool :=
  frc (b32 d q.d1) fun d1 => frc (b32 d q.d2) fun d2 => frc (b32 d q.d3) fun d3 => and (Nat.ble (d1 +' (d2 +' d3)) 1024)
    (frc (b8 lo q.r1) fun a0 => frc (b8 hi q.r1 -' a0) fun k => frc (matK L (v32 XX q.x2) (v32 XX q.x3) K) fun C =>
      frc (maskK L (b8 lo q.r2) (b8 hi q.r2) (b8 lo q.r3) (b8 hi q.r3)) fun M => frc (v32 XX q.x1) fun X => drpF (fun l => slbF M L.O C d1 d2 d3 X l k) a0 l)
/-- the face with the turn `t` -/
noncomputable def trnF (q : Fz) (f : Fq → Bool) (t : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f q.a) (fun t' _ => Nat.rec (motive := fun _ => Bool) (f q.b) (fun _ _ => f q.c) t') t
/-- all faces; `Ks`: the constants, lanes of 32 bits -/
noncomputable def facsF (L : Lay) (l : List Sm) (d XX lo hi tu Ks : Nat) (f : Nat → Bool) (F : List Fz) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun s => f s)
    (fun q _ ih s => and (trnF q (fun q' => facF L l d XX lo hi q' (b32 Ks q.k)) (Nat.mod (tu >>' q.t) 4)) (ih (s +' b32 Ks q.k))) F

/-! ### A leaf -/
/-- What all certificates share. `o1`: offset of the degree 1, `o2`: of the other degrees; `hX`: bits of the vectors of the sides that vanish, `hK`: bits of the
constants that vanish, `t67`, `h7`: `77` and `128` in 51 lanes of 8 bits; `U2`, `P2`: as in `Fk`; `os`: all offsets of the faces. -/
structure Cq where
  (mc : Mc) (o1 o2 : Nat) (og : Og) (sc : Sc) (eg : Eg) (LL : Lay) (H30 : Nat) (tq : List Tq) (hX hK t67 h7 U2 P2 os : Nat)
/-- a triangulation in the form of the fast test -/
structure Hq where
  (E : List (Nat × Nat × Nat)) (N : List (Nat × Nat)) (F : List Fz)
/-- A leaf. `d`: lanes of 32 bits, `l`, `l'`: losses, `kn`: systems of knots, `tr`: values of the transfers, `ks`: bounds of the outer pairs, `tu`, `Ks`: turns and constants of the
faces, `mu`: multipliers of the balls. -/
structure Lq where
  (m n0 n1 n2 n3 n4 n5 d : Nat) (L1 L2 L3 L4 L5 L6 : List Nat) (l l' : Nat) (kn : List Kn) (tr ks tu Ks : Nat) (mu : List Nat)
/-- sum of the 19 weights -/
def sum19 (d : Nat) : Nat :=
  b32 d 0 +' (b32 d 32 +' (b32 d 64 +' (b32 d 96 +' (b32 d 128 +' (b32 d 160 +' (b32 d 192 +' (b32 d 224 +' (b32 d 256 +' (b32 d 288 +'
  (b32 d 320 +' (b32 d 352 +' (b32 d 384 +' (b32 d 416 +' (b32 d 448 +' (b32 d 480 +' (b32 d 512 +' (b32 d 544 +' b32 d 576)))))))))))))))))
noncomputable def matsF (c : Cq) (l : Lq) (a1 b1 a2 : Nat) (f : S6 → Bool) : Bool :=
  matS c.mc c.o1 a1 b1 l.L1 fun s1 => matS c.mc c.o2 a2 0 l.L2 fun s2 => matS c.mc c.o2 0 0 l.L3 fun s3 => matS c.mc c.o2 0 0 l.L4 fun s4 =>
    matS c.mc c.o2 0 0 l.L5 fun s5 => matS c.mc c.o2 0 0 l.L6 fun s6 => frc (s1 +' (s2 +' (s3 +' (s4 +' (s5 +' s6))))) fun h => f ⟨s1, s2, s3, s4, s5, s6, h⟩
/-- the tests of the numbers of a leaf -/
def headF (c : Cq) (hi : Nat) (l : Lq) : Bool :=
  and (Nat.ble l.m 1024) (and (Nat.ble (l.n0 +' (l.n1 +' (l.n2 +' (l.n3 +' (l.n4 +' l.n5))))) 1024) (and (and (noB hi c.h7) (noB (hi +' c.t67) c.h7)) (and (noB l.Ks c.hK) (losOK c.sc l.m l.l l.l'))))
/-- **The fast test of a leaf.** `Bs`: the balls of the triangulation. -/
noncomputable def leafF (c : Cq) (h : Hq) (Bs : List Bq) (lo hi : Nat) (l : Lq) : Bool :=
  and (headF c hi l) (balS (fun a1 b1 a2 k0 => matsF c l a1 b1 a2 fun S => outsF c.og S l.ks (fun sN =>
    frc (shF c.sc l.n0 l.n1 l.n2 l.n3 l.n4 l.n5 l.l l.l') fun sh => edgF c.eg sh S l.tr (fun X => frc X fun X => and (noB X c.hX)
      (basF c.H30 l.m l.n0 l.n1 l.n2 l.n3 l.n4 l.n5 (fun sl => facsF c.LL sl l.d X lo hi l.tu l.Ks (fun sK =>
        Nat.ble ((((c.U2 +' k0) +' sK *' 16777216) +' diagS S.h *' 16777216) +' c.P2 *' (19 *' l.m +' sum19 l.d)) (sN *' 524288 +' c.os)) h.F 0) c.tq)) h.E l.kn 0) h.N 0)
    (List.zip l.mu Bs) 0 0 0 0 0)

/-! ### The triangulation -/
def qE : List (Nat × Nat) → Nat → List (Nat × Nat × Nat)
  | [], _ => []
  | p :: l, e => (64 *' (20 *' p.1 +' p.2), 3200 *' e, 256 *' e) :: qE l (Nat.succ e)
def qN : List (Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | p :: l, e => (64 *' (20 *' p.1 +' p.2), 32 *' e) :: qN l (Nat.succ e)
/-- the bit of the vector of a side -/
def xb (e : Nat) (s : Bool) : Nat := 3200 *' e +' cond s 0 1600
def fqA (f : Fa) : Fq := ⟨32 *' f.x1, 32 *' f.x2, 32 *' f.x3, xb f.e1 f.s1, xb f.e2 f.s2, xb f.e3 f.s3, 8 *' f.e1, 8 *' f.e2, 8 *' f.e3⟩
def qF : List Fd → Nat → List Fz
  | [], _ => []
  | f :: l, i => ⟨fqA (turn f 0 0), fqA (turn f 1 0), fqA (turn f 2 0), 32 *' i, 2 *' i⟩ :: qF l (Nat.succ i)
def hqOf (h : Hd) : Hq := ⟨qE h.E 0, qN h.N 0, qF h.F 0⟩
end CAP.Face.K
