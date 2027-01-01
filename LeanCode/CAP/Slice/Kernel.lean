module

public import CAP.Lanes.Kernel

/-!
# A table for labelled triangulations, evaluated for many triangulations at once: the kernel code

A triangulation is a list of triangles `(x, y, c)`; its vertices have labels of four bits, and the two lowest bits of a label are the *colour*. A corner of a triangle has the *key*
`label + 16 · colour of the vertex behind the opposite side`. A table gives a value for every set of three keys and for every label. The test shows that the sum of the values of the triangles and of the
vertices is at most `C`.

All triangulations of a batch are evaluated at once: the bit `p` of every number belongs to the triangulation `p`, and an operation on numbers is one step of a Boolean circuit for all of them. A number
may have several blocks of `K` bits, one for every vertex, pair of vertices, or triangle.
-/

@[expose] public noncomputable section
namespace CAP.Slice
open CAP CAP.Lanes

def frc (e : Nat) (f : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) false (fun n _ => f n) (Nat.add e 1)

/-- the bit `i` -/
def tb (x i : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight x i) 1) 1

/-! ### From lanes to planes -/
/-- the block `b` -/
def pl (K X b : Nat) : Nat := Nat.land (Nat.shiftRight X (Nat.mul K b)) (full K)
/-- the bits in `M` change their places with those `s` places above them -/
def dsw (X s M : Nat) : Nat :=
  Nat.xor X (Nat.xor (Nat.land (Nat.xor X (Nat.shiftRight X s)) M) (Nat.shiftLeft (Nat.land (Nat.xor X (Nat.shiftRight X s)) M) s))
/-- the numbers below 32 whose bit `j` is set -/
def pt (j : Nat) : Nat := orN (fun g => Bool.rec 0 (Nat.shiftLeft 1 g) (tb g j)) 32
/-- the bits `K b + 32 l + g` where the bit `j` of `g` is set and that of `b` is not -/
def tm (K j : Nat) : Nat := orN (fun b => Bool.rec (Nat.shiftLeft (Nat.mul (pt j) (ones 32 (Nat.div K 32))) (Nat.mul K b)) 0 (tb b j)) 32
/-- the bit `j` of the lane exchanged with the bit `j` of the block -/
def rnd (K X j : Nat) : Nat := dsw X (Nat.mul (Nat.sub K 1) (Nat.shiftLeft 1 j)) (tm K j)
/-- `K` lanes of 32 bits as 32 blocks of `K` bits -/
def trs (K X : Nat) : Nat := rnd K (rnd K (rnd K (rnd K (rnd K X 0) 1) 2) 3) 4

/-! ### Vertices as sets -/
/-- all bits if the bit `b` of `v` is not set -/
def ms (K v b : Nat) : Nat := Bool.rec (full K) 0 (tb v b)
/-- the triangulations where the corner `o` of the triangle `T` is the vertex `v` -/
def ov (K T o v : Nat) : Nat :=
  Nat.land (Nat.xor (pl K T o) (ms K v 0)) (Nat.land (Nat.xor (pl K T (Nat.add o 1)) (ms K v 1)) (Nat.land (Nat.xor (pl K T (Nat.add o 2)) (ms K v 2))
    (Nat.land (Nat.xor (pl K T (Nat.add o 3)) (ms K v 3)) (Nat.xor (pl K T (Nat.add o 4)) (ms K v 4)))))
/-- `a ∪ f P`, where `f 0 = 0`: nothing is computed for `P = 0` -/
def ors (P : Nat) (f : Nat → Nat) (a : Nat) : Nat := Bool.rec (Nat.lor a (f P)) a (Nat.beq P 0)
def dbl (K X j : Nat) : Nat := Nat.lor X (Nat.shiftLeft X (Nat.mul K (Nat.shiftLeft 1 j)))
/-- 32 copies of a block -/
def rp (K P : Nat) : Nat := dbl K (dbl K (dbl K (dbl K (dbl K P 0) 1) 2) 3) 4
def hlv (K X j : Nat) : Nat := Nat.land (Nat.lor X (Nat.shiftRight X (Nat.mul K (Nat.shiftLeft 1 j)))) (full (Nat.mul K (Nat.shiftLeft 1 j)))
/-- the union of 32 blocks -/
def rd (K X : Nat) : Nat := hlv K (hlv K (hlv K (hlv K (hlv K X 4) 3) 2) 1) 0
/-- the corner `o`: the block `v` holds the triangulations where it is the vertex `v` (`N` vertices) -/
def pk (N K T o : Nat) : Nat := Nat.rec 0 (fun v a => ors (ov K T o v) (fun P => Nat.shiftLeft P (Nat.mul K v)) a) N

/-! ### Labels and colours -/
/-- the bits of the labels: one number with a block for every vertex for each of the four bits -/
structure Lb where
  (l0 l1 l2 l3 : Nat)
/-- one bit of the label of a corner -/
def lb (N K X T o : Nat) : Nat := rd K (Nat.land (pk N K T o) X)
/-- the side from the corner `o` to the corner `o'`: the blocks are the vertices at `o'`, only where the third corner has the colour bit `X` -/
def sd (N K X T o' o'' : Nat) : Nat := Nat.land (pk N K T o') (rp K (lb N K X T o''))
/-- a bit of the colour of the vertex on the left of the directed edge from `i` to the vertex of the block -/
def rw (N K X i : Nat) (Ts : List Nat) : Nat :=
  List.rec 0 (fun T _ a => ors (ov K T 0 i) (fun P => Nat.land (rp K P) (sd N K X T 5 10)) (ors (ov K T 5 i) (fun P => Nat.land (rp K P) (sd N K X T 10 0))
    (ors (ov K T 10 i) (fun P => Nat.land (rp K P) (sd N K X T 0 5)) a))) Ts
/-- the rows from `i` on -/
def rws (N K X : Nat) (Ts : List Nat) (n : Nat) : Nat → List Nat := Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => []) (fun _ ih i => rw N K X i Ts :: ih (Nat.succ i)) n
/-- the numbers of a list are evaluated -/
def frL (l : List Nat) (f : List Nat → Bool) : Bool := List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun f => f []) (fun a _ ih f => frc a fun a => ih fun l => f (a :: l)) l f
/-- the row of the corner `o` -/
def rsl (K T o : Nat) (E : List Nat) : Nat → Nat := List.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun R _ ih i => ors (ov K T o i) (fun P => Nat.land (rp K P) R) (ih (Nat.succ i))) E
/-- a bit of the colour of the vertex behind the side from `o` to `o'`: on the left of the edge from `o'` to `o` -/
def bh (N K : Nat) (E : List Nat) (T o o' : Nat) : Nat := rd K (Nat.land (pk N K T o) (rsl K T o' E 0))

/-! ### Keys -/
/-- the planes of a key: four bits of the label, two of the colour behind -/
structure Ky where
  (k0 k1 k2 k3 k4 k5 : Nat)
/-- one block for every triangle -/
def cat (K : Nat) (f : Nat → Nat) (Ts : List Nat) : Nat := List.rec 0 (fun T _ ih => Nat.lor (Nat.shiftLeft ih K) (f T)) Ts
def ky (N K : Nat) (L : Lb) (E0 E1 : List Nat) (Ts : List Nat) (o o' o'' : Nat) (f : Ky → Bool) : Bool :=
  frc (cat K (fun T => lb N K L.l0 T o) Ts) fun k0 => frc (cat K (fun T => lb N K L.l1 T o) Ts) fun k1 => frc (cat K (fun T => lb N K L.l2 T o) Ts) fun k2 =>
  frc (cat K (fun T => lb N K L.l3 T o) Ts) fun k3 => frc (cat K (fun T => bh N K E0 T o' o'') Ts) fun k4 => frc (cat K (fun T => bh N K E1 T o' o'') Ts) fun k5 => f ⟨k0, k1, k2, k3, k4, k5⟩
/-- the bit of `a` where `a` and `b` differ, else `g` -/
def gst (a b g : Nat) : Nat := Nat.xor g (Nat.land (Nat.xor a b) (Nat.xor g a))
/-- where the key `a` is larger -/
def gtK (a b : Ky) : Nat := gst a.k5 b.k5 (gst a.k4 b.k4 (gst a.k3 b.k3 (gst a.k2 b.k2 (gst a.k1 b.k1 (gst a.k0 b.k0 0)))))
/-- `a` and `b` change their places where `g` is set -/
def swK (g : Nat) (a b : Ky) : Ky :=
  ⟨Nat.xor a.k0 (Nat.land g (Nat.xor a.k0 b.k0)), Nat.xor a.k1 (Nat.land g (Nat.xor a.k1 b.k1)), Nat.xor a.k2 (Nat.land g (Nat.xor a.k2 b.k2)),
    Nat.xor a.k3 (Nat.land g (Nat.xor a.k3 b.k3)), Nat.xor a.k4 (Nat.land g (Nat.xor a.k4 b.k4)), Nat.xor a.k5 (Nat.land g (Nat.xor a.k5 b.k5))⟩
def frK (a : Ky) (f : Ky → Bool) : Bool :=
  frc a.k0 fun k0 => frc a.k1 fun k1 => frc a.k2 fun k2 => frc a.k3 fun k3 => frc a.k4 fun k4 => frc a.k5 fun k5 => f ⟨k0, k1, k2, k3, k4, k5⟩
/-- the smaller key first -/
def srt (a b : Ky) (f : Ky → Ky → Bool) : Bool := frc (gtK a b) fun g => frK (swK g a b) fun a' => frK (swK g b a) fun b' => f a' b'
/-- the planes of a key from the highest bit on -/
def lsK (a : Ky) (l : List Nat) : List Nat := a.k5 :: a.k4 :: a.k3 :: a.k2 :: a.k1 :: a.k0 :: l

/-! ### The table -/
/-- A decision tree. A node reads one plane, a leaf holds the bits of a value. -/
inductive Mx where
  | no
  | lf (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : Bool)
  | nd (l r : Mx)
/-- the planes of a value -/
structure Vl where
  (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 : Nat)
/-- `a`, with the places of `m` if `b` -/
def ori (b : Bool) (a m : Nat) (f : Nat → Bool) : Bool := Bool.rec (f a) (frc (Nat.lor a m) f) b
def mux (t : Mx) : List Nat → Nat → Vl → (Vl → Bool) → Bool :=
  Mx.rec (motive := fun _ => List Nat → Nat → Vl → (Vl → Bool) → Bool) (fun _ _ a f => f a)
    (fun b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 _ m a f => frc m fun m =>
      ori b0 a.v0 m fun v0 => ori b1 a.v1 m fun v1 => ori b2 a.v2 m fun v2 => ori b3 a.v3 m fun v3 => ori b4 a.v4 m fun v4 => ori b5 a.v5 m fun v5 => ori b6 a.v6 m fun v6 =>
      ori b7 a.v7 m fun v7 => ori b8 a.v8 m fun v8 => ori b9 a.v9 m fun v9 => ori b10 a.v10 m fun v10 => ori b11 a.v11 m fun v11 => ori b12 a.v12 m fun v12 => ori b13 a.v13 m fun v13 =>
        f ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13⟩)
    (fun _ _ ihl ihr ps m a f => List.rec (motive := fun _ => Bool) false (fun q ps' _ =>
      frc m fun m => ihl ps' (Nat.xor m (Nat.land m q)) a fun a => ihr ps' (Nat.land m q) a f) ps) t

/-! ### Sums -/
def lsV (a : Vl) : List Nat := [a.v0, a.v1, a.v2, a.v3, a.v4, a.v5, a.v6, a.v7, a.v8, a.v9, a.v10, a.v11, a.v12, a.v13]
/-- all planes together: the places with a value that is not zero -/
def anV (a : Vl) : Nat :=
  Nat.lor a.v0 (Nat.lor a.v1 (Nat.lor a.v2 (Nat.lor a.v3 (Nat.lor a.v4 (Nat.lor a.v5 (Nat.lor a.v6 (Nat.lor a.v7 (Nat.lor a.v8 (Nat.lor a.v9 (Nat.lor a.v10 (Nat.lor a.v11 (Nat.lor a.v12 a.v13))))))))))))
/-- the sum of two numbers in planes, with a carry -/
def adL (S : List Nat) : List Nat → Nat → List Nat :=
  List.rec (motive := fun _ => List Nat → Nat → List Nat) (fun _ _ => []) (fun s _ ih T c =>
    List.rec (motive := fun _ => List Nat) (Nat.xor s c :: ih [] (Nat.land s c))
      (fun t T' _ => Nat.xor (Nat.xor s t) c :: ih T' (Nat.lor (Nat.land s t) (Nat.land c (Nat.xor s t)))) T) S
/-- the block `d` of all planes -/
def plL (K d : Nat) (l : List Nat) : List Nat := List.rec [] (fun a _ ih => pl K a d :: ih) l
/-- the sum of the first `n` blocks -/
def smL (K : Nat) (l : List Nat) (n : Nat) (S : List Nat) : List Nat := Nat.rec S (fun d ih => adL ih (plL K d l) 0) n
/-- the planes of a constant -/
def cnL (K c n : Nat) : List Nat := Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => []) (fun _ ih b => Bool.rec 0 (full K) (tb c b) :: ih (Nat.succ b)) n 0
def lst (l : List Nat) : Nat := List.rec 0 (fun a t ih => List.rec a (fun _ _ _ => ih) t) l
def zro (n : Nat) : List Nat := Nat.rec [] (fun _ ih => 0 :: ih) n

/-! ### The test of a batch -/
/-- the triangulations that are not in `U` -/
def cpl (K U : Nat) : Nat := Nat.xor (full K) (Nat.land U (full K))
/-- `N` vertices, `F` triangles, `K` triangulations; `t`, `u`: the tables of the triangles and of the vertices; `C + c = 2 ^ 20 - 1`; `Ts`: the triangles in blocks; `U`: the triangulations that are left
out. -/
def tabK (N F K : Nat) (t u : Mx) (c : Nat) (L : Lb) (Ts : List Nat) (U : Nat) : Bool :=
  frL (rws N K L.l0 Ts N 0) fun E0 => frL (rws N K L.l1 Ts N 0) fun E1 =>
  ky N K L E0 E1 Ts 0 5 10 fun a => ky N K L E0 E1 Ts 5 10 0 fun b => ky N K L E0 E1 Ts 10 0 5 fun c' =>
  srt a b fun a b => srt b c' fun b c' => srt a b fun a b =>
  mux t (lsK a (lsK b (lsK c' []))) (full (Nat.mul K F)) ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ fun V =>
  mux u [L.l3, L.l2, L.l1, L.l0] (full (Nat.mul K N)) ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ fun W =>
  and (Nat.beq (Nat.land (Nat.xor (full (Nat.mul K F)) (anV V)) (Nat.mul (cpl K U) (ones K F))) 0)
    (and (Nat.beq (Nat.land (Nat.xor (full (Nat.mul K N)) (anV W)) (Nat.mul (cpl K U) (ones K N))) 0)
      (Nat.beq (Nat.land (lst (adL (smL K (lsV W) N (smL K (lsV V) F (zro 21))) (cnL K c 21) 0)) (cpl K U)) 0))
/-! ### The triangles of a census -/
/-- the same step in all triangulations: blocks with the bits of `w` -/
def cst (K w : Nat) : Nat := orN (fun b => Nat.shiftLeft (Bool.rec 0 (full K) (tb w b)) (Nat.mul K b)) 16
/-- the triangles around the vertex 0: `0, r, r mod δ + 1` for `r = δ, …, 1`, with the bit 15 as in a step -/
def rts (K δ : Nat) (n : Nat) : List Nat :=
  Nat.rec [] (fun r ih => cst K (Nat.add (Nat.mul 32 (Nat.succ r)) (Nat.add (Nat.mul 1024 (Nat.succ (Nat.mod (Nat.succ r) δ))) 32768)) :: ih) n
/-- the triangles of the root and of the steps -/
def tsL (K : Nat) (root : List Nat) (fs : List Nat) : List Nat := List.rec (List.rec [] (fun X _ ih => trs K X :: ih) fs) (fun X _ ih => X :: ih) root
/-- all steps are there -/
def acK (K : Nat) (Ts : List Nat) (U : Nat) : Bool := List.rec true (fun T _ ih => and (Nat.beq (Nat.land (Nat.xor (full K) (pl K T 15)) (cpl K U)) 0) ih) Ts
/-- **The test of a batch of final paths of a census.** -/
def batK (N F K δ : Nat) (t u : Mx) (c : Nat) (L : Lb) (fs : List Nat) (U : Nat) : Bool :=
  frL (tsL K (rts K δ δ) fs) fun Ts => and (acK K Ts U) (tabK N F K t u c L Ts U)
end CAP.Slice
