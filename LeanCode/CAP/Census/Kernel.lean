module

public import CAP.Lanes.Kernel

/-!
# The census of triangulations: the kernel code

Every lane is one leaf of the search, with its whole path. A lane has `ω` bits and a label `β` bits. A field of a path has the label `x` from the bit 0 on, the label `y` from the bit `β` on, the
third vertex `c` from the bit `2 β` on, the bit `3 β` if the path has a step here, and the bit `3 β + 1` if the search ends here since the edge `xy` has no admissible third vertex. The state is
recomputed along all paths at once.
-/

@[expose] public section

namespace CAP.Census

open CAP.Lanes

/-- One state in every lane: rows and columns of the known triangles, the used labels, the counters, the slack. -/
structure PS where
  q : Nat → Nat
  t : Nat → Nat
  u : Nat
  g : Nat → Nat
  s : Nat

/-- A decoded step. -/
structure Dec where
  a : Nat
  k : Nat
  x : Nat
  y : Nat
  c : Nat

def decode (ω β O D : Nat) : Dec :=
  let a := sp ω O (Nat.mul 3 β) D
  let k := sp ω O (Nat.succ (Nat.mul 3 β)) D
  let e := Nat.lor a k
  ⟨a, k, Nat.land (oh ω β O D 0) e, Nat.land (oh ω β O D β) e, Nat.land (oh ω β O D (Nat.mul 2 β)) a⟩

/-- The rows of `x` and `y`, the four units of the degree sum, and the admissible third vertices. -/
structure Flt where
  qx : Nat
  qy : Nat
  nx : Nat
  ny : Nat
  a1 : Nat
  a2 : Nat
  a3 : Nat
  a4 : Nat
  ad : Nat

/-- The labels with an edge that has a known triangle on one side only. -/
def opn (ω : Nat) (s : PS) : Nat := orN (fun i => Nat.xor (s.q i) (s.t i)) ω

/-- The candidates that would raise the sum of the degrees too much. -/
def bad (ω O a1 a2 a3 a4 s : Nat) : Nat :=
  let b1 := Nat.lor a1 a2
  let n1 := Nat.land a1 a2
  let b2 := Nat.lor a3 a4
  let n2 := Nat.land a3 a4
  Nat.lor (Nat.lor (Nat.land (Nat.lor b1 b2) (no ω O (lt ω O (Nat.mul 0 O) s)))
      (Nat.land (Nat.lor (Nat.lor n1 n2) (Nat.land b1 b2)) (no ω O (lt ω O (Nat.mul 1 O) s))))
    (Nat.lor (Nat.land (Nat.lor (Nat.land n1 b2) (Nat.land b1 n2)) (no ω O (lt ω O (Nat.mul 2 O) s)))
      (Nat.land (Nat.land n1 n2) (no ω O (lt ω O (Nat.mul 3 O) s))))

def filt (ω O δ NN : Nat) (s : PS) (d : Dec) : Flt :=
  let qx := sel ω O s.q d.x
  let qy := sel ω O s.q d.y
  let tx := sel ω O s.t d.x
  let nx := Nat.lor qx tx
  let ny := Nat.lor qy (sel ω O s.t d.y)
  let a1 := Nat.land (no ω O nx) (nz ω O (Nat.land (s.g δ) d.x))
  let a2 := Nat.land (no ω O ny) (nz ω O (Nat.land (s.g δ) d.y))
  let a3 := Nat.land (no ω O (Nat.land nx ny)) (s.g δ)
  let a4 := Nat.land (no ω O (Nat.lor nx ny)) (s.g (Nat.sub δ 1))
  let old := Nat.land (Nat.land s.u (opn ω s)) (no ω O (Nat.lor (Nat.lor d.x d.y) (Nat.lor qy tx)))
  let new := Nat.land (Nat.land (next ω O s.u) (no ω O s.u)) (Nat.mul NN O)
  ⟨qx, qy, nx, ny, a1, a2, a3, a4, Nat.land (Nat.lor old new) (no ω O (bad ω O a1 a2 a3 a4 s.s))⟩

noncomputable def step (ω O : Nat) (s : PS) (d : Dec) (f : Flt) : PS :=
  let xa := Nat.land d.x d.a
  let nxc := nz ω O (Nat.land f.nx d.c)
  let nyc := nz ω O (Nat.land f.ny d.c)
  let e1 := Nat.land d.a (Nat.lor (Nat.lor (Nat.land d.x (no ω O nxc)) (Nat.land d.y (no ω O nyc)))
    (Nat.land d.c (no ω O (Nat.land nxc nyc))))
  let e2 := Nat.land d.c (no ω O (Nat.lor nxc nyc))
  ⟨fun i => Nat.lor (s.q i) (Nat.lor (Nat.land (sp ω O i xa) d.y) (Nat.lor (Nat.land (sp ω O i d.y) d.c) (Nat.land (sp ω O i d.c) d.x))),
    fun j => Nat.lor (s.t j) (Nat.lor (Nat.land (sp ω O j d.y) xa) (Nat.lor (Nat.land (sp ω O j d.c) d.y) (Nat.land (sp ω O j d.x) d.c))),
    Nat.lor s.u d.c,
    fun k => Nat.rec (s.g 0) (fun j _ => Nat.lor (s.g (Nat.succ j)) (Nat.lor (Nat.land e1 (s.g j)) (Nat.land e2 (s.g (Nat.pred j))))) k,
    dec ω O (dec ω O (dec ω O (dec ω O s.s (nz ω O (Nat.land f.a1 d.c))) (nz ω O (Nat.land f.a2 d.c))) (nz ω O (Nat.land f.a3 d.c)))
      (nz ω O (Nat.land f.a4 d.c))⟩

/-- The state of the run: `v` marks the lanes that differ from the next lane so far, `w` those that differ from the lane before;
`e1` and `e2` collect the errors of a lane and of a pair of lanes; `k` marks the lanes that have ended without an admissible third
vertex. -/
structure RS where
  s : PS
  v : Nat
  w : Nat
  e1 : Nat
  e2 : Nat
  k : Nat

/-- The errors of one lane. -/
def err1 (ω O : Nat) (d : Dec) (f : Flt) (w : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land d.k f.ad) (Nat.land d.c (no ω O f.ad)))
    (Nat.lor (Nat.lor (Nat.land d.x (no ω O f.qy)) (Nat.land d.y f.qx)) (Nat.land (Nat.land d.a (Nat.land (blw ω O d.c) f.ad)) w))

/-- The bits of a step besides its choice: the two labels and the two flags. -/
def fixed (β : Nat) : Nat := Nat.add (Nat.sub (Nat.shiftLeft 1 (Nat.mul 2 β)) 1) (Nat.shiftLeft 3 (Nat.mul 3 β))

/-- The errors of a lane and the next one. -/
def err2 (ω β O D : Nat) (d : Dec) (f : Flt) (v now : Nat) : Nat :=
  let b := blw ω O d.c
  let hi := Nat.land (no ω O (Nat.lor d.c b)) f.ad
  Nat.lor (Nat.land (Nat.land d.a hi) v)
    (Nat.land now (Nat.lor (Nat.lor (Nat.land hi (Nat.shiftRight b ω)) (Nat.land (Nat.xor D (Nat.shiftRight D ω)) (Nat.mul (fixed β) O)))
      (Nat.lor (no ω O d.a) (Nat.land (Nat.shiftRight d.c ω) (Nat.lor d.c b)))))

noncomputable def stepR (ω β O δ NN D : Nat) (r : RS) : RS :=
  let d := decode ω β O D
  let f := filt ω O δ NN r.s d
  let now := Nat.land (nz ω O (Nat.xor D (Nat.shiftRight D ω))) (no ω O r.v)
  ⟨step ω O r.s d f, Nat.lor r.v now, Nat.lor r.w (Nat.shiftLeft now ω), Nat.lor r.e1 (err1 ω O d f r.w),
    Nat.lor r.e2 (err2 ω β O D d f r.v now), Nat.lor r.k d.k⟩

noncomputable def run (ω β O δ NN : Nat) (ds : List Nat) (r : RS) : RS :=
  List.rec (motive := fun _ => RS → RS) (fun r => r) (fun D _ ih r => ih (stepR ω β O δ NN D r)) ds r

/-! ## The ends of the paths -/

/-- The number of known neighbours of the label `i`. -/
def dgr (ω O : Nat) (s : PS) (i : Nat) : Nat := cnt ω O (Nat.lor (s.q i) (s.t i))

/-- The sum of `f i` over the labels `i ∈ X`. -/
def sumS (ω O : Nat) (f : Nat → Nat) (X : Nat) : Nat := Nat.rec 0 (fun i s => ad ω O s (Nat.land (f i) (sp ω O i X))) ω

/-- The list of the values `f 0, …, f (n - 1)`. -/
noncomputable def lst (f : Nat → Nat) (n : Nat) : List Nat :=
  Nat.rec (motive := fun _ => List Nat → List Nat) (fun l => l) (fun i ih l => ih (List.cons (f i) l)) n []

/-- The element `i` of a list. -/
noncomputable def nth (l : List Nat) (i : Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun a _ ih i => Nat.rec a (fun j _ => ih j) i) l i

/-- The bits of a number that can be multiplied by ten in a lane: `2 ^ (ω - 5) - 1`. -/
def digits (ω : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 (Nat.sub ω 5)) 1

/-- The weighted sum of the degrees around the label 0 that starts at the neighbour `1 + r`; `up` is the direction. -/
noncomputable def wsum (ω O δ : Nat) (dg : Nat → Nat) (r : Nat) (up : Bool) : Nat :=
  Nat.rec 0 (fun k s => ad ω O (Nat.mul 10 (Nat.land s (Nat.mul (digits ω) O)))
    (dg (Nat.add 1 (Nat.mod (Bool.rec (Nat.sub (Nat.add r δ) (Nat.add k 1)) (Nat.add r (Nat.add k 1)) up) δ)))) (Nat.sub δ 1)

/-- The lanes whose path differs from the path that the network brings there from the list of the final paths. -/
noncomputable def differ (ω O C n : Nat) (ds fs : List Nat) : Nat :=
  List.rec (motive := fun _ => List Nat → Nat) (fun _ => 0)
    (fun D _ ih fs => List.rec (motive := fun _ => Nat) (Nat.mul (full ω) O) (fun F fs _ => Nat.lor (Nat.xor D (net ω O C n F)) (ih fs)) fs)
    ds fs

/-- The used labels whose neighbours are all known. -/
def cls (ω O : Nat) (s : PS) : Nat := Nat.land s.u (no ω O (opn ω s))

/-- A label of `X` is not in `Y`. -/
def out (ω O X Y : Nat) : Nat := nz ω O (Nat.land X (no ω O Y))

/-- A shut label has too few neighbours. -/
def endSmall (ω O δ : Nat) (s : PS) : Nat := out ω O (cls ω O s) (s.g δ)

/-- All used labels are shut, but labels are missing. -/
def endEarly (ω O NN : Nat) (s : PS) : Nat := Nat.land (no ω O (nz ω O (Nat.land s.u (opn ω s)))) (nz ω O (Nat.xor s.u (Nat.mul NN O)))

/-- All labels are used and shut, and the path is in the list of the final paths. The bit 14 of `W` marks these lanes. -/
noncomputable def endFinal (ω O NN W C n : Nat) (ds fs : List Nat) (s : PS) : Nat :=
  Nat.land (sp ω O 14 W) (no ω O (nz ω O (Nat.lor (Nat.xor (cls ω O s) (Nat.mul NN O)) (differ ω O C n ds fs))))

/-- The labels `1, …, δ`. -/
def star (O δ : Nat) : Nat := Nat.mul (Nat.sub (Nat.shiftLeft 1 (Nat.add δ 1)) 2) O

/-- A shut label `v` of degree `δ` has a shut neighbour `w` whose degree is less than that of the label 1, or not larger while the sum
of the degrees around `v` is less than around the label 0. The two labels are given in `W`. -/
noncomputable def endPair (ω β O δ W : Nat) (s : PS) (dg : Nat → Nat) : Nat :=
  let v := oh ω β O W 0
  let w := oh ω β O W β
  let nv := sel ω O s.q v
  let dw := sel ω O dg w
  Nat.land (Nat.land (Nat.land (no ω O (out ω O (Nat.lor v w) (cls ω O s))) (nz ω O (Nat.land nv w))) (lt ω O (sel ω O dg v) (Nat.mul (Nat.add δ 1) O)))
    (Nat.lor (lt ω O dw (dg 1)) (Nat.land (Nat.land (no ω O (out ω O nv (cls ω O s))) (no ω O (lt ω O (dg 1) dw)))
      (lt ω O (sumS ω O dg nv) (sumS ω O dg (star O δ)))))

/-- The labels `1, …, δ` are shut, and another start or the other direction gives a smaller weighted sum. -/
noncomputable def endTurn (ω O δ : Nat) (s : PS) (dg : Nat → Nat) : Nat :=
  let w0 := wsum ω O δ dg 0 true
  Nat.land (no ω O (out ω O (star O δ) (cls ω O s)))
    (orN (fun r => Nat.land (no ω O (lt ω O (dg 1) (dg (Nat.add 1 r)))) (Nat.lor (lt ω O (wsum ω O δ dg r true) w0) (lt ω O (wsum ω O δ dg r false) w0))) δ)

/-- The lanes whose end is settled. -/
noncomputable def ends (ω β O δ NN W C n : Nat) (ds fs : List Nat) (r : RS) : Nat :=
  let dg := nth (lst (dgr ω O r.s) ω)
  Nat.lor (Nat.lor (Nat.lor r.k (endSmall ω O δ r.s)) (Nat.lor (endEarly ω O NN r.s) (endFinal ω O NN W C n ds fs r.s)))
    (Nat.lor (endPair ω β O δ W r.s dg) (endTurn ω O δ r.s dg))

/-- The first state: the star of the label 0, whose rows and columns are given. -/
noncomputable def root (ω O δ s0 : Nat) (q0 t0 : List Nat) : PS :=
  ⟨fun i => Nat.mul (nth q0 i) O, fun j => Nat.mul (nth t0 j) O, Nat.mul (Nat.sub (Nat.shiftLeft 1 (Nat.add δ 1)) 1) O,
    fun k => Nat.mul (Nat.rec (full ω) (fun k _ => Bool.rec (Bool.rec 0 1 (Nat.ble k (Nat.sub δ 1))) (Nat.sub (Nat.shiftLeft 1 (Nat.add δ 1)) 1) (Nat.ble k 2)) k) O,
    Nat.mul s0 O⟩

/-- The test of a part of the list of the paths. `O` has the value 1 in every lane, `P` in the lanes that are followed by a lane of
this part or by nothing. -/
noncomputable def chunk (ω β O P δ NN W C n v w : Nat) (ds fs : List Nat) (r : PS) : Bool :=
  let z := run ω β O δ NN ds ⟨r, v, w, 0, 0, 0⟩
  Nat.beq (Nat.lor z.e1 (Nat.land (Nat.mul (full ω) P) (Nat.lor z.e2 (no ω O (ends ω β O δ NN W C n ds fs z))))) 0

/-- The lanes from `off` on. -/
noncomputable def shift (ω off : Nat) (fs : List Nat) : List Nat := List.rec [] (fun F _ ih => List.cons (Nat.shiftRight F (Nat.mul ω off)) ih) fs

/-- All numbers of the list have at most `K` lanes. -/
noncomputable def fits (ω K : Nat) (fs : List Nat) : Bool :=
  Nat.beq (List.rec 0 (fun F _ s => Nat.lor (Nat.shiftRight F (Nat.mul ω K)) s) fs) 0

/-- The numbers in the lane `l`. -/
noncomputable def lane (ω l : Nat) (ds : List Nat) : List Nat := List.rec [] (fun D _ ih => List.cons (slot ω D l) ih) ds

/-- The test of a part: the numbers `ds` of the steps, the labels `W` of the ends, the control `C` of the network, and the numbers `fs` of
the steps of the final paths. The part has `L` paths; if it is not the last one then the first path of the next part
follows. -/
noncomputable def part (ω β N δ L n : Nat) (first last : Bool) (q0 t0 ds : List Nat) (W C : Nat) (fs : List Nat) : Bool :=
  chunk ω β (ones ω (Bool.rec (Nat.add L 1) L last)) (ones ω L) δ (Nat.sub (Nat.shiftLeft 1 N) 1) W C n
    (Bool.rec 0 (Nat.shiftLeft (full ω) (Nat.mul ω (Nat.sub L 1))) last) (Bool.rec 0 (full ω) first)
    ds fs (root ω (ones ω (Bool.rec (Nat.add L 1) L last)) δ (Nat.sub (Nat.mul (Nat.sub 6 δ) N) 12) q0 t0)

/-- Two lists of numbers are equal. -/
noncomputable def eqL (a b : List Nat) : Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun b => List.rec true (fun _ _ _ => false) b)
    (fun x _ ih b => List.rec false (fun y b _ => and (Nat.beq x y) (ih b)) b) a b

/-- The complete test of a part: `a` is the first path of the part, `b` that of the next part. The final paths of the part are among those of
the lanes from `off` on in the numbers `fs`, which have at most `off + K` lanes. -/
noncomputable def partAll (ω β N δ L n off K : Nat) (first last : Bool) (q0 t0 ds : List Nat) (W C : Nat) (fs a b : List Nat) : Bool :=
  and (and (eqL (lane ω 0 ds) a) (or last (eqL (lane ω L ds) b)))
    (and (fits ω K (shift ω off fs)) (part ω β N δ L n first last q0 t0 ds W C (shift ω off fs)))

end CAP.Census
