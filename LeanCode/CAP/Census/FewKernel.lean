module

public import CAP.Census.Kernel

/-!
# A census with two further tests at the ends: the kernel code

The triangulations of this census have only degrees of at most `Δ`, and two adjacent vertices have no more than two common neighbours. A path may end when its state violates one of these
conditions. Everything else is as in `CAP/Census/Kernel.lean`.
-/

@[expose] public section

namespace CAP.Census

open CAP.Lanes

/-- A label has more than `Δ` known neighbours. -/
noncomputable def endBig (ω O Δ : Nat) (dg : Nat → Nat) : Nat := orN (fun i => lt ω O (Nat.mul Δ O) (dg i)) ω

/-- The known neighbours of the label in `v`. -/
def nbs (ω O : Nat) (s : PS) (v : Nat) : Nat := Nat.lor (sel ω O s.q v) (sel ω O s.t v)

/-- Two joined labels have more than two known common neighbours. The two labels are given in `W`. -/
def endThree (ω β O W : Nat) (s : PS) : Nat :=
  Nat.land (nz ω O (Nat.land (nbs ω O s (oh ω β O W 0)) (oh ω β O W β)))
    (lt ω O (Nat.mul 2 O) (cnt ω O (Nat.land (nbs ω O s (oh ω β O W 0)) (nbs ω O s (oh ω β O W β)))))

/-- The lanes whose end is settled. -/
noncomputable def endsF (ω β O δ Δ NN W C n : Nat) (ds fs : List Nat) (r : RS) : Nat :=
  Nat.lor (ends ω β O δ NN W C n ds fs r) (Nat.lor (endBig ω O Δ (nth (lst (dgr ω O r.s) ω))) (endThree ω β O W r.s))

/-- The test of a part of the list of the paths. `O` has the value 1 in every lane, `P` in the lanes that are followed by a lane of
this part or by nothing. -/
noncomputable def chunkF (ω β O P δ Δ NN W C n v w : Nat) (ds fs : List Nat) (r : PS) : Bool :=
  let z := run ω β O δ NN ds ⟨r, v, w, 0, 0, 0⟩
  Nat.beq (Nat.lor z.e1 (Nat.land (Nat.mul (full ω) P) (Nat.lor z.e2 (no ω O (endsF ω β O δ Δ NN W C n ds fs z))))) 0

/-- The test of a part: the numbers `ds` of the steps, the labels `W` of the ends, the control `C` of the network, and the numbers `fs` of
the steps of the final paths. The part has `L` paths; if it is not the last one then the first path of the next part
follows. -/
noncomputable def partF (ω β N δ Δ L n : Nat) (first last : Bool) (q0 t0 ds : List Nat) (W C : Nat) (fs : List Nat) : Bool :=
  chunkF ω β (ones ω (Bool.rec (Nat.add L 1) L last)) (ones ω L) δ Δ (Nat.sub (Nat.shiftLeft 1 N) 1) W C n
    (Bool.rec 0 (Nat.shiftLeft (full ω) (Nat.mul ω (Nat.sub L 1))) last) (Bool.rec 0 (full ω) first)
    ds fs (root ω (ones ω (Bool.rec (Nat.add L 1) L last)) δ (Nat.sub (Nat.mul (Nat.sub 6 δ) N) 12) q0 t0)

/-- The complete test of a part: `a` is the first path of the part, `b` that of the next part. The final paths of the part are among those of
the lanes from `off` on in the numbers `fs`, which have at most `off + K` lanes. -/
noncomputable def partAllF (ω β N δ Δ L n off K : Nat) (first last : Bool) (q0 t0 ds : List Nat) (W C : Nat) (fs a b : List Nat) : Bool :=
  and (and (eqL (lane ω 0 ds) a) (or last (eqL (lane ω L ds) b)))
    (and (fits ω K (shift ω off fs)) (partF ω β N δ Δ L n first last q0 t0 ds W C (shift ω off fs)))

end CAP.Census
