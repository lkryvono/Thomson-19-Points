module

public import CAP.Core.Packed

/-!
# Operations on many small fields: the kernel code

A number holds one field of `ω` bits for every lane. A field is a set of labels below `ω`, or a small number. Every operation of this file is one short sequence of operations on large numbers,
and it acts in every lane separately, without any condition on the operands. The argument `O` is `ones ω L`, the number with the value 1 in each of `L` lanes. A label has `β` bits.

Two widths are in use: `ω = 16`, `β = 4` for at most 16 labels, and `ω = 32`, `β = 5` for at most 32 labels (`Wd`, `Ops.lean`). The constants below are evaluated by the kernel once for every
theorem. `CAP.Lanes.Ops` proves what the operations do in a lane.
-/

@[expose] public section

namespace CAP.Lanes

/-- All bits of a lane. -/
def full (ω : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 ω) 1

/-- The highest bit of a lane. -/
def half (ω : Nat) : Nat := Nat.shiftLeft 1 (Nat.pred ω)

/-- All bits but the highest one. -/
def low (ω : Nat) : Nat := Nat.sub (half ω) 1

/-- All bits of the lanes whose bit `i` is set. -/
def sp (ω O i X : Nat) : Nat := Nat.mul (full ω) (Nat.land (Nat.shiftRight X i) O)

/-- The complement. -/
def no (ω O X : Nat) : Nat := Nat.xor (Nat.mul (full ω) O) X

/-- The value without the highest bit. -/
def lo (ω O X : Nat) : Nat := Nat.land X (Nat.mul (low ω) O)

/-- All bits of the lanes that are not zero. -/
def nz (ω O X : Nat) : Nat := sp ω O (Nat.pred ω) (Nat.lor (Nat.add (lo ω O X) (Nat.mul (low ω) O)) X)

/-- All bits of the lanes with `A < B`, without the highest bits. -/
def lt (ω O A B : Nat) : Nat := sp ω O (Nat.pred ω) (Nat.sub (Nat.add (lo ω O B) (Nat.mul (low ω) O)) (lo ω O A))

/-- The sum, without the highest bits. -/
def ad (ω O A B : Nat) : Nat := Nat.add (lo ω O A) (lo ω O B)

/-- `A - 1` in the lanes where `M` is set, modulo `2 ^ (ω - 1)`. -/
def dec (ω O A M : Nat) : Nat := lo ω O (Nat.sub (Nat.lor A (Nat.mul (half ω) O)) (Nat.land M O))

/-- The elements below that of the singleton `C`. -/
def blw (ω O C : Nat) : Nat := lo ω O (Nat.sub (Nat.lor C (Nat.mul (half ω) O)) O)

/-- The set `{j + 1 : j ∈ X} ∪ {0}`. -/
def next (ω O X : Nat) : Nat := Nat.lor (Nat.shiftLeft (lo ω O X) 1) O

/-- The labels whose bit `i` is not set: `(2 ^ ω - 1) / (2 ^ (2 ^ i) + 1)`. -/
def pat (ω i : Nat) : Nat := Nat.div (full ω) (Nat.succ (Nat.shiftLeft 1 (Nat.shiftLeft 1 i)))

/-- The singleton of the number in the bits `b, …, b + β - 1`. -/
def oh (ω β O D b : Nat) : Nat :=
  Nat.rec (Nat.mul (full ω) O) (fun i s => Nat.land s (Nat.xor (Nat.mul (pat ω i) O) (sp ω O (Nat.add b i) D))) β

/-- The union of `f 0, …, f (n - 1)`. -/
def orN (f : Nat → Nat) (n : Nat) : Nat := Nat.rec 0 (fun i s => Nat.lor s (f i)) n

/-- The union of the rows `f i` with `i ∈ X`. -/
def sel (ω O : Nat) (f : Nat → Nat) (X : Nat) : Nat := orN (fun i => Nat.land (f i) (sp ω O i X)) ω

/-- The number of elements. -/
def cnt (ω O X : Nat) : Nat := Nat.rec 0 (fun i s => Nat.add s (Nat.land (Nat.shiftRight X i) O)) ω

/-- One stage of a network: a lane keeps its value, or it takes the value of the lane `2 ^ k` places before it. -/
def mv (ω O C k X : Nat) : Nat := Nat.xor X (Nat.land (Nat.xor X (Nat.shiftLeft X (Nat.shiftLeft ω k))) (sp ω O k C))

/-- The network with the stages `n - 1, …, 0`. The bit `k` of the lane of `C` controls the stage `k`. -/
def net (ω O C : Nat) (n X : Nat) : Nat := Nat.rec (motive := fun _ => Nat → Nat) (fun X => X) (fun k ih X => ih (mv ω O C k X)) n X

end CAP.Lanes
