module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# Graphs with a rotation in which every cycle separates

`PMap V` is a graph on a finite set `V` together with a cyclic order of the neighbours of every vertex:
`nx v a` is the neighbour of `v` after `a`. The planarity is the property `pot`: for every even weighting
`z` of the edges by elements of the field with two elements there is a value on every directed edge which
is constant along the boundary of a face and which changes across an edge by the weight of the edge. For a
graph that is drawn on the sphere by arcs without crossings this value is the parity of a winding number.

No topology is used in this file or in the files that follow it. The property `pot` enters in three places:
a face of a graph without cut vertices does not return to a vertex, two chords of a face do not cross, and
Euler's inequality holds.
-/

@[expose] public section

namespace CAP.Plane

open Finset

abbrev Bit := ZMod 2

theorem bit_twice (b : Bit) : b + b = 0 := by
  rw [← two_mul, show (2 : Bit) = 0 by decide, zero_mul]

theorem bit_eq_of_add {a b c : Bit} (h : a + b = c) : b = a + c := by
  rw [← h, ← add_assoc, bit_twice, zero_add]

theorem bit_ne_succ (a : Bit) : a ≠ a + 1 := by
  intro h
  exact one_ne_zero (left_eq_add.mp h)

/-- A graph with a rotation and with face potentials. -/
structure PMap (V : Type) [Fintype V] where
  adj : V → V → Prop
  symm : ∀ {a b}, adj a b → adj b a
  irr : ∀ {a b}, adj a b → a ≠ b
  nx : V → V → V
  nx_adj : ∀ {v a}, adj v a → adj v (nx v a)
  nx_inj : ∀ {v a b}, adj v a → adj v b → nx v a = nx v b → a = b
  cyc : ∀ (v : V) (s : V → Prop), (∃ a, s a ∧ adj v a) → (∀ a, s a → adj v a → s (nx v a)) →
    ∀ a, adj v a → s a
  pot : ∀ z : V → V → Bit, (∀ a b, z a b = z b a) → (∀ a b, ¬ adj a b → z a b = 0) →
    (∀ v, ∑ b, z v b = 0) →
    ∃ p : V → V → Bit, (∀ a v, adj a v → p v (nx v a) = p a v) ∧ (∀ a v, adj a v → p a v + p v a = z a v)

namespace PMap

variable {V : Type} [Fintype V] (T : PMap V)

theorem exists_pred {v a : V} (h : T.adj v a) : ∃ x, T.adj v x ∧ T.nx v x = a :=
  T.cyc v (fun w => ∃ x, T.adj v x ∧ T.nx v x = w) ⟨_, ⟨a, h, rfl⟩, T.nx_adj h⟩
    (fun w _ hw => ⟨w, hw, rfl⟩) a h

/-- Around a vertex without weights the potential is constant. -/
theorem around {z p : V → V → Bit} {v : V} (h1 : ∀ a, T.adj a v → p v (T.nx v a) = p a v)
    (h2 : ∀ a, T.adj a v → p a v + p v a = z a v) (h0 : ∀ a, T.adj a v → z a v = 0) {x y : V}
    (hx : T.adj v x) (hy : T.adj v y) : p v x = p v y := by
  refine (T.cyc v (fun w => p v x = p v w) ⟨x, rfl, hx⟩ (fun w hw ha => ?_) y hy)
  have e := h2 w (T.symm ha)
  rw [h0 w (T.symm ha)] at e
  have e' : p w v = p v w := by
    have := bit_eq_of_add e
    rw [add_zero] at this
    exact this.symm
  rw [h1 w (T.symm ha), e', hw]

end PMap
end CAP.Plane
