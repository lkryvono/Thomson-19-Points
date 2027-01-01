module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import CAP.Plane.Map
public import Mathlib.FieldTheory.Finite.Basic
public import CAP.Plane.Triangulate

/-!
# Triangulations as an input of the census

`Tri V` is what the census uses of a triangulation: the third vertex `ap x y` of the triangle on the left of the directed
edge `xy`, the connected stars, and the connected graph. `PMap.toTri` gives it for a triangulated plane map.
-/

@[expose] public section

namespace CAP.Census

open Finset CAP.Plane

structure Tri (V : Type) where
  adj : V → V → Prop
  symm : ∀ {x y}, adj x y → adj y x
  irr : ∀ {x y}, adj x y → x ≠ y
  ap : V → V → V
  ap_adj : ∀ {x y}, adj x y → adj y (ap x y)
  ap_rot : ∀ {x y}, adj x y → ap y (ap x y) = x
  star : ∀ (v : V) (s : V → Prop), (∃ a, s a ∧ adj v a) → (∀ a, s a → adj v a → s (ap a v)) → ∀ a, adj v a → s a
  conn : ∀ s : V → Prop, (∃ a, s a) → (∀ a b, s a → adj a b → s b) → ∀ a, s a

namespace Tri

variable {V : Type} (T : Tri V)

/-- The other two directed edges of the triangle. -/
theorem ap_adj' {x y : V} (h : T.adj x y) : T.adj (T.ap x y) x := by
  have := T.ap_adj (T.ap_adj h)
  rwa [T.ap_rot h] at this

theorem ap_rot' {x y : V} (h : T.adj x y) : T.ap (T.ap x y) x = y := by
  have := T.ap_rot (T.ap_adj h)
  rwa [T.ap_rot h] at this

open Classical in
noncomputable def deg [Fintype V] (v : V) : ℕ := (univ.filter fun y => T.adj v y).card

end Tri

/-- The triangles of a triangulated plane map. -/
def _root_.CAP.Plane.PMap.toTri {V : Type} [Fintype V] (T : PMap V) (ht : T.Triangulated) (hc : T.TwoConn)
    (h3 : 3 ≤ Fintype.card V) : Tri V where
  adj := T.adj
  symm := T.symm
  irr := T.irr
  ap x y := T.nx y x
  ap_adj h := T.nx_adj (T.symm h)
  ap_rot h := (ht _ _ h).1
  star := T.cyc
  conn := by
    classical
    rintro s ⟨a, ha⟩ hs b
    by_cases hab : b = a
    · rwa [hab]
    obtain ⟨u, hu⟩ : ∃ u, u ∉ ({a, b} : Finset V) := by
      by_contra hh
      push Not at hh
      have h1 := card_le_card (fun w _ => hh w : (univ : Finset V) ⊆ {a, b})
      rw [card_univ] at h1
      have h2 : ({a, b} : Finset V).card ≤ 2 := card_le_two
      omega
    simp only [mem_insert, mem_singleton, not_or] at hu
    have path := hc u a b (Ne.symm hu.1) (Ne.symm hu.2)
    induction path with
    | refl => exact ha
    | tail _ hst ih =>
      rename_i s' t' _
      by_cases h : s' = a
      · exact hs _ _ (h ▸ ha) hst.1
      · exact hs _ _ (ih h ⟨hu.1, fun h' => hst.2.1 h'.symm⟩) hst.1

theorem _root_.CAP.Plane.PMap.toTri_deg {V : Type} [Fintype V] (T : PMap V) (ht : T.Triangulated) (hc : T.TwoConn)
    (h3 : 3 ≤ Fintype.card V) (v : V) : (T.toTri ht hc h3).deg v = T.deg v := rfl

end CAP.Census
