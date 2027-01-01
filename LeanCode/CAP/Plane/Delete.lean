module

public import CAP.Plane.Chord

/-! # Deletion of an edge -/

@[expose] public section

namespace CAP.Plane

open Finset

namespace PMap

variable {V : Type} [Fintype V]

open Classical in
/-- The rotation after the deletion of the edge `pq`. -/
noncomputable def delNx (T : PMap V) (p q : V) (u x : V) : V :=
  if u = p ∧ T.nx p x = q then T.nx p q else if u = q ∧ T.nx q x = p then T.nx q p else T.nx u x

set_option maxHeartbeats 1000000 in
theorem exists_delete (T : PMap V) {p q : V} (hpq : T.adj p q) (hp : T.nx p q ≠ q) (hq : T.nx q p ≠ p) :
    ∃ T' : PMap V, (∀ x y, T'.adj x y ↔ T.adj x y ∧ ¬ (x = p ∧ y = q) ∧ ¬ (x = q ∧ y = p)) ∧
      ∀ x, T.nx p x = q → T'.nx p x = T.nx p q := by
  classical
  have npq : p ≠ q := T.irr hpq
  have ep1 : ∀ x, T.nx p x = q → T.delNx p q p x = T.nx p q := fun x h => by simp [delNx, h]
  have ep2 : ∀ x, T.nx p x ≠ q → T.delNx p q p x = T.nx p x := fun x h => by simp [delNx, h, npq]
  have eq1 : ∀ x, T.nx q x = p → T.delNx p q q x = T.nx q p := fun x h => by simp [delNx, h, npq.symm]
  have eq2 : ∀ x, T.nx q x ≠ p → T.delNx p q q x = T.nx q x := fun x h => by simp [delNx, h, npq.symm]
  have eo : ∀ u x, u ≠ p → u ≠ q → T.delNx p q u x = T.nx u x := fun u x h1 h2 => by simp [delNx, h1, h2]
  let adj' : V → V → Prop := fun x y => T.adj x y ∧ ¬ (x = p ∧ y = q) ∧ ¬ (x = q ∧ y = p)
  have nxadj : ∀ {u x}, adj' u x → adj' u (T.delNx p q u x) := by
    rintro u x ⟨h, h1, h2⟩
    by_cases hu : u = p
    · subst hu
      by_cases e : T.nx u x = q
      · rw [ep1 x e]; exact ⟨T.nx_adj hpq, fun h => hp h.2, fun h => npq h.1⟩
      · rw [ep2 x e]; exact ⟨T.nx_adj h, fun h => e h.2, fun h => npq h.1⟩
    by_cases hu2 : u = q
    · subst hu2
      by_cases e : T.nx u x = p
      · rw [eq1 x e]; exact ⟨T.nx_adj (T.symm hpq), fun h => npq h.1.symm, fun h => hq h.2⟩
      · rw [eq2 x e]; exact ⟨T.nx_adj h, fun h => npq h.1.symm, fun h => e h.2⟩
    · rw [eo u x hu hu2]; exact ⟨T.nx_adj h, fun h => hu h.1, fun h => hu2 h.1⟩
  have inj1 : ∀ {a b : V}, T.adj a b → ∀ {x y}, T.adj a x → T.adj a y → x ≠ b → y ≠ b →
      (if T.nx a x = b then T.nx a b else T.nx a x) = (if T.nx a y = b then T.nx a b else T.nx a y) → x = y := by
    intro a b hab x y hx hy nx ny e
    by_cases h1 : T.nx a x = b <;> by_cases h2 : T.nx a y = b
    · exact T.nx_inj hx hy (h1.trans h2.symm)
    · rw [if_pos h1, if_neg h2] at e; exact (ny (T.nx_inj hy hab e.symm)).elim
    · rw [if_neg h1, if_pos h2] at e; exact (nx (T.nx_inj hx hab e)).elim
    · rw [if_neg h1, if_neg h2] at e; exact T.nx_inj hx hy e
  have epi : ∀ x, T.delNx p q p x = if T.nx p x = q then T.nx p q else T.nx p x := fun x => by
    by_cases h : T.nx p x = q
    · rw [ep1 x h, if_pos h]
    · rw [ep2 x h, if_neg h]
  have eqi : ∀ x, T.delNx p q q x = if T.nx q x = p then T.nx q p else T.nx q x := fun x => by
    by_cases h : T.nx q x = p
    · rw [eq1 x h, if_pos h]
    · rw [eq2 x h, if_neg h]
  have nxinj : ∀ {u x y}, adj' u x → adj' u y → T.delNx p q u x = T.delNx p q u y → x = y := by
    rintro u x y ⟨hx, hx1, hx2⟩ ⟨hy, hy1, hy2⟩ e
    by_cases hu : u = p
    · subst hu
      rw [epi, epi] at e
      exact inj1 hpq hx hy (fun h => hx1 ⟨rfl, h⟩) (fun h => hy1 ⟨rfl, h⟩) e
    by_cases hu2 : u = q
    · subst hu2
      rw [eqi, eqi] at e
      exact inj1 (T.symm hpq) hx hy (fun h => hx2 ⟨rfl, h⟩) (fun h => hy2 ⟨rfl, h⟩) e
    · rw [eo u x hu hu2, eo u y hu hu2] at e
      exact T.nx_inj hx hy e
  have cyc1 : ∀ {a b : V}, T.nx a b ≠ b → ∀ s : V → Prop, (∃ x, s x ∧ T.adj a x ∧ x ≠ b) →
      (∀ x, s x → T.adj a x → x ≠ b → s (if T.nx a x = b then T.nx a b else T.nx a x)) →
      ∀ x, T.adj a x → x ≠ b → s x := by
    intro a b hb s ⟨x0, hx0, ax0, nx0⟩ cl x hx nxb
    refine (T.cyc a (fun y => (y ≠ b → s y) ∧ (y = b → s (T.nx a b))) ⟨x0, ⟨fun _ => hx0, fun h => (nx0 h).elim⟩, ax0⟩
      ?_ x hx).1 nxb
    rintro y ⟨h1, h2⟩ ay
    by_cases h : y = b
    · rw [h]; exact ⟨fun _ => h2 h, fun h => (hb h).elim⟩
    · have := cl y (h1 h) ay h
      by_cases h3 : T.nx a y = b
      · rw [if_pos h3] at this; exact ⟨fun h4 => (h4 h3).elim, fun _ => this⟩
      · rw [if_neg h3] at this; exact ⟨fun _ => this, fun h4 => (h3 h4).elim⟩
  have cyc' : ∀ (u : V) (s : V → Prop), (∃ x, s x ∧ adj' u x) →
      (∀ x, s x → adj' u x → s (T.delNx p q u x)) → ∀ x, adj' u x → s x := by
    rintro u s ⟨x0, hx0, ax0, h1, h2⟩ cl x ⟨ax, hx1, hx2⟩
    by_cases hu : u = p
    · subst hu
      refine cyc1 hp s ⟨x0, hx0, ax0, fun h => h1 ⟨rfl, h⟩⟩ (fun y hy ay ny => ?_) x ax (fun h => hx1 ⟨rfl, h⟩)
      have := cl y hy ⟨ay, fun h => ny h.2, fun h => npq h.1⟩
      rwa [epi] at this
    by_cases hu2 : u = q
    · subst hu2
      refine cyc1 hq s ⟨x0, hx0, ax0, fun h => h2 ⟨rfl, h⟩⟩ (fun y hy ay ny => ?_) x ax (fun h => hx2 ⟨rfl, h⟩)
      have := cl y hy ⟨ay, fun h => npq h.1.symm, fun h => ny h.2⟩
      rwa [eqi] at this
    · refine T.cyc u s ⟨x0, hx0, ax0⟩ (fun y hy ay => ?_) x ax
      have := cl y hy ⟨ay, fun h => hu h.1, fun h => hu2 h.1⟩
      rwa [eo u y hu hu2] at this
  have pot' : ∀ z : V → V → Bit, (∀ x y, z x y = z y x) → (∀ x y, ¬ adj' x y → z x y = 0) →
      (∀ u, ∑ x, z u x = 0) → ∃ f : V → V → Bit,
        (∀ x u, adj' x u → f u (T.delNx p q u x) = f x u) ∧ (∀ x u, adj' x u → f x u + f u x = z x u) := by
    intro z zs zn ze
    obtain ⟨f, h1, h2⟩ := T.pot z zs (fun x y h => zn x y (fun h' => h h'.1)) ze
    have z0 : z p q = 0 := zn p q (fun h => h.2.1 ⟨rfl, rfl⟩)
    have e0 : f p q = f q p := by
      have := h2 p q hpq
      rw [z0] at this
      have := bit_eq_of_add this
      rw [add_zero] at this
      exact this.symm
    refine ⟨f, ?_, fun x u h => h2 x u h.1⟩
    rintro x u ⟨ax, hx1, hx2⟩
    by_cases hu : u = p
    · subst hu
      by_cases e : T.nx u x = q
      · rw [ep1 x e, h1 q u (T.symm hpq), ← e0, ← e, h1 x u ax]
      · rw [ep2 x e, h1 x u ax]
    by_cases hu2 : u = q
    · subst hu2
      by_cases e : T.nx u x = p
      · rw [eq1 x e, h1 p u hpq, e0, ← e, h1 x u ax]
      · rw [eq2 x e, h1 x u ax]
    · rw [eo u x hu hu2, h1 x u ax]
  refine ⟨{ adj := adj', symm := ?_, irr := fun h => T.irr h.1, nx := T.delNx p q, nx_adj := nxadj, nx_inj := nxinj,
            cyc := cyc', pot := pot' }, fun _ _ => Iff.rfl, ep1⟩
  rintro x y ⟨h, h1, h2⟩
  exact ⟨T.symm h, fun h' => h2 ⟨h'.2, h'.1⟩, fun h' => h1 ⟨h'.2, h'.1⟩⟩

end PMap
end CAP.Plane
