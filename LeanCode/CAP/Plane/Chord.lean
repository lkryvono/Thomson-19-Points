module

public import CAP.Plane.Map
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Insertion of a chord into a face, and deletion of an edge

If `v` follows `a` and `b` follows `v` on the boundary of a face, and `a`, `b` are different and not adjacent, then the
edge `ab` can be added inside of this face (`exists_insert`). An edge whose ends have other neighbours can be deleted
(`exists_delete`).
-/

@[expose] public section

namespace CAP.Plane

open Finset

namespace PMap

variable {V : Type} [Fintype V]

open Classical in
/-- The rotation after the insertion of the chord `ab` in the corner `a, v, b`. -/
noncomputable def insNx (T : PMap V) (a v b : V) (u x : V) : V :=
  if u = a then (if x = b then v else if T.nx a x = v then b else T.nx a x)
  else if u = b then (if x = a then T.nx b v else if x = v then a else T.nx b x)
  else T.nx u x

open Classical in
/-- The weights of the triangle `a, v, b`. -/
noncomputable def tri (a v b : V) (x y : V) : Bit :=
  if (x = a ∧ y = v) ∨ (x = v ∧ y = a) ∨ (x = v ∧ y = b) ∨ (x = b ∧ y = v) ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  then 1 else 0

omit [Fintype V] in
theorem tri_symm (a v b x y : V) : tri a v b x y = tri a v b y x := by
  unfold tri
  congr 1
  apply propext
  tauto

theorem tri_even {a v b : V} (hav : a ≠ v) (hvb : v ≠ b) (hab : a ≠ b) (x : V) :
    ∑ y, tri a v b x y = 0 := by
  classical
  have two (s t : V) (hst : s ≠ t) : ∑ y, (if y = s ∨ y = t then (1 : Bit) else 0) = 0 := by
    have e (y : V) : (if y = s ∨ y = t then (1 : Bit) else 0) =
        (if y = s then 1 else 0) + (if y = t then 1 else 0) := by
      by_cases h1 : y = s
      · subst h1; simp [hst]
      · simp [h1]
    simp only [e, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
    decide
  by_cases h1 : x = a
  · subst h1
    rw [← two v b hvb]
    refine sum_congr rfl fun y _ => ?_
    unfold tri
    congr 1
    apply propext
    constructor
    · rintro (h | h | h | h | h | h) <;> simp_all
    · rintro (h | h) <;> simp_all
  by_cases h2 : x = v
  · subst h2
    rw [← two a b hab]
    refine sum_congr rfl fun y _ => ?_
    unfold tri
    congr 1
    apply propext
    constructor
    · rintro (h | h | h | h | h | h) <;> simp_all
    · rintro (h | h) <;> simp_all
  by_cases h3 : x = b
  · subst h3
    rw [← two v a hav.symm]
    refine sum_congr rfl fun y _ => ?_
    unfold tri
    congr 1
    apply propext
    constructor
    · rintro (h | h | h | h | h | h) <;> simp_all
    · rintro (h | h) <;> simp_all
  · refine sum_eq_zero fun y _ => ?_
    unfold tri
    rw [if_neg]
    rintro (h | h | h | h | h | h) <;> simp_all

open Classical in
omit [Fintype V] in
theorem tri_split {a v b : V} (nav : a ≠ v) (nvb : v ≠ b) (hab : a ≠ b) (x u : V) :
    ((if (x = a ∧ u = v) ∨ (x = v ∧ u = b) ∨ (x = b ∧ u = a) then (1 : Bit) else 0) +
      (if (u = a ∧ x = v) ∨ (u = v ∧ x = b) ∨ (u = b ∧ x = a) then 1 else 0)) = tri a v b x u := by
  have ex : ¬ (((x = a ∧ u = v) ∨ (x = v ∧ u = b) ∨ (x = b ∧ u = a)) ∧
      ((u = a ∧ x = v) ∨ (u = v ∧ x = b) ∨ (u = b ∧ x = a))) := by
    rintro ⟨h3 | h3 | h3, h4 | h4 | h4⟩
    · exact nav (h3.1.symm.trans h4.2)
    · exact hab (h3.1.symm.trans h4.2)
    · exact nvb (h3.2.symm.trans h4.1)
    · exact hab (h4.1.symm.trans h3.2)
    · exact nvb (h3.1.symm.trans h4.2)
    · exact nav (h4.2.symm.trans h3.1)
    · exact nvb (h4.2.symm.trans h3.1)
    · exact nav (h3.2.symm.trans h4.1)
    · exact hab (h4.2.symm.trans h3.1)
  have sum_or : ∀ (P Q : Prop) [Decidable P] [Decidable Q] [Decidable (P ∨ Q)], ¬ (P ∧ Q) →
      (if P then (1 : Bit) else 0) + (if Q then 1 else 0) = if P ∨ Q then 1 else 0 := by
    intro P Q _ _ _ h
    by_cases h3 : P
    · have h4 : ¬ Q := fun h5 => h ⟨h3, h5⟩
      simp [h3, h4]
    · simp [h3]
  rw [sum_or _ _ ex]
  unfold tri
  congr 1
  apply propext
  constructor
  · rintro ((⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩) | (⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩))
    · exact Or.inl ⟨h, k⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h, k⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, k⟩))))
    · exact Or.inr (Or.inl ⟨k, h⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, h⟩))))
  · rintro (⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩)
    · exact Or.inl (Or.inl ⟨h, k⟩)
    · exact Or.inr (Or.inl ⟨k, h⟩)
    · exact Or.inl (Or.inr (Or.inl ⟨h, k⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨k, h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨k, h⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨h, k⟩))

set_option maxHeartbeats 1000000 in
theorem exists_insert (T : PMap V) {a v b : V} (hav : T.adj a v) (hb : T.nx v a = b) (hab : a ≠ b)
    (hn : ¬ T.adj a b) :
    ∃ T' : PMap V, ∀ x y, T'.adj x y ↔ T.adj x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  classical
  have hva : T.adj v a := T.symm hav
  have hvb : T.adj v b := hb ▸ T.nx_adj hva
  have hbv := T.symm hvb
  have nav : a ≠ v := T.irr hav
  have nvb : v ≠ b := T.irr hvb
  have hn' : ¬ T.adj b a := fun h => hn (T.symm h)
  have ea1 : T.insNx a v b a b = v := by simp [insNx]
  have ea2 : ∀ x, x ≠ b → T.nx a x = v → T.insNx a v b a x = b := fun x h1 h2 => by simp [insNx, h1, h2]
  have ea3 : ∀ x, x ≠ b → T.nx a x ≠ v → T.insNx a v b a x = T.nx a x := fun x h1 h2 => by
    simp [insNx, h1, h2]
  have eb1 : T.insNx a v b b a = T.nx b v := by simp [insNx, hab.symm]
  have eb2 : T.insNx a v b b v = a := by simp [insNx, hab.symm, nav.symm]
  have eb3 : ∀ x, x ≠ a → x ≠ v → T.insNx a v b b x = T.nx b x := fun x h1 h2 => by
    simp [insNx, hab.symm, h1, h2]
  have eo : ∀ u x, u ≠ a → u ≠ b → T.insNx a v b u x = T.nx u x := fun u x h1 h2 => by simp [insNx, h1, h2]
  let adj' : V → V → Prop := fun x y => T.adj x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  have olda : ∀ x, adj' a x → x ≠ b → T.adj a x := by
    rintro x (h | ⟨_, h⟩ | ⟨h, _⟩) hx
    · exact h
    · exact (hx h).elim
    · exact (hab h).elim
  have oldb : ∀ x, adj' b x → x ≠ a → T.adj b x := by
    rintro x (h | ⟨h, _⟩ | ⟨_, h⟩) hx
    · exact h
    · exact (hab h.symm).elim
    · exact (hx h).elim
  have oldo : ∀ u x, adj' u x → u ≠ a → u ≠ b → T.adj u x := by
    rintro u x (h | ⟨h, _⟩ | ⟨h, _⟩) h1 h2
    · exact h
    · exact (h1 h).elim
    · exact (h2 h).elim
  have nxadj : ∀ {u x}, adj' u x → adj' u (T.insNx a v b u x) := by
    intro u x h
    by_cases hu : u = a
    · subst hu
      by_cases hx : x = b
      · subst hx; rw [ea1]; exact Or.inl hav
      · by_cases hv : T.nx u x = v
        · rw [ea2 x hx hv]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · rw [ea3 x hx hv]; exact Or.inl (T.nx_adj (olda x h hx))
    by_cases hu2 : u = b
    · subst hu2
      by_cases hx : x = a
      · subst hx; rw [eb1]; exact Or.inl (T.nx_adj hbv)
      · by_cases hv : x = v
        · subst hv; rw [eb2]; exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · rw [eb3 x hx hv]; exact Or.inl (T.nx_adj (oldb x h hx))
    · rw [eo u x hu hu2]; exact Or.inl (T.nx_adj (oldo u x h hu hu2))
  have nxinj : ∀ {u x y}, adj' u x → adj' u y → T.insNx a v b u x = T.insNx a v b u y → x = y := by
    intro u x y hx hy e
    by_cases hu : u = a
    · subst hu
      have key : ∀ z, adj' u z → z ≠ b → T.insNx u v b u z ≠ v := by
        intro z hz h1 h2
        by_cases hv : T.nx u z = v
        · rw [ea2 z h1 hv] at h2; exact nvb h2.symm
        · rw [ea3 z h1 hv] at h2; exact hv h2
      by_cases h1 : x = b
      · by_cases h2 : y = b
        · rw [h1, h2]
        · subst h1; rw [ea1] at e; exact (key y hy h2 e.symm).elim
      · by_cases h2 : y = b
        · subst h2; rw [ea1] at e; exact (key x hx h1 e).elim
        · have ax := olda x hx h1
          have ay := olda y hy h2
          by_cases h3 : T.nx u x = v
          · by_cases h4 : T.nx u y = v
            · exact T.nx_inj ax ay (h3.trans h4.symm)
            · rw [ea2 x h1 h3, ea3 y h2 h4] at e
              exact (hn (e ▸ T.nx_adj ay)).elim
          · by_cases h4 : T.nx u y = v
            · rw [ea3 x h1 h3, ea2 y h2 h4] at e
              exact (hn (e ▸ T.nx_adj ax)).elim
            · rw [ea3 x h1 h3, ea3 y h2 h4] at e
              exact T.nx_inj ax ay e
    by_cases hu2 : u = b
    · subst hu2
      have kv : ∀ z, adj' u z → z ≠ a → z ≠ v → T.insNx a v u u z ≠ a := by
        intro z hz h1 h2 h3
        rw [eb3 z h1 h2] at h3
        exact hn' (h3 ▸ T.nx_adj (oldb z hz h1))
      have ka : ∀ z, adj' u z → z ≠ a → z ≠ v → T.insNx a v u u z ≠ T.nx u v := by
        intro z hz h1 h2 h3
        rw [eb3 z h1 h2] at h3
        exact h2 (T.nx_inj (oldb z hz h1) hbv h3)
      have kn : T.nx u v ≠ a := fun h => hn' (h ▸ T.nx_adj hbv)
      by_cases h1 : x = a
      · by_cases h2 : y = a
        · rw [h1, h2]
        · by_cases h3 : y = v
          · rw [h1, h3, eb1, eb2] at e; exact (kn e).elim
          · rw [h1, eb1] at e; exact (ka y hy h2 h3 e.symm).elim
      · by_cases h2 : y = a
        · by_cases h3 : x = v
          · rw [h2, h3, eb1, eb2] at e; exact (kn e.symm).elim
          · rw [h2, eb1] at e; exact (ka x hx h1 h3 e).elim
        · by_cases h3 : x = v
          · by_cases h4 : y = v
            · rw [h3, h4]
            · rw [h3, eb2] at e; exact (kv y hy h2 h4 e.symm).elim
          · by_cases h4 : y = v
            · rw [h4, eb2] at e; exact (kv x hx h1 h3 e).elim
            · rw [eb3 x h1 h3, eb3 y h2 h4] at e
              exact T.nx_inj (oldb x hx h1) (oldb y hy h2) e
    · rw [eo u x hu hu2, eo u y hu hu2] at e
      exact T.nx_inj (oldo u x hx hu hu2) (oldo u y hy hu hu2) e
  have cyc' : ∀ (u : V) (s : V → Prop), (∃ x, s x ∧ adj' u x) →
      (∀ x, s x → adj' u x → s (T.insNx a v b u x)) → ∀ x, adj' u x → s x := by
    intro u s ⟨x0, hx0, ax0⟩ cl
    by_cases hu : u = a
    · subst hu
      have hb' : s b → s v := fun h => by
        have := cl b h (Or.inr (Or.inl ⟨rfl, rfl⟩)); rwa [ea1] at this
      have cl' : ∀ x, s x → T.adj u x → s (T.nx u x) := by
        intro x hx ax
        have nxb : x ≠ b := fun h => hn (h ▸ ax)
        have := cl x hx (Or.inl ax)
        by_cases hv : T.nx u x = v
        · rw [ea2 x nxb hv] at this; rw [hv]; exact hb' this
        · rwa [ea3 x nxb hv] at this
      have start : ∃ x, s x ∧ T.adj u x := by
        by_cases h : x0 = b
        · exact ⟨v, hb' (h ▸ hx0), hav⟩
        · exact ⟨x0, hx0, olda x0 ax0 h⟩
      have all := T.cyc u s start cl'
      intro x hx
      by_cases h : x = b
      · obtain ⟨y, ay, ey⟩ := T.exists_pred hav
        have nyb : y ≠ b := fun h => hn (h ▸ ay)
        have := cl y (all y ay) (Or.inl ay)
        rw [ea2 y nyb ey] at this
        rwa [h]
      · exact all x (olda x hx h)
    by_cases hu2 : u = b
    · subst hu2
      have ha' : s a → s (T.nx u v) := fun h => by
        have := cl a h (Or.inr (Or.inr ⟨rfl, rfl⟩)); rwa [eb1] at this
      have cl' : ∀ x, s x → T.adj u x → s (T.nx u x) := by
        intro x hx ax
        have nxa : x ≠ a := fun h => hn' (h ▸ ax)
        have := cl x hx (Or.inl ax)
        by_cases hv : x = v
        · subst hv; rw [eb2] at this; exact ha' this
        · rwa [eb3 x nxa hv] at this
      have start : ∃ x, s x ∧ T.adj u x := by
        by_cases h : x0 = a
        · exact ⟨_, ha' (h ▸ hx0), T.nx_adj hbv⟩
        · exact ⟨x0, hx0, oldb x0 ax0 h⟩
      have all := T.cyc u s start cl'
      intro x hx
      by_cases h : x = a
      · have := cl v (all v hbv) (Or.inl hbv)
        rw [eb2] at this
        rwa [h]
      · exact all x (oldb x hx h)
    · intro x hx
      refine T.cyc u s ⟨x0, hx0, oldo u x0 ax0 hu hu2⟩ (fun y hy ay => ?_) x (oldo u x hx hu hu2)
      have := cl y hy (Or.inl ay)
      rwa [eo u y hu hu2] at this
  have pot' : ∀ z : V → V → Bit, (∀ x y, z x y = z y x) → (∀ x y, ¬ adj' x y → z x y = 0) →
      (∀ u, ∑ x, z u x = 0) → ∃ p : V → V → Bit,
        (∀ x u, adj' x u → p u (T.insNx a v b u x) = p x u) ∧ (∀ x u, adj' x u → p x u + p u x = z x u) := by
    intro z zs zn ze
    let β := z a b
    let w : V → V → Bit := fun x y => z x y + β * tri a v b x y
    have wab : w a b = 0 := by
      have t : tri a v b a b = 1 := by unfold tri; rw [if_pos]; tauto
      show z a b + β * tri a v b a b = 0
      rw [t, mul_one]; exact bit_twice _
    have ws : ∀ x y, w x y = w y x := fun x y => by
      show z x y + β * tri a v b x y = z y x + β * tri a v b y x
      rw [zs x y, tri_symm a v b x y]
    have wn : ∀ x y, ¬ T.adj x y → w x y = 0 := by
      intro x y h
      by_cases h1 : x = a ∧ y = b
      · rw [h1.1, h1.2]; exact wab
      by_cases h2 : x = b ∧ y = a
      · rw [h2.1, h2.2, ws]; exact wab
      · have t : tri a v b x y = 0 := by
          unfold tri
          rw [if_neg]
          rintro (⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | h3 | h3)
          · exact h (h3 ▸ h4 ▸ hav)
          · exact h (h3 ▸ h4 ▸ hva)
          · exact h (h3 ▸ h4 ▸ hvb)
          · exact h (h3 ▸ h4 ▸ hbv)
          · exact h1 h3
          · exact h2 h3
        show z x y + β * tri a v b x y = 0
        rw [t, mul_zero, add_zero]
        exact zn x y (by rintro (h3 | h3 | h3); exacts [h h3, h1 h3, h2 h3])
    have we : ∀ u, ∑ x, w u x = 0 := by
      intro u
      show ∑ x, (z u x + β * tri a v b u x) = 0
      rw [sum_add_distrib, ← mul_sum, ze, tri_even nav nvb hab, mul_zero, add_zero]
    obtain ⟨p, hp1, hp2⟩ := T.pot w ws wn we
    let q : V → V → Bit := fun x y => if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then p a v else p x y
    let d : V → V → Bit := fun x y => if (x = a ∧ y = v) ∨ (x = v ∧ y = b) ∨ (x = b ∧ y = a) then 1 else 0
    have pvb : p v b = p a v := by rw [← hp1 a v hav, hb]
    have q0 : ∀ x y, ¬ (x = a ∧ y = b) → ¬ (x = b ∧ y = a) → q x y = p x y := fun x y h1 h2 => by
      show (if _ then _ else _) = _
      rw [if_neg (by tauto)]
    have qab : q a b = p a v := by show (if _ then _ else _) = _; rw [if_pos (by tauto)]
    have qba : q b a = p a v := by show (if _ then _ else _) = _; rw [if_pos (by tauto)]
    have d0 : ∀ x y, ¬ (x = a ∧ y = v) → ¬ (x = v ∧ y = b) → ¬ (x = b ∧ y = a) → d x y = 0 := fun x y h1 h2 h3 => by
      show (if _ then _ else _) = _
      rw [if_neg (by tauto)]
    have dav : d a v = 1 := by show (if _ then _ else _) = _; rw [if_pos (by tauto)]
    have dvb : d v b = 1 := by show (if _ then _ else _) = _; rw [if_pos (by tauto)]
    have dba : d b a = 1 := by show (if _ then _ else _) = _; rw [if_pos (by tauto)]
    refine ⟨fun x y => q x y + β * d x y, ?_, ?_⟩
    · intro x u hx
      show q u (T.insNx a v b u x) + β * d u (T.insNx a v b u x) = q x u + β * d x u
      by_cases hu : u = a
      · subst hu
        by_cases h1 : x = b
        · subst h1
          rw [ea1, dav, dba, qba, q0 u v (fun h => nvb h.2) (fun h => hab h.1)]
        · have ax : T.adj x u := by
            rcases hx with h | ⟨_, h⟩ | ⟨h, _⟩
            · exact h
            · exact (hab h).elim
            · exact (h1 h).elim
          have dxu : d x u = 0 := d0 x u (fun h => T.irr ax h.1) (fun h => hab h.2) (fun h => h1 h.1)
          have qxu : q x u = p x u := q0 x u (fun h => hab h.2) (fun h => h1 h.1)
          have e := hp1 x u ax
          by_cases h2 : T.nx u x = v
          · rw [ea2 x h1 h2, qab, d0 u b (fun h => nvb h.2.symm) (fun h => nav h.1) (fun h => hab h.1), dxu, qxu, ← e, h2]
          · have h3 : T.nx u x ≠ b := fun h => hn (h ▸ T.nx_adj (T.symm ax))
            rw [ea3 x h1 h2, q0 u _ (fun h => h3 h.2) (fun h => hab h.1), d0 u _ (fun h => h2 h.2) (fun h => nav h.1)
              (fun h => hab h.1), dxu, qxu, e]
      by_cases hu2 : u = b
      · subst hu2
        by_cases h1 : x = a
        · subst h1
          have h3 : T.nx u v ≠ x := fun h => hn' (h ▸ T.nx_adj hbv)
          rw [eb1, qab, q0 u _ (fun h => hab h.1.symm) (fun h => h3 h.2), d0 u _ (fun h => hab h.1.symm)
            (fun h => nvb h.1.symm) (fun h => h3 h.2), d0 x u (fun h => nvb h.2.symm) (fun h => nav h.1) (fun h => hab h.1),
            hp1 v u hvb, pvb]
        · have ax : T.adj x u := by
            rcases hx with h | ⟨h, _⟩ | ⟨_, h⟩
            · exact h
            · exact (h1 h).elim
            · exact (hab h.symm).elim
          by_cases h2 : x = v
          · subst h2
            rw [eb2, qba, dba, q0 x u (fun h => nav h.1.symm) (fun h => nvb h.1), dvb, pvb]
          · have h3 : T.nx u x ≠ a := fun h => hn' (h ▸ T.nx_adj (T.symm ax))
            rw [eb3 x h1 h2, q0 u _ (fun h => hab h.1.symm) (fun h => h3 h.2), d0 u _ (fun h => hab h.1.symm)
              (fun h => nvb h.1.symm) (fun h => h3 h.2), q0 x u (fun h => h1 h.1) (fun h => hab h.2.symm),
              d0 x u (fun h => h1 h.1) (fun h => h2 h.1) (fun h => hab h.2.symm), hp1 x u ax]
      · have ax : T.adj x u := by
          rcases hx with h | ⟨_, h⟩ | ⟨_, h⟩
          · exact h
          · exact (hu2 h).elim
          · exact (hu h).elim
        rw [eo u x hu hu2, q0 u _ (fun h => hu h.1) (fun h => hu2 h.1), q0 x u (fun h => hu2 h.2) (fun h => hu h.2),
          hp1 x u ax]
        congr 1
        by_cases hv : u = v
        · subst hv
          by_cases h1 : x = a
          · subst h1; rw [hb, dvb, dav]
          · have h2 : T.nx u x ≠ b := fun h => h1 (T.nx_inj (T.symm ax) hva (h.trans hb.symm))
            rw [d0 u _ (fun h => nav h.1.symm) (fun h => h2 h.2) (fun h => nvb h.1),
              d0 x u (fun h => h1 h.1) (fun h => nvb h.2) (fun h => nav h.2.symm)]
        · rw [d0 u _ (fun h => hu h.1) (fun h => hv h.1) (fun h => hu2 h.1),
            d0 x u (fun h => hv h.2) (fun h => hu2 h.2) (fun h => hu h.2)]
    · intro x u hx
      show q x u + β * d x u + (q u x + β * d u x) = z x u
      have zab : z a b = β := rfl
      by_cases h1 : x = a ∧ u = b
      · obtain ⟨rfl, rfl⟩ := h1
        rw [qab, qba, dba, d0 x u (fun h => nvb h.2.symm) (fun h => nav h.1) (fun h => hab h.1), zab, mul_zero, add_zero,
          mul_one, ← add_assoc, bit_twice, zero_add]
      by_cases h2 : x = b ∧ u = a
      · obtain ⟨rfl, rfl⟩ := h2
        rw [qab, qba, dba, d0 u x (fun h => nvb h.2.symm) (fun h => nav h.1) (fun h => hab h.1), zs, zab, mul_zero, add_zero,
          mul_one, add_right_comm, bit_twice, zero_add]
      have ax : T.adj x u := by
        rcases hx with h | h | h
        · exact h
        · exact (h1 h).elim
        · exact (h2 h).elim
      rw [q0 x u h1 h2, q0 u x (fun h => h2 ⟨h.2, h.1⟩) (fun h => h1 ⟨h.2, h.1⟩)]
      have e : p x u + p u x = z x u + β * tri a v b x u := hp2 x u ax
      have t : d x u + d u x = tri a v b x u := by
        exact tri_split nav nvb hab x u
      calc p x u + β * d x u + (p u x + β * d u x) = (p x u + p u x) + β * (d x u + d u x) := by ring
        _ = z x u + β * tri a v b x u + β * tri a v b x u := by rw [e, t]
        _ = z x u := by rw [add_assoc, bit_twice, add_zero]
  refine ⟨{ adj := adj', symm := ?_, irr := ?_, nx := T.insNx a v b, nx_adj := nxadj, nx_inj := nxinj, cyc := cyc',
            pot := pot' }, fun _ _ => Iff.rfl⟩
  · rintro x y (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl (T.symm h)
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
  · rintro x y (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact T.irr h
    · rw [h1, h2]; exact hab
    · rw [h1, h2]; exact hab.symm

end PMap
end CAP.Plane
