module

public import CAP.Plane.Delete
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

/-!
# Every map without cut vertices extends to a balanced triangulation

A map with a largest number of edges among the extensions of a given map without cut vertices is a triangulation
(`triangulated_of_max`): otherwise a chord could be inserted into a face. Among these triangulations take one with
the least sum of the squares of the degrees. Then no edge outside of the given map can be exchanged for the other
diagonal of its two triangles to the benefit of this sum (`exists_balanced`).
-/

@[expose] public section

namespace CAP.Plane

open Finset

namespace PMap

variable {V : Type} [Fintype V]

/-- The graph is connected after the deletion of any vertex. -/
def TwoConn (T : PMap V) : Prop := ∀ u x y : V, x ≠ u → y ≠ u →
  Relation.ReflTransGen (fun s t => T.adj s t ∧ s ≠ u ∧ t ≠ u) x y

/-- Every face is a triangle. -/
def Triangulated (T : PMap V) : Prop := ∀ a v, T.adj a v → T.nx (T.nx v a) v = a ∧ T.nx a (T.nx v a) = v

theorem TwoConn.mono {T T' : PMap V} (h : TwoConn T) (e : ∀ x y, T.adj x y → T'.adj x y) : TwoConn T' := by
  intro u x y hx hy
  have h' := h u x y hx hy
  clear hx hy
  induction h' with
  | refl => exact .refl
  | tail _ hst ih => exact ih.tail ⟨e _ _ hst.1, hst.2⟩

open Classical in
/-- The weight of a single edge. -/
noncomputable def ed (a b x y : V) : Bit := if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then 1 else 0

omit [Fintype V] in
theorem ed_symm (a b x y : V) : ed a b x y = ed a b y x := by
  unfold ed; congr 1; apply propext; tauto

open Classical in
theorem ed_sum {a b : V} (hab : a ≠ b) (x : V) :
    ∑ y, ed a b x y = (if x = a then 1 else 0) + (if x = b then 1 else 0) := by
  by_cases h1 : x = a
  · subst h1
    rw [if_pos rfl, if_neg hab, add_zero]
    have : ∀ y, ed x b x y = if y = b then 1 else 0 := fun y => by
      unfold ed; congr 1; apply propext; constructor
      · rintro (h | h); exacts [h.2, (hab h.1).elim]
      · exact fun h => Or.inl ⟨rfl, h⟩
    simp only [this, sum_ite_eq', mem_univ, if_true]
  by_cases h2 : x = b
  · subst h2
    rw [if_neg h1, if_pos rfl, zero_add]
    have : ∀ y, ed a x x y = if y = a then 1 else 0 := fun y => by
      unfold ed; congr 1; apply propext; constructor
      · rintro (h | h); exacts [(h1 h.1).elim, h.2]
      · exact fun h => Or.inr ⟨rfl, h⟩
    simp only [this, sum_ite_eq', mem_univ, if_true]
  · rw [if_neg h1, if_neg h2, add_zero]
    refine sum_eq_zero fun y _ => ?_
    unfold ed; rw [if_neg]; rintro (h | h); exacts [h1 h.1, h2 h.1]

open Classical in
/-- A path that avoids `u` gives a weighting with two odd vertices. -/
theorem path_flow (T : PMap V) {u x y : V}
    (h : Relation.ReflTransGen (fun s t => T.adj s t ∧ s ≠ u ∧ t ≠ u) x y) :
    ∃ z : V → V → Bit, (∀ a b, z a b = z b a) ∧ (∀ a b, ¬ T.adj a b → z a b = 0) ∧ (∀ b, z u b = 0) ∧
      ∀ v, ∑ b, z v b = (if v = x then 1 else 0) + (if v = y then 1 else 0) := by
  induction h with
  | refl => exact ⟨fun _ _ => 0, fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun v => by simp [bit_twice]⟩
  | @tail s t _ hst ih =>
    obtain ⟨z, z1, z2, z3, z4⟩ := ih
    refine ⟨fun a b => z a b + ed s t a b, fun a b => by show z a b + ed s t a b = z b a + ed s t b a; rw [z1, ed_symm], ?_, ?_, ?_⟩
    · intro a b hab
      show z a b + ed s t a b = 0
      rw [z2 a b hab, zero_add]
      unfold ed; rw [if_neg]
      rintro (h | h)
      · exact hab (h.1 ▸ h.2 ▸ hst.1)
      · exact hab (h.1 ▸ h.2 ▸ T.symm hst.1)
    · intro b
      show z u b + ed s t u b = 0
      rw [z3, zero_add]
      unfold ed; rw [if_neg]
      rintro (h | h)
      · exact hst.2.1 h.1.symm
      · exact hst.2.2 h.1.symm
    · intro v
      show ∑ b, (z v b + ed s t v b) = _
      rw [sum_add_distrib, z4, ed_sum (T.irr hst.1)]
      rw [show ∀ a b c : Bit, a + b + (b + c) = a + c from fun a b c => by
        rw [add_assoc, ← add_assoc b b c, bit_twice, zero_add]]

/-- A face of a map without cut vertices does not return to a vertex after three steps. -/
theorem no_return (T : PMap V) (hc : T.TwoConn) {a v : V} (hav : T.adj a v) (h1 : T.nx (T.nx v a) v = a) :
    T.nx a (T.nx v a) = v := by
  classical
  by_contra hne
  have hva := T.symm hav
  have hvb := T.nx_adj hva
  have hbv := T.symm hvb
  have hba : T.adj (T.nx v a) a := by have := T.nx_adj hbv; rwa [h1] at this
  have hab := T.symm hba
  have haw := T.nx_adj hab
  generalize hw : T.nx a (T.nx v a) = w at hne haw
  obtain ⟨y, y1, y2, y3, y4⟩ := T.path_flow (hc a v w (T.irr hva) (T.irr (T.symm haw)))
  let z : V → V → Bit := fun s t => y s t + ed a v s t + ed a w s t
  have z1 : ∀ s t, z s t = z t s := fun s t => by show _ + _ + _ = _ + _ + _; rw [y1, ed_symm a v, ed_symm a w]
  have z2 : ∀ s t, ¬ T.adj s t → z s t = 0 := fun s t h => by
    show y s t + ed a v s t + ed a w s t = 0
    rw [y2 s t h]
    unfold ed
    rw [if_neg, if_neg, add_zero, add_zero]
    · rintro (h' | h')
      · exact h (h'.1 ▸ h'.2 ▸ haw)
      · exact h (h'.1 ▸ h'.2 ▸ T.symm haw)
    · rintro (h' | h')
      · exact h (h'.1 ▸ h'.2 ▸ hav)
      · exact h (h'.1 ▸ h'.2 ▸ hva)
  have z3 : ∀ s, ∑ t, z s t = 0 := fun s => by
    show ∑ t, (y s t + ed a v s t + ed a w s t) = 0
    rw [sum_add_distrib, sum_add_distrib, y4, ed_sum (T.irr hav), ed_sum (T.irr haw)]
    generalize (if s = v then (1 : Bit) else 0) = α
    generalize (if s = w then (1 : Bit) else 0) = β
    generalize (if s = a then (1 : Bit) else 0) = γ
    calc α + β + (γ + α) + (γ + β) = (α + α) + (β + β) + (γ + γ) := by ring
      _ = 0 := by simp only [bit_twice, add_zero]
  have zav : z a v = 1 := by
    show y a v + ed a v a v + ed a w a v = 1
    rw [y3, show ed a v a v = 1 by simp [ed], show ed a w a v = 0 by
      unfold ed; rw [if_neg]; rintro (h | h); exacts [hne h.2.symm, T.irr hva h.2], zero_add, add_zero]
  have za0 : ∀ s, s ≠ v → s ≠ w → z a s = 0 := fun s hs hs' => by
    show y a s + ed a v a s + ed a w a s = 0
    rw [y3]
    unfold ed
    rw [if_neg, if_neg, add_zero, add_zero]
    · rintro (h | h); exacts [hs' h.2, T.irr haw h.1]
    · rintro (h | h); exacts [hs h.2, T.irr hav h.1]
  obtain ⟨p, p1, p2⟩ := T.pot z z1 z2 z3
  have e : p a v = p a w := by rw [← p1 a v hav, ← p1 v _ hvb, h1, ← p1 _ a hba, hw]
  have all := T.cyc a (fun s => p a s = p a v + 1) ⟨T.nx a v, by
      rw [p1 v a hva, bit_eq_of_add (p2 a v hav), zav], T.nx_adj hav⟩ (by
    intro s hs as
    have n1 : s ≠ v := fun h => by rw [h] at hs; exact bit_ne_succ _ hs
    have n2 : s ≠ w := fun h => by rw [h, e] at hs; exact bit_ne_succ _ hs
    rw [p1 s a (T.symm as), bit_eq_of_add (p2 a s as), za0 s n1 n2, add_zero, hs])
  exact bit_ne_succ _ (all v hav)

/-- Two crossing chords of a face cannot both be edges. -/
theorem no_cross (T : PMap V) {a v : V} (hav : T.adj a v) (hba : T.nx v a ≠ a) (hcv : T.nx (T.nx v a) v ≠ v)
    (hca : T.nx (T.nx v a) v ≠ a) (hab : T.adj a (T.nx v a)) (hvc : T.adj v (T.nx (T.nx v a) v)) : False := by
  classical
  have hva := T.symm hav
  have hvb := T.nx_adj hva
  have hbv := T.symm hvb
  have hbc := T.nx_adj hbv
  generalize hb : T.nx v a = b at *
  generalize hc : T.nx b v = c at *
  have nav := T.irr hav
  have nvb := T.irr hvb
  have ncb : c ≠ b := T.irr (T.symm hbc)
  obtain ⟨p, p1, p2⟩ := T.pot (tri a v b) (tri_symm a v b) (fun x y h => by
    unfold tri; rw [if_neg]
    rintro (h' | h' | h' | h' | h' | h')
    · exact h (h'.1 ▸ h'.2 ▸ hav)
    · exact h (h'.1 ▸ h'.2 ▸ hva)
    · exact h (h'.1 ▸ h'.2 ▸ hvb)
    · exact h (h'.1 ▸ h'.2 ▸ hbv)
    · exact h (h'.1 ▸ h'.2 ▸ hab)
    · exact h (h'.1 ▸ h'.2 ▸ T.symm hab)) (tri_even nav nvb hba.symm)
  have pvb : p v b = p a v := by rw [← p1 a v hav, hb]
  have pbc : p b c = p a v := by rw [← pvb, ← p1 v b hvb, hc]
  have tc : ∀ x, tri a v b x c = 0 := fun x => by
    unfold tri; rw [if_neg]
    rintro (h' | h' | h' | h' | h' | h')
    exacts [hcv h'.2, hca h'.2, ncb h'.2, hcv h'.2, ncb h'.2, hca h'.2]
  have rev : ∀ {x y}, T.adj x y → tri a v b x y = 0 → p y x = p x y := fun {x y} h h0 => by
    have := p2 x y h; rw [h0] at this; have := bit_eq_of_add this; rwa [add_zero] at this
  have pcv : p c v = p a v := by
    rw [T.around (fun x hx => p1 x c hx) (fun x hx => p2 x c hx) (fun x _ => tc x) (T.symm hvc) (T.symm hbc),
      rev hbc (tc b), pbc]
  have pvc : p v c = p a v := by rw [← pcv]; exact (rev hvc (tc v)).symm
  have tvb : tri a v b v b = 1 := by unfold tri; rw [if_pos]; tauto
  have all := T.cyc v (fun s => p v s = p a v + 1 ∨ s = b) ⟨b, Or.inr rfl, hvb⟩ (by
    intro s hs as
    by_cases h1 : s = b
    · subst h1
      left; rw [p1 s v hbv, bit_eq_of_add (p2 v s hvb), pvb, tvb]
    have hs' := hs.resolve_right h1
    by_cases h2 : s = a
    · right; rw [h2, hb]
    · left
      have t0 : tri a v b v s = 0 := by
        unfold tri; rw [if_neg]
        rintro (h' | h' | h' | h' | h' | h')
        exacts [nav h'.1.symm, h2 h'.2, h1 h'.2, nvb h'.1, nav h'.1.symm, nvb h'.1]
      rw [p1 s v (T.symm as), rev as t0, hs']) c hvc
  rcases all with h | h
  · rw [pvc] at h; exact bit_ne_succ _ h
  · exact ncb h


open Classical in
/-- The degree of a vertex. -/
noncomputable def deg (T : PMap V) (v : V) : ℕ := (univ.filter fun y => T.adj v y).card

/-- Twice the number of edges. -/
noncomputable def size (T : PMap V) : ℕ := ∑ v, T.deg v

theorem deg_le (T : PMap V) (v : V) : T.deg v ≤ Fintype.card V := by
  classical
  exact (card_filter_le _ _).trans (by rw [card_univ])

theorem size_lt {T T' : PMap V} (e : ∀ x y, T.adj x y → T'.adj x y) {a b : V} (h : ¬ T.adj a b) (h' : T'.adj a b) :
    T.size < T'.size := by
  classical
  refine sum_lt_sum (fun v _ => card_le_card fun y hy => ?_) ⟨a, mem_univ a, card_lt_card ⟨fun y hy => ?_, ?_⟩⟩
  · simp only [mem_filter, mem_univ, true_and] at hy ⊢; exact e _ _ hy
  · simp only [mem_filter, mem_univ, true_and] at hy ⊢; exact e _ _ hy
  · intro hs
    have : b ∈ univ.filter fun y => T.adj a y := hs (by simpa using h')
    simp only [mem_filter, mem_univ, true_and] at this
    exact h this

/-- In a map without cut vertices on at least three points every vertex has two neighbours. -/
theorem nx_ne (T : PMap V) (hc : T.TwoConn) (h3 : 3 ≤ Fintype.card V) {u x : V} (h : T.adj u x) : T.nx u x ≠ x := by
  classical
  intro e
  have all := T.cyc u (fun s => s = x) ⟨x, rfl, h⟩ (by rintro s rfl _; exact e)
  obtain ⟨w, hw⟩ : ∃ w, w ∉ ({u, x} : Finset V) := by
    by_contra hh
    push Not at hh
    have : (univ : Finset V) ⊆ {u, x} := fun w _ => hh w
    have := card_le_card this
    rw [card_univ] at this
    exact absurd (this.trans (card_insert_le _ _)) (by simp; omega)
  simp only [mem_insert, mem_singleton, not_or] at hw
  have path := hc x u w (T.irr h) hw.2
  rcases Relation.ReflTransGen.cases_head path with h1 | ⟨t, ht, _⟩
  · exact hw.1 h1.symm
  · exact ht.2.2 (all t ht.1)

/-- A largest extension is a triangulation. -/
theorem triangulated_of_max (T : PMap V) (hc : T.TwoConn) (h3 : 3 ≤ Fintype.card V)
    (hmax : ∀ T' : PMap V, (∀ x y, T.adj x y → T'.adj x y) → T'.size ≤ T.size) : T.Triangulated := by
  intro a v hav
  have hva := T.symm hav
  have hvb := T.nx_adj hva
  have hbv := T.symm hvb
  have n1 := T.nx_ne hc h3 hva
  have n2 := T.nx_ne hc h3 hbv
  have chord : ∀ {a v : V}, T.adj a v → T.nx v a ≠ a → T.adj a (T.nx v a) := by
    intro a v h hn
    by_contra hn'
    obtain ⟨T', hT⟩ := T.exists_insert h rfl hn.symm hn'
    exact absurd (hmax T' fun x y h => (hT x y).mpr (Or.inl h))
      (not_le.mpr (size_lt (fun x y h => (hT x y).mpr (Or.inl h)) hn' ((hT _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
  by_cases h : T.nx (T.nx v a) v = a
  · exact ⟨h, T.no_return hc hav h⟩
  · exact (T.no_cross hav n1 n2 h (chord hav n1) (chord hvb n2)).elim

omit [Fintype V] in
theorem exists_least {α : Type} (P : α → Prop) (f : α → ℕ) (h : ∃ a, P a) : ∃ a, P a ∧ ∀ b, P b → f a ≤ f b := by
  classical
  have h' : ∃ n, ∃ a, P a ∧ f a = n := h.imp' f fun a ha => ⟨a, ha, rfl⟩
  obtain ⟨a, ha, hf⟩ := Nat.find_spec h'
  exact ⟨a, ha, fun b hb => hf.symm ▸ Nat.find_min' h' ⟨b, hb, rfl⟩⟩

/-- `T'` arises from `T` by the exchange of the edge `pq` for the edge `rs`. -/
theorem deg_flip {T T' : PMap V} {p q r s : V} (hpq : T.adj p q) (hrs : ¬ T.adj r s) (nrs : r ≠ s)
    (hT : ∀ x y, T'.adj x y ↔ (T.adj x y ∧ ¬ (x = p ∧ y = q) ∧ ¬ (x = q ∧ y = p)) ∨ (x = r ∧ y = s) ∨ (x = s ∧ y = r))
    (d : p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s) :
    T'.deg p + 1 = T.deg p ∧ T'.deg q + 1 = T.deg q ∧ T'.deg r = T.deg r + 1 ∧ T'.deg s = T.deg s + 1 ∧
      ∀ x, x ≠ p → x ≠ q → x ≠ r → x ≠ s → T'.deg x = T.deg x := by
  classical
  obtain ⟨d1, d2, d3, d4, d5⟩ := d
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have e : (univ.filter fun y => T'.adj p y) = (univ.filter fun y => T.adj p y).erase q := by
      ext y; simp only [mem_filter, mem_univ, true_and, mem_erase, hT]; simp [d1, d2, d3, and_comm]
    unfold deg
    rw [e, card_erase_add_one]; simpa using hpq
  · have e : (univ.filter fun y => T'.adj q y) = (univ.filter fun y => T.adj q y).erase p := by
      ext y; simp only [mem_filter, mem_univ, true_and, mem_erase, hT]; simp [d1.symm, d4, d5, and_comm]
    unfold deg
    rw [e, card_erase_add_one]; simpa using T.symm hpq
  · have e : (univ.filter fun y => T'.adj r y) = insert s (univ.filter fun y => T.adj r y) := by
      ext y; simp only [mem_filter, mem_univ, true_and, mem_insert, hT]; simp [d2.symm, d4.symm, nrs, or_comm]
    unfold deg
    rw [e, card_insert_of_notMem]; simpa using hrs
  · have e : (univ.filter fun y => T'.adj s y) = insert r (univ.filter fun y => T.adj s y) := by
      ext y; simp only [mem_filter, mem_univ, true_and, mem_insert, hT]; simp [d3.symm, d5.symm, nrs.symm, or_comm]
    unfold deg
    rw [e, card_insert_of_notMem]; simpa using fun h => hrs (T.symm h)
  · intro x h1 h2 h3 h4
    unfold deg
    congr 1
    ext y; simp only [mem_filter, mem_univ, true_and, hT]; simp [h1, h2, h3, h4]

/-- The sum of a function of the degrees after an exchange of diagonals. -/
theorem sum_flip (f g : V → ℕ) {p q r s : V} (d : p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s)
    (hp : g p + 1 = f p) (hq : g q + 1 = f q) (hr : g r = f r + 1) (hs : g s = f s + 1)
    (ho : ∀ x, x ≠ p → x ≠ q → x ≠ r → x ≠ s → g x = f x) :
    (∑ x, g x = ∑ x, f x) ∧
      (∑ x, f x ^ 2 ≤ ∑ x, g x ^ 2 → f p + f q ≤ f r + f s + 2) := by
  classical
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := d
  have key (h : ℕ → ℤ) : (∑ x, h (g x)) - ∑ x, h (f x) =
      (h (g p) - h (f p)) + (h (g q) - h (f q)) + (h (g r) - h (f r)) + (h (g s) - h (f s)) := by
    rw [← sum_sub_distrib]
    have e : ∀ x, h (g x) - h (f x) = (if x = p then h (g p) - h (f p) else 0) + (if x = q then h (g q) - h (f q) else 0) +
        (if x = r then h (g r) - h (f r) else 0) + (if x = s then h (g s) - h (f s) else 0) := by
      intro x
      by_cases h1 : x = p
      · subst h1; rw [if_pos rfl, if_neg d1, if_neg d2, if_neg d3]; ring
      by_cases h2 : x = q
      · subst h2; rw [if_neg h1, if_pos rfl, if_neg d4, if_neg d5]; ring
      by_cases h3 : x = r
      · subst h3; rw [if_neg h1, if_neg h2, if_pos rfl, if_neg d6]; ring
      by_cases h4 : x = s
      · subst h4; rw [if_neg h1, if_neg h2, if_neg h3, if_pos rfl]; ring
      · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, ho x h1 h2 h3 h4]; ring
    rw [sum_congr rfl fun x _ => e x]
    simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true]
  constructor
  · have := key (fun n => (n : ℤ))
    have : (∑ x, (g x : ℤ)) = ∑ x, (f x : ℤ) := by
      rw [← hp, ← hq, hr, hs] at this; push_cast at this; linarith
    exact_mod_cast this
  · intro hle
    have := key (fun n => (n : ℤ) ^ 2)
    have hle' : (∑ x, (f x : ℤ) ^ 2) ≤ ∑ x, (g x : ℤ) ^ 2 := by exact_mod_cast hle
    rw [← hp, ← hq, hr, hs] at this
    push_cast at this
    have : (0 : ℤ) ≤ 2 * (f r + f s) + 2 - (2 * (g p + g q) + 2) := by nlinarith
    omega

/-- **Every map without cut vertices extends to a balanced triangulation.** -/
theorem exists_balanced (M : PMap V) (hc : M.TwoConn) (h3 : 3 ≤ Fintype.card V) :
    ∃ T : PMap V, (∀ x y, M.adj x y → T.adj x y) ∧ T.TwoConn ∧ T.Triangulated ∧
      ∀ p q, T.adj p q → ¬ M.adj p q → T.nx p q ≠ T.nx q p → ¬ T.adj (T.nx p q) (T.nx q p) →
        T.deg p + T.deg q ≤ T.deg (T.nx p q) + T.deg (T.nx q p) + 2 := by
  classical
  let Ext : PMap V → Prop := fun T => ∀ x y, M.adj x y → T.adj x y
  let B := Fintype.card V * Fintype.card V
  have hB : ∀ T : PMap V, T.size ≤ B := fun T => by
    unfold size
    calc ∑ v, T.deg v ≤ ∑ _v : V, Fintype.card V := sum_le_sum fun v _ => T.deg_le v
      _ = B := by rw [sum_const, card_univ, smul_eq_mul]
  obtain ⟨T0, e0, m0⟩ := exists_least Ext (fun T => B - T.size) ⟨M, fun _ _ h => h⟩
  let Top : PMap V → Prop := fun T => Ext T ∧ T.size = T0.size
  have top_max : ∀ T : PMap V, Top T → ∀ T' : PMap V, (∀ x y, T.adj x y → T'.adj x y) → T'.size ≤ T.size := by
    rintro T ⟨h1, h2⟩ T' h'
    have := m0 T' fun x y h => h' _ _ (h1 _ _ h)
    have := hB T0; have := hB T'
    omega
  obtain ⟨T, hT, mT⟩ := exists_least Top (fun T => ∑ v, T.deg v ^ 2) ⟨T0, e0, rfl⟩
  have cT := hc.mono hT.1
  have tT := T.triangulated_of_max cT h3 (top_max T hT)
  refine ⟨T, hT.1, cT, tT, fun p q hpq hM hrs hadj => ?_⟩
  have hqp := T.symm hpq
  obtain ⟨a1, a2⟩ := tT q p hqp
  obtain ⟨b1, b2⟩ := tT p q hpq
  have npr : T.adj p (T.nx p q) := T.nx_adj hpq
  have nqs : T.adj q (T.nx q p) := T.nx_adj hqp
  have nqr : T.adj (T.nx p q) q := by have := T.nx_adj (T.symm npr); rwa [a1] at this
  have nps : T.adj (T.nx q p) p := by have := T.nx_adj (T.symm nqs); rwa [b1] at this
  obtain ⟨D, hD, hDn⟩ := T.exists_delete hpq (T.nx_ne cT h3 hpq) (T.nx_ne cT h3 hqp)
  have hsp : D.adj (T.nx q p) p := (hD _ _).mpr ⟨nps, fun h => T.irr nps h.1, fun h => T.irr nqs h.1.symm⟩
  have hn : D.nx p (T.nx q p) = T.nx p q := hDn _ b2
  obtain ⟨T', hT'⟩ := D.exists_insert hsp hn hrs.symm fun h => hadj (T.symm ((hD _ _).mp h).1)
  have iff : ∀ x y, T'.adj x y ↔ (T.adj x y ∧ ¬ (x = p ∧ y = q) ∧ ¬ (x = q ∧ y = p)) ∨
      (x = T.nx p q ∧ y = T.nx q p) ∨ (x = T.nx q p ∧ y = T.nx p q) := fun x y => by
    rw [hT', hD]; tauto
  have dist : p ≠ q ∧ p ≠ T.nx p q ∧ p ≠ T.nx q p ∧ q ≠ T.nx p q ∧ q ≠ T.nx q p :=
    ⟨T.irr hpq, T.irr npr, (T.irr nps).symm, (T.irr nqr).symm, T.irr nqs⟩
  obtain ⟨f1, f2, f3, f4, f5⟩ := deg_flip hpq hadj hrs iff dist
  obtain ⟨g1, g2⟩ := sum_flip T.deg T'.deg ⟨dist.1, dist.2.1, dist.2.2.1, dist.2.2.2.1, dist.2.2.2.2, hrs⟩ f1 f2 f3 f4 f5
  refine g2 (mT T' ⟨fun x y h => (iff x y).mpr (Or.inl ⟨hT.1 _ _ h, ?_, ?_⟩), ?_⟩)
  · rintro ⟨rfl, rfl⟩; exact hM h
  · rintro ⟨rfl, rfl⟩; exact hM (M.symm h)
  · rw [← hT.2]; exact g1

end PMap
end CAP.Plane
