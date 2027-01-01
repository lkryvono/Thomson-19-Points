module

public import CAP.Census.Flag

/-!
# The ends of the paths: the arguments
-/

@[expose] public section

namespace CAP.Census

open Finset

variable {ω : ℕ} {V : Type} [Fintype V] {T : Tri V} {N δ : ℕ} {p r : ℕ → V} {S : St}

namespace St.Holds

variable (h : St.Holds T ω N δ p S)

include h

open Classical in
theorem nbrs (hN : N ≤ ω) {i : ℕ} (hi : S.u i) (hs : S.shut ω i) :
    univ.filter (T.adj (p i)) = ((range ω).filter fun j => S.q i j).image p := by
  ext a
  simp only [mem_filter, mem_univ, true_and, mem_image, mem_range]
  constructor
  · intro ha
    obtain ⟨j, h1, h2, h3, _⟩ := h.shut_nbr hN hi hs ha
    exact ⟨j, ⟨(h.bd j h1).trans_le hN, h3⟩, h2⟩
  · rintro ⟨j, ⟨_, h1⟩, rfl⟩
    exact (h.edge i j h1).2.2.1

omit [Fintype V] in
open Classical in
theorem inj_nbrs (i : ℕ) : Set.InjOn p ((range ω).filter fun j => S.q i j : Finset ℕ) := by
  intro a ha b hb e
  exact h.inj a b (h.edge i a (mem_filter.mp ha).2).2.1 (h.edge i b (mem_filter.mp hb).2).2.1 e

open Classical in
theorem deg_shut (hN : N ≤ ω) {i : ℕ} (hi : S.u i) (hs : S.shut ω i) : T.deg (p i) = S.dg ω i := by
  have e1 : T.deg (p i) = (univ.filter (T.adj (p i))).card := by unfold Tri.deg; congr!
  have e2 : S.dg ω i = ((range ω).filter fun j => S.nbr i j).card := by unfold St.dg; congr!
  rw [e1, h.nbrs hN hi hs, card_image_of_injOn (h.inj_nbrs i), e2]
  congr 1
  ext j
  simp only [mem_filter, mem_range]
  exact and_congr_right fun hj => ⟨Or.inl, fun h' => h'.elim id (hs j hj).mpr⟩

open Classical in
theorem around_shut (hN : N ≤ ω) {i : ℕ} (hi : S.u i) (hs : S.shut ω i) (hn : ∀ j, j < ω → S.q i j → S.shut ω j) :
    T.around (p i) = ∑ j ∈ (range ω).filter (fun j => S.q i j), S.dg ω j := by
  have e1 : T.around (p i) = ∑ a ∈ univ.filter (T.adj (p i)), T.deg a := by unfold Tri.around; congr!
  rw [e1, h.nbrs hN hi hs, sum_image (h.inj_nbrs i)]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨h1, h2⟩ := mem_filter.mp hj
  exact h.deg_shut hN (h.edge i j h2).2.1 (hn j (mem_range.mp h1) h2)

omit [Fintype V] in
/-- If every used label is shut, then all vertices are labelled. -/
theorem all_used (hN : N ≤ ω) (hs : ∀ i, S.u i → S.shut ω i) (h0 : ∃ i, S.u i) (a : V) : ∃ i, S.u i ∧ p i = a := by
  obtain ⟨i, hi⟩ := h0
  refine T.conn (fun a => ∃ i, S.u i ∧ p i = a) ⟨p i, i, hi, rfl⟩ ?_ a
  rintro b c ⟨j, hj, rfl⟩ hbc
  obtain ⟨k, h1, h2, _⟩ := h.shut_nbr hN hj (hs j hj) hbc
  exact ⟨k, h1, h2⟩

theorem used_all (hN : N ≤ ω) (hc : Fintype.card V = N) (hs : ∀ i, S.u i → S.shut ω i) (h0 : ∃ i, S.u i) :
    ∀ i, S.u i ↔ i < N := by
  classical
  have h1 : univ = ((range N).filter S.u).image p := by
    ext a
    simp only [mem_univ, mem_image, mem_filter, mem_range, true_iff]
    obtain ⟨i, h1, h2⟩ := h.all_used hN hs h0 a
    exact ⟨i, ⟨h.bd i h1, h1⟩, h2⟩
  have h2 : N ≤ ((range N).filter S.u).card := by
    calc N = (univ : Finset V).card := by rw [card_univ, hc]
      _ ≤ _ := by rw [h1]; exact card_image_le
  have h3 : (range N).filter S.u = range N := eq_of_subset_of_card_le (filter_subset _ _) (by rw [card_range]; exact h2)
  intro i
  refine ⟨h.bd i, fun hi => ?_⟩
  have : i ∈ (range N).filter S.u := by rw [h3]; exact mem_range.mpr hi
  exact (mem_filter.mp this).2

end St.Holds

/-- The state is realized by a labelling that begins with the chosen labels. -/
def Real (ω : ℕ) (T : Tri V) (N δ : ℕ) (r : ℕ → V) (S : St) : Prop := ∃ p, St.Holds T ω N δ p S ∧ ∀ i, i ≤ δ → S.u i ∧ p i = r i

section Dead

variable (hf : Flagged T N δ r) (hN : N ≤ ω) (h : Real ω T N δ r S)

include hf hN h

/-- A shut label of small degree. -/
theorem small_false {i : ℕ} (hi : i < ω) (hu : S.u i) (hs : S.shut ω i) (hg : ¬ S.g δ i) : False := by
  obtain ⟨p, h, _⟩ := h
  have h1 := h.cnt δ i le_rfl hi
  have h2 := hf.deg (p i)
  rw [h.deg_shut hN hu hs] at h2
  exact hg (h1.mpr h2)

/-- The surface is closed, but labels are missing. -/
theorem early_false (hs : ∀ i, i < ω → S.u i → S.shut ω i) {i : ℕ} (hi : ¬ (S.u i ↔ i < N)) : False := by
  obtain ⟨p, h, h0⟩ := h
  exact hi (h.used_all hN hf.card (fun i hu => hs i ((h.bd i hu).trans_le hN) hu) ⟨0, (h0 0 (Nat.zero_le _)).1⟩ i)

theorem least_false {v w : ℕ} (hv : S.u v) (sv : S.shut ω v) (hw : S.u w) (sw : S.shut ω w) (dv : S.dg ω v ≤ δ) (hq : S.q v w)
    (h1 : 1 ≤ δ) (hd : S.dg ω w < S.dg ω 1) : False := by
  obtain ⟨p, h, h0⟩ := h
  have e1 := h.deg_shut hN hv sv
  have e2 := h.deg_shut hN hw sw
  have e3 := hf.deg (p v)
  have e4 := hf.least (p v) (p w) (by omega) (h.edge v w hq).2.2.1
  have e5 : S.dg ω 1 ≤ T.deg (p 1) := St.dg_le h.inj (fun i j hij => h.lt hij) 1
  rw [(h0 1 h1).2] at e5
  omega

open Classical in
theorem sums_false {v w : ℕ} (hv : S.u v) (sv : S.shut ω v) (hw : S.u w) (sw : S.shut ω w) (dv : S.dg ω v ≤ δ) (hq : S.q v w)
    (h1 : 1 ≤ δ) (hd : S.dg ω w ≤ S.dg ω 1) (hn : ∀ j, j < ω → S.q v j → S.shut ω j)
    (hs : ∑ j ∈ (range ω).filter (fun j => S.q v j), S.dg ω j < ∑ k ∈ range δ, S.dg ω (k + 1)) : False := by
  obtain ⟨p, h, h0⟩ := h
  have e1 := h.deg_shut hN hv sv
  have e2 := h.deg_shut hN hw sw
  have e3 := hf.deg (p v)
  have low : ∀ i, i ≤ δ → S.dg ω i ≤ T.deg (r i) := fun i hi => by
    rw [← (h0 i hi).2]; exact St.dg_le h.inj (fun i j hij => h.lt hij) i
  have e5 := low 1 h1
  have e6 := hf.sums (p v) (p w) (by omega) (h.edge v w hq).2.2.1 (by omega)
  rw [h.around_shut hN hv sv hn] at e6
  have e7 : ∑ k ∈ range δ, S.dg ω (k + 1) ≤ ∑ k ∈ range δ, T.deg (r (k + 1)) :=
    sum_le_sum fun k hk => low (k + 1) (by have := mem_range.mp hk; omega)
  omega

theorem wgt_false (hs : ∀ i, 1 ≤ i → i ≤ δ → S.shut ω i) {s : ℕ} {up : Bool} (h1 : s < δ) (hd : S.dg ω (1 + s) ≤ S.dg ω 1)
    (hw : wnum δ (S.dg ω) s up < wnum δ (S.dg ω) 0 true) : False := by
  obtain ⟨p, h, h0⟩ := h
  have e : ∀ i, 1 ≤ i → i ≤ δ → S.dg ω i = T.deg (r i) := fun i h1 h2 => by
    rw [← (h0 i h2).2, h.deg_shut hN (h0 i h2).1 (hs i h1 h2)]
  have key : ∀ s up, wnum δ (S.dg ω) s up = wnum δ (fun i => T.deg (r i)) s up := fun s up =>
    wnum_congr fun k _ => e _ (by omega) (by have := Nat.mod_lt (cond up (s + (k + 1)) (s + δ - (k + 1))) (show 0 < δ by omega); omega)
  rw [key, key] at hw
  rw [e _ (by omega) (by omega), e 1 le_rfl (by omega)] at hd
  exact absurd (hf.wgt s up h1 hd) (not_le.mpr hw)

end Dead

end CAP.Census
