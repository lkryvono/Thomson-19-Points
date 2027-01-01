module

public import CAP.Census.Tri
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card

/-!
# The states of the census

A state describes a part of a triangulation with labelled vertices: `q i j` says that the triangle on the left of the
directed edge `ij` is known, `u i` that the label `i` is used, `g k i` that at least `k` neighbours of `i` are known, and
`sl` is the number by which the sum of the degrees may still grow above its least value. `tr i j k` says that `ijk` is one
of the known triangles; the checker does not store it, since the path to a state lists them. A step takes a directed edge `xy` whose
reverse has a known triangle and names the third vertex `c` of the triangle on its left (`upd`). `adm` is the filter
for `c`. The theorem `step` says that the third vertex in a triangulation always passes the filter.
-/

@[expose] public section

namespace CAP.Census

open Finset

structure St where
  q : ℕ → ℕ → Prop
  u : ℕ → Prop
  g : ℕ → ℕ → Prop
  sl : ℕ
  tr : ℕ → ℕ → ℕ → Prop

namespace St

def nbr (S : St) (i j : ℕ) : Prop := S.q i j ∨ S.q j i

/-- Every known edge at `i` has known triangles on both sides. -/
def shut (S : St) (m i : ℕ) : Prop := ∀ j, j < m → (S.q i j ↔ S.q j i)

/-- The four units by which the choice `c` can raise the sum of the degrees above its least value. -/
def un1 (S : St) (δ x c : ℕ) : Prop := ¬ S.nbr x c ∧ S.g δ x
def un3 (S : St) (δ x y c : ℕ) : Prop := (¬ S.nbr x c ∨ ¬ S.nbr y c) ∧ S.g δ c
def un4 (S : St) (δ x y c : ℕ) : Prop := (¬ S.nbr x c ∧ ¬ S.nbr y c) ∧ S.g (δ - 1) c

/-- At least `k + 1` of four statements hold. -/
def geq (a b c d : Prop) : ℕ → Prop
  | 0 => (a ∨ b) ∨ (c ∨ d)
  | 1 => ((a ∧ b) ∨ (c ∧ d)) ∨ ((a ∨ b) ∧ (c ∨ d))
  | 2 => ((a ∧ b) ∧ (c ∨ d)) ∨ ((a ∨ b) ∧ (c ∧ d))
  | _ => (a ∧ b) ∧ (c ∧ d)

def ge (S : St) (δ x y c k : ℕ) : Prop := geq (S.un1 δ x c) (S.un1 δ y c) (S.un3 δ x y c) (S.un4 δ x y c) k

/-- The filter for the third vertex of the triangle on the left of `xy`. -/
def adm (m N δ : ℕ) (S : St) (f : ℕ × ℕ) (c : ℕ) : Prop :=
  ((S.u c ∧ c ≠ f.1 ∧ c ≠ f.2 ∧ ¬ S.q f.2 c ∧ ¬ S.q c f.1 ∧ ∃ j, j < m ∧ ¬ (S.q c j ↔ S.q j c)) ∨
    (¬ S.u c ∧ (c = 0 ∨ S.u (c - 1)) ∧ c < N)) ∧ ∀ k, k < 4 → S.ge δ f.1 f.2 c k → k < S.sl

open Classical in
/-- The number of units. -/
noncomputable def inc (S : St) (δ x y c : ℕ) : ℕ :=
  (if S.un1 δ x c then 1 else 0) + (if S.un1 δ y c then 1 else 0) + (if S.un3 δ x y c then 1 else 0) +
    if S.un4 δ x y c then 1 else 0

open Classical in
noncomputable def upd (δ : ℕ) (S : St) (f : ℕ × ℕ) (c : ℕ) : St where
  q i j := S.q i j ∨ (i = f.1 ∧ j = f.2) ∨ (i = f.2 ∧ j = c) ∨ (i = c ∧ j = f.1)
  u i := S.u i ∨ i = c
  g k i := S.g k i ∨ ((i = f.1 ∧ ¬ S.nbr f.1 c) ∨ (i = f.2 ∧ ¬ S.nbr f.2 c) ∨ (i = c ∧ (¬ S.nbr f.1 c ∨ ¬ S.nbr f.2 c))) ∧
    S.g (k - 1) i ∨ (i = c ∧ ¬ S.nbr f.1 c ∧ ¬ S.nbr f.2 c) ∧ S.g (k - 2) i
  sl := S.sl - S.inc δ f.1 f.2 c
  tr i j k := S.tr i j k ∨ (i = f.1 ∧ j = f.2 ∧ k = c) ∨ (i = f.2 ∧ j = c ∧ k = f.1) ∨ (i = c ∧ j = f.1 ∧ k = f.2)

open Classical in
noncomputable def dg (S : St) (m i : ℕ) : ℕ := ((range m).filter fun j => S.nbr i j).card

/-- The state describes a part of the triangulation `T` with the labelling `p`, and its counters are correct. -/
structure Holds {V : Type} (T : Tri V) (m N δ : ℕ) (p : ℕ → V) (S : St) : Prop where
  inj : ∀ i j, S.u i → S.u j → p i = p j → i = j
  edge : ∀ i j, S.q i j → S.u i ∧ S.u j ∧ T.adj (p i) (p j) ∧ ∃ k, S.u k ∧ S.tr i j k ∧ S.q j k ∧ S.q k i
  trk : ∀ i j k, S.tr i j k → S.q i j ∧ S.u k ∧ T.ap (p i) (p j) = p k
  tri : ∀ i, S.u i → ∃ j, S.q i j
  bd : ∀ i, S.u i → i < N
  init : ∀ i, S.u (i + 1) → S.u i
  cnt : ∀ k i, k ≤ δ → i < m → (S.g k i ↔ k ≤ S.dg m i)
  slack : S.sl + (∑ i ∈ range m, (S.dg m i - δ)) + δ * N + 12 = 6 * N

variable {V : Type} {T : Tri V} {m N δ : ℕ} {p : ℕ → V} {S : St}

theorem Holds.lt (h : Holds T m N δ p S) {i j : ℕ} (hq : S.nbr i j) : S.u i ∧ S.u j ∧ T.adj (p i) (p j) := by
  rcases hq with hq | hq
  · obtain ⟨h1, h2, h3, _⟩ := h.edge i j hq; exact ⟨h1, h2, h3⟩
  · obtain ⟨h1, h2, h3, _⟩ := h.edge j i hq; exact ⟨h2, h1, T.symm h3⟩

/-- All neighbours of a shut label are labelled. -/
theorem Holds.shut_nbr (h : Holds T m N δ p S) (hm : N ≤ m) {i : ℕ} (hi : S.u i) (hs : S.shut m i) {a : V}
    (ha : T.adj (p i) a) : ∃ j, S.u j ∧ p j = a ∧ S.q i j ∧ S.q j i := by
  have key := T.star (p i) (fun a => ∃ j, S.u j ∧ p j = a ∧ S.q i j) ?_ ?_ a ha
  · obtain ⟨j, h1, h2, h3⟩ := key
    exact ⟨j, h1, h2, h3, (hs j ((h.bd j h1).trans_le hm)).mp h3⟩
  · obtain ⟨j, hj⟩ := h.tri i hi
    obtain ⟨_, h2, h3, _⟩ := h.edge i j hj
    exact ⟨p j, ⟨j, h2, rfl, hj⟩, h3⟩
  · rintro b ⟨j, h1, rfl, h3⟩ _
    have h4 := (hs j ((h.bd j h1).trans_le hm)).mp h3
    obtain ⟨_, _, _, k, k1, k2, k3, _⟩ := h.edge j i h4
    exact ⟨k, k1, (h.trk _ _ _ k2).2.2.symm, k3⟩

/-- The known neighbours of a label are neighbours in the triangulation. -/
theorem dg_le [Fintype V] (h1 : ∀ i j, S.u i → S.u j → p i = p j → i = j)
    (h2 : ∀ i j, S.nbr i j → S.u i ∧ S.u j ∧ T.adj (p i) (p j)) (i : ℕ) : S.dg m i ≤ T.deg (p i) := by
  classical
  refine card_le_card_of_injOn p (fun j hj => ?_) (fun j hj k hk e => ?_)
  · have := (h2 i j (mem_filter.mp hj).2).2.2
    simpa using this
  · exact h1 j k (h2 i j (mem_filter.mp hj).2).2.1 (h2 i k (mem_filter.mp hk).2).2.1 e

theorem dg_zero (h2 : ∀ i j, S.nbr i j → S.u i ∧ S.u j ∧ T.adj (p i) (p j)) (i : ℕ) (hi : ¬ S.u i) : S.dg m i = 0 := by
  classical
  refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun j _ hj => hi (h2 i j hj).1)

/-- The excess of the degrees is bounded by Euler's inequality. -/
theorem excess [Fintype V] (hV : Fintype.card V = N) (hd : ∀ v, δ ≤ T.deg v)
    (hs : (∑ v, T.deg v) + 12 ≤ 6 * N) (h1 : ∀ i j, S.u i → S.u j → p i = p j → i = j)
    (h2 : ∀ i j, S.nbr i j → S.u i ∧ S.u j ∧ T.adj (p i) (p j)) :
    (∑ i ∈ range m, (S.dg m i - δ)) + δ * N + 12 ≤ 6 * N := by
  classical
  have e1 : ∑ i ∈ range m, (S.dg m i - δ) = ∑ i ∈ (range m).filter S.u, (S.dg m i - δ) := by
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · rw [dg_zero h2 i h, Nat.zero_sub]
  have e2 : ∑ i ∈ (range m).filter S.u, (S.dg m i - δ) ≤ ∑ v, (T.deg v - δ) := by
    calc _ ≤ ∑ i ∈ (range m).filter S.u, (T.deg (p i) - δ) :=
          sum_le_sum fun i _ => Nat.sub_le_sub_right (dg_le h1 h2 i) δ
      _ = ∑ v ∈ ((range m).filter S.u).image p, (T.deg v - δ) := by
          rw [sum_image]
          intro i hi j hj e
          exact h1 i j (mem_filter.mp hi).2 (mem_filter.mp hj).2 e
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  have e3 : ∑ v, (T.deg v - δ) + δ * N = ∑ v, T.deg v := by
    have : δ * N = ∑ _v : V, δ := by rw [sum_const, card_univ, hV, smul_eq_mul, mul_comm]
    rw [this, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => Nat.sub_add_cancel (hd v)
  omega

theorem Holds.congr (h : Holds T m N δ p S) {p' : ℕ → V} (hp : ∀ i, S.u i → p' i = p i) : Holds T m N δ p' S where
  inj i j hi hj e := h.inj i j hi hj (by rwa [hp i hi, hp j hj] at e)
  edge i j hq := by
    obtain ⟨h1, h2, h3, k, k1, k2, k3⟩ := h.edge i j hq
    rw [hp i h1, hp j h2]
    exact ⟨h1, h2, h3, k, k1, k2, k3⟩
  trk i j k hq := by
    obtain ⟨h1, h2, h3⟩ := h.trk i j k hq
    obtain ⟨h4, h5, _⟩ := h.edge i j h1
    exact ⟨h1, h2, by rw [hp i h4, hp j h5, hp k h2, h3]⟩
  tri := h.tri
  bd := h.bd
  init := h.init
  cnt := h.cnt
  slack := h.slack

end St
end CAP.Census
