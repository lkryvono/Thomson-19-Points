module

public import CAP.Census.Part

/-!
# The census: all parts together

`Step a b G` moves from the path `a` to the path `b`: a triangulation that reaches `a` ends in one of the final paths of the lists
`G`, or it reaches `b`. Steps are composed. `Complete` is the result of a census: every triangulation with a chosen start is
one of the final paths.
-/

@[expose] public section

namespace CAP.Census

open CAP CAP.Lanes

/-- The triangulation ends in one of the final paths. A pair of `G` is a list of numbers and the number of its lanes. -/
def Listed (ω β : ℕ) {V : Type} [Fintype V] (T : Tri V) (N δ m : ℕ) (r : ℕ → V) (G : List (List ℕ × ℕ)) : Prop :=
  ∃ p ∈ G, ∃ k, k < p.2 ∧ Ended ω β T N δ m r p.1 k

def Step (ω β N δ m : ℕ) (G : List (List ℕ × ℕ)) (a : List ℕ) (b : Option (List ℕ)) : Prop :=
  ∀ (V : Type) [Fintype V] (T : Tri V) (r : ℕ → V), Flagged T N δ r → Reach (rules ω N δ) (rootSt N δ) (Real ω T N δ r) m (pathOf ω β a 0) →
    Listed ω β T N δ m r G ∨ ∃ b', b = some b' ∧ Reach (rules ω N δ) (rootSt N δ) (Real ω T N δ r) m (pathOf ω β b' 0)

/-- The result of a census. -/
def Complete (ω β N δ m : ℕ) (G : List (List ℕ × ℕ)) : Prop :=
  ∀ (V : Type) [Fintype V] (T : Tri V) (r : ℕ → V), Flagged T N δ r → Listed ω β T N δ m r G

theorem Step.trans {ω β N δ m : ℕ} {G : List (List ℕ × ℕ)} {a b : List ℕ} {c : Option (List ℕ)} (h : Step ω β N δ m G a (some b)) (h' : Step ω β N δ m G b c) :
    Step ω β N δ m G a c := by
  intro V _ T r hf hr
  rcases h V T r hf hr with h1 | ⟨b', e, h1⟩
  · exact Or.inl h1
  · cases e; exact h' V T r hf h1

theorem Part.step {ω β N δ m off K : ℕ} [Wd ω β] {G : List (List ℕ × ℕ)} {a : List ℕ} {b : Option (List ℕ)} {F : List ℕ} {n : ℕ} (hG : (F, n) ∈ G)
    (hn : off + K ≤ n) (h : Part ω β N δ m a b (shift ω off F) K) : Step ω β N δ m G a b := by
  intro V _ T r hf hr
  rcases h V T r hf hr with ⟨k, hk, h1⟩ | h1
  · exact Or.inl ⟨(F, n), hG, k + off, by show k + off < n; omega, ended_shift h1⟩
  · exact Or.inr h1

theorem Step.complete {ω β N δ m : ℕ} {G : List (List ℕ × ℕ)} {a : List ℕ} (h : Step ω β N δ m G a none)
    (h0 : ∀ (V : Type) [Fintype V] (T : Tri V) (r : ℕ → V), Flagged T N δ r → Reach (rules ω N δ) (rootSt N δ) (Real ω T N δ r) m (pathOf ω β a 0)) :
    Complete ω β N δ m G := by
  intro V _ T r hf
  rcases h V T r hf (h0 V T r hf) with h1 | ⟨b', e, _⟩
  · exact h1
  · cases e

end CAP.Census
