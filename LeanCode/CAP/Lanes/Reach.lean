module

public import Mathlib.Order.Basic
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Data.Nat.Init
public import Mathlib.Tactic.Common

/-!
# Completeness of a search from local tests on neighbouring paths

The leaves of a search tree are listed in the order of a depth-first search, and every leaf carries its whole path. A step of a path
has a focus `foc d` and a choice `cho d`; the flag `act d` says that the path has a step at the depth `d`. The state is
recomputed along the path. The tests compare a path only with the next one: up to the depth of the first difference the
two paths agree; there the choice increases, and no admissible choice lies strictly between; below it the first path has
taken last choices and the second one first choices.

`Reach` says that the object under consideration follows the path `a` to its end, or that it follows `a` up to some depth
and leaves it there with a larger choice. The theorem `Reach.next` moves this statement from a path to the next one.
Consecutive parts of a long list of paths can therefore be checked in separate declarations.
-/

@[expose] public section

namespace CAP.Lanes

/-- The rules of a search: the next state, and the admissible choices. -/
structure Rules (σ φ : Type) where
  upd : σ → φ → ℕ → σ
  adm : σ → φ → ℕ → Prop

structure Path (φ : Type) where
  act : ℕ → Prop
  foc : ℕ → φ
  cho : ℕ → ℕ

variable {σ φ : Type} (R : Rules σ φ) (root : σ) (Real : σ → Prop) (D : ℕ)

open Classical in
/-- The state before the step at the depth `d`. -/
noncomputable def Rules.st (a : Path φ) : ℕ → σ
  | 0 => root
  | d + 1 => if a.act d then R.upd (Rules.st a d) (a.foc d) (a.cho d) else Rules.st a d

variable {R root Real D}

theorem Rules.st_zero (a : Path φ) : R.st root a 0 = root := rfl

theorem Rules.st_act {a : Path φ} {d : ℕ} (h : a.act d) :
    R.st root a (d + 1) = R.upd (R.st root a d) (a.foc d) (a.cho d) := by simp [Rules.st, h]

theorem Rules.st_idle {a : Path φ} {d : ℕ} (h : ¬ a.act d) : R.st root a (d + 1) = R.st root a d := by simp [Rules.st, h]

variable (R root Real D)

/-- The object realizes all states of the path up to the depth `d`. -/
def Follows (a : Path φ) (d : ℕ) : Prop := ∀ e, e ≤ d → Real (R.st root a e)

/-- The object follows the path to its end, or it leaves it with a larger choice. -/
def Reach (a : Path φ) : Prop := ∃ d, d ≤ D ∧ Follows R root Real a d ∧ (d = D ∨
  d < D ∧ a.act d ∧ ∃ i, a.cho d < i ∧ R.adm (R.st root a d) (a.foc d) i ∧ Real (R.upd (R.st root a d) (a.foc d) i))

/-- Every state of the path at which it has a step has a realized admissible choice. -/
def Steps (a : Path φ) : Prop := ∀ d, d < D → a.act d → Real (R.st root a d) →
  ∃ i, R.adm (R.st root a d) (a.foc d) i ∧ Real (R.upd (R.st root a d) (a.foc d) i)

/-- The tests for two consecutive paths. `v d` says that the paths differ before the depth `d`. -/
structure Next (a b : Path φ) (v : ℕ → Prop) : Prop where
  zero : ¬ v 0
  mono : ∀ d, d < D → v d → v (d + 1)
  same : ∀ d, d < D → ¬ v (d + 1) → (a.act d ↔ b.act d) ∧ (a.act d → a.foc d = b.foc d ∧ a.cho d = b.cho d)
  mid : ∀ d, d < D → ¬ v d → v (d + 1) → a.act d ∧ b.act d ∧ a.foc d = b.foc d ∧ a.cho d < b.cho d ∧
    ∀ i, a.cho d < i → i < b.cho d → ¬ R.adm (R.st root a d) (a.foc d) i
  high : ∀ d, d < D → v d → a.act d → ∀ i, a.cho d < i → ¬ R.adm (R.st root a d) (a.foc d) i
  low : ∀ d, d < D → v d → b.act d → ∀ i, i < b.cho d → ¬ R.adm (R.st root b d) (b.foc d) i

variable {R root Real D}

/-- From a depth on, below which the path has only first choices, the object follows the path or leaves it above. -/
theorem descend {b : Path φ} (hs : Steps R root Real D b) : ∀ m d, d + m = D → Follows R root Real b d →
    (∀ e, d ≤ e → e < D → b.act e → ∀ i, i < b.cho e → ¬ R.adm (R.st root b e) (b.foc e) i) → Reach R root Real D b := by
  intro m
  induction m with
  | zero => intro d hd h _; exact ⟨d, by omega, h, Or.inl (by omega)⟩
  | succ m ih =>
    intro d hd h low
    have hd' : d < D := by omega
    by_cases ha : b.act d
    · obtain ⟨i, i1, i2⟩ := hs d hd' ha (h d le_rfl)
      rcases lt_trichotomy i (b.cho d) with hi | hi | hi
      · exact absurd i1 (low d le_rfl hd' ha i hi)
      · refine ih (d + 1) (by omega) (fun e he => ?_) fun e he => low e (by omega)
        rcases Nat.lt_or_ge e (d + 1) with h1 | h1
        · exact h e (by omega)
        · rw [show e = d + 1 by omega, Rules.st_act ha, ← hi]; exact i2
      · exact ⟨d, hd'.le, h, Or.inr ⟨hd', ha, i, hi, i1, i2⟩⟩
    · refine ih (d + 1) (by omega) (fun e he => ?_) fun e he => low e (by omega)
      rcases Nat.lt_or_ge e (d + 1) with h1 | h1
      · exact h e (by omega)
      · rw [show e = d + 1 by omega, Rules.st_idle ha]; exact h d le_rfl

theorem Reach.first {a : Path φ} (hs : Steps R root Real D a) (hr : Real root)
    (low : ∀ d, d < D → a.act d → ∀ i, i < a.cho d → ¬ R.adm (R.st root a d) (a.foc d) i) : Reach R root Real D a :=
  descend hs D 0 (by omega) (fun e he => by rw [show e = 0 by omega]; exact hr) fun e _ he => low e he

theorem Reach.last {a : Path φ} (h : Reach R root Real D a)
    (high : ∀ d, d < D → a.act d → ∀ i, a.cho d < i → ¬ R.adm (R.st root a d) (a.foc d) i) : Follows R root Real a D := by
  obtain ⟨d, _, h1, h2 | ⟨h2, h3, i, h4, h5, _⟩⟩ := h
  · rwa [h2] at h1
  · exact absurd h5 (high d h2 h3 i h4)

theorem Next.st_eq {a b : Path φ} {v : ℕ → Prop} (h : Next R root D a b v) : ∀ d, d ≤ D → ¬ v d → R.st root a d = R.st root b d := by
  intro d
  induction d with
  | zero => intro _ _; rfl
  | succ d ih =>
    intro hd hv
    have hd' : d < D := hd
    have e := ih hd'.le fun h' => hv (h.mono d hd' h')
    obtain ⟨h1, h2⟩ := h.same d hd' hv
    by_cases ha : a.act d
    · rw [Rules.st_act ha, Rules.st_act (h1.mp ha), e, (h2 ha).1, (h2 ha).2]
    · rw [Rules.st_idle ha, Rules.st_idle fun h' => ha (h1.mpr h'), e]

/-- **From a path to the next one.** -/
theorem Reach.next {a b : Path φ} {v : ℕ → Prop} (h : Reach R root Real D a) (hn : Next R root D a b v)
    (hs : Steps R root Real D b) : Follows R root Real a D ∨ Reach R root Real D b := by
  obtain ⟨d, hd, h1, h2 | ⟨h2, h3, i, h4, h5, h6⟩⟩ := h
  · rw [h2] at h1; exact Or.inl h1
  right
  have hvd : ¬ v d := fun hv => hn.high d h2 hv h3 i h4 h5
  have mono : ∀ e, e ≤ d → ¬ v e := by
    intro e he hv
    have : ∀ k, e + k ≤ d → v (e + k) := by
      intro k
      induction k with
      | zero => intro _; exact hv
      | succ k ih => intro hk; exact hn.mono (e + k) (by omega) (ih (by omega))
    exact hvd (by have := this (d - e) (by omega); rwa [show e + (d - e) = d by omega] at this)
  have hf : Follows R root Real b d := fun e he => by
    rw [← hn.st_eq e (by omega) (mono e he)]; exact h1 e he
  have est := hn.st_eq d hd hvd
  by_cases hv : v (d + 1)
  · obtain ⟨m1, m2, m3, m4, m5⟩ := hn.mid d h2 hvd hv
    rcases lt_trichotomy i (b.cho d) with hi | hi | hi
    · exact absurd h5 (m5 i h4 hi)
    · refine descend hs (D - (d + 1)) (d + 1) (by omega) (fun e he => ?_) fun e he heD ha => hn.low e heD ?_ ha
      · rcases Nat.lt_or_ge e (d + 1) with h7 | h7
        · exact hf e (by omega)
        · rw [show e = d + 1 by omega, Rules.st_act m2, ← hi, ← est, ← m3]; exact h6
      · have : ∀ k, d + 1 + k ≤ D → v (d + 1 + k) := by
          intro k
          induction k with
          | zero => intro _; exact hv
          | succ k ih => intro hk; exact hn.mono (d + 1 + k) (by omega) (ih (by omega))
        have := this (e - (d + 1)) (by omega)
        rwa [show d + 1 + (e - (d + 1)) = e by omega] at this
    · exact ⟨d, hd, hf, Or.inr ⟨h2, m2, i, hi, by rw [← est, ← m3]; exact h5, by rw [← est, ← m3]; exact h6⟩⟩
  · obtain ⟨m1, m2⟩ := hn.same d h2 hv
    exact ⟨d, hd, hf, Or.inr ⟨h2, m1.mp h3, i, (m2 h3).2 ▸ h4, by rw [← est, ← (m2 h3).1]; exact h5,
      by rw [← est, ← (m2 h3).1]; exact h6⟩⟩

end CAP.Lanes
