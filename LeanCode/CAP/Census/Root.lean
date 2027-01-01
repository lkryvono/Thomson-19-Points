module

public import CAP.Census.Flag
public import CAP.Census.Lane
public import Mathlib.Tactic.IntervalCases

/-!
# The first state of the census
-/

@[expose] public section

namespace CAP.Census

open Finset CAP CAP.Lanes

/-- The star of the label 0 with the labels `1, …, δ` in their cyclic order. -/
def rootSt (N δ : ℕ) : St where
  q i j := (i = 0 ∧ 1 ≤ j ∧ j ≤ δ) ∨ (1 ≤ i ∧ i ≤ δ ∧ (j = i % δ + 1 ∨ j = 0))
  u i := i ≤ δ
  g k i := k ≤ if i = 0 then δ else if i ≤ δ then 3 else 0
  sl := (6 - δ) * N - 12
  tr i j k := (i = 0 ∧ 1 ≤ j ∧ j ≤ δ ∧ k = j % δ + 1) ∨ (1 ≤ i ∧ i ≤ δ ∧ j = i % δ + 1 ∧ k = 0) ∨ (1 ≤ k ∧ k ≤ δ ∧ i = k % δ + 1 ∧ j = 0)

instance (N δ i j : ℕ) : Decidable ((rootSt N δ).q i j) := by unfold rootSt; infer_instance

instance (N δ i j : ℕ) : Decidable ((rootSt N δ).nbr i j) := by unfold St.nbr; infer_instance

theorem root_dg {ω β N δ : ℕ} [hw : Wd ω β] (hδ : δ = 4 ∨ δ = 5) (i : ℕ) (hi : i < ω) :
    (rootSt N δ).dg ω i = if i = 0 then δ else if i ≤ δ then 3 else 0 := by
  have e : (rootSt N δ).dg ω i = ((range ω).filter fun j => (rootSt 0 δ).nbr i j).card := by
    unfold St.dg
    congr 1
    ext j
    simp only [mem_filter]
    rfl
  rw [e]
  have key : ∀ δ, δ = 4 ∨ δ = 5 → ∀ i < ω, ((range ω).filter fun j => (rootSt 0 δ).nbr i j).card =
      if i = 0 then δ else if i ≤ δ then 3 else 0 := by
    rcases hw.cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rintro δ (rfl | rfl) <;> decide +kernel
  exact key δ hδ i hi

/-- The first state describes the star of `r 0`. -/
theorem root_holds {ω β : ℕ} [hw : Wd ω β] {V : Type} [Fintype V] {T : Tri V} {N δ : ℕ} {r : ℕ → V} (hδ : δ = 4 ∨ δ = 5) (h : Flagged T N δ r) :
    (rootSt N δ).Holds T ω N δ r := by
  have h3 : 3 ≤ δ := by omega
  have bd : δ < N := by
    classical
    have h1 : ((range (δ + 1)).image r).card = δ + 1 := by
      rw [card_image_of_injOn, card_range]
      intro i hi j hj e
      simp only [coe_range, Set.mem_Iio] at hi hj
      exact h.inj i j (by omega) (by omega) e
    have h2 := card_le_univ ((range (δ + 1)).image r)
    rw [h1, h.card] at h2; omega
  have succ_ne : ∀ i, 1 ≤ i → i ≤ δ → i % δ + 1 ≤ δ ∧ 1 ≤ i % δ + 1 := fun i h1 h2 => by
    have := Nat.mod_lt i (show 0 < δ by omega)
    omega
  have adj0 : ∀ i, 1 ≤ i → i ≤ δ → T.adj (r 0) (r i) := fun i h1 h2 => by
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    exact h.adj k (by omega)
  have ap0 : ∀ i, 1 ≤ i → i ≤ δ → T.ap (r 0) (r i) = r (i % δ + 1) := fun i h1 h2 => by
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    exact h.ap k (by omega)
  have ap1 : ∀ i, 1 ≤ i → i ≤ δ → T.adj (r i) (r (i % δ + 1)) ∧ T.ap (r i) (r (i % δ + 1)) = r 0 := fun i h1 h2 => by
    rw [← ap0 i h1 h2]; exact ⟨T.ap_adj (adj0 i h1 h2), T.ap_rot (adj0 i h1 h2)⟩
  have ap2 : ∀ i, 1 ≤ i → i ≤ δ → T.adj (r (i % δ + 1)) (r 0) ∧ T.ap (r (i % δ + 1)) (r 0) = r i := fun i h1 h2 => by
    rw [← ap0 i h1 h2]; exact ⟨T.ap_adj' (adj0 i h1 h2), T.ap_rot' (adj0 i h1 h2)⟩
  -- every label is the successor of a label
  have pred : ∀ i, 1 ≤ i → i ≤ δ → ∃ k, 1 ≤ k ∧ k ≤ δ ∧ i = k % δ + 1 := fun i h1 h2 => by
    by_cases hi : i = 1
    · exact ⟨δ, by omega, le_rfl, by rw [Nat.mod_self]; exact hi⟩
    · exact ⟨i - 1, by omega, by omega, by rw [Nat.mod_eq_of_lt (by omega)]; omega⟩
  refine ⟨fun i j hi hj e => h.inj i j hi hj e, ?_, ?_, ?_, fun i hi => lt_of_le_of_lt hi bd, fun i hi => Nat.le_of_succ_le hi,
    fun k i _ hi => ?_, ?_⟩
  · rintro i j (⟨rfl, h1, h2⟩ | ⟨h1, h2, rfl | rfl⟩)
    · exact ⟨Nat.zero_le _, h2, adj0 j h1 h2, _, (succ_ne j h1 h2).1, Or.inl ⟨rfl, h1, h2, rfl⟩, Or.inr ⟨h1, h2, Or.inl rfl⟩,
        Or.inr ⟨(succ_ne j h1 h2).2, (succ_ne j h1 h2).1, Or.inr rfl⟩⟩
    · exact ⟨h2, (succ_ne i h1 h2).1, (ap1 i h1 h2).1, 0, Nat.zero_le _, Or.inr (Or.inl ⟨h1, h2, rfl, rfl⟩),
        Or.inr ⟨(succ_ne i h1 h2).2, (succ_ne i h1 h2).1, Or.inr rfl⟩, Or.inl ⟨rfl, h1, h2⟩⟩
    · obtain ⟨k, k1, k2, rfl⟩ := pred i h1 h2
      exact ⟨h2, Nat.zero_le _, (ap2 k k1 k2).1, k, k2, Or.inr (Or.inr ⟨k1, k2, rfl, rfl⟩), Or.inl ⟨rfl, k1, k2⟩,
        Or.inr ⟨k1, k2, Or.inl rfl⟩⟩
  · rintro i j k (⟨rfl, h1, h2, rfl⟩ | ⟨h1, h2, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩)
    · exact ⟨Or.inl ⟨rfl, h1, h2⟩, (succ_ne j h1 h2).1, ap0 j h1 h2⟩
    · exact ⟨Or.inr ⟨h1, h2, Or.inl rfl⟩, Nat.zero_le _, (ap1 i h1 h2).2⟩
    · exact ⟨Or.inr ⟨(succ_ne k h1 h2).2, (succ_ne k h1 h2).1, Or.inr rfl⟩, h2, (ap2 k h1 h2).2⟩
  · intro i hi
    by_cases h0 : i = 0
    · exact ⟨1, Or.inl ⟨h0, le_rfl, by omega⟩⟩
    · exact ⟨0, Or.inr ⟨by omega, hi, Or.inr rfl⟩⟩
  · rw [root_dg hδ i hi]; rfl
  · have e : ∑ i ∈ range ω, ((rootSt N δ).dg ω i - δ) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      rw [root_dg hδ i (mem_range.mp hi)]
      split_ifs <;> omega
    rw [e]
    have h1 : δ * N ≤ ∑ v, T.deg v := by
      calc δ * N = ∑ _v : V, δ := by rw [sum_const, card_univ, h.card, smul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum fun v _ => h.deg v
    have h2 := h.sum
    show (6 - δ) * N - 12 + 0 + δ * N + 12 = 6 * N
    rcases hδ with rfl | rfl <;> omega

/-- The rows and columns of the first state. -/
def rootQ (δ : ℕ) : List ℕ := if δ = 4 then [30, 5, 9, 17, 3] else [62, 5, 9, 17, 33, 3]
def rootT (δ : ℕ) : List ℕ := if δ = 4 then [30, 17, 3, 5, 9] else [62, 33, 3, 5, 9, 17]

/-- The packed first state. -/
theorem root_rep {ω β L l N δ : ℕ} [hw : Wd ω β] (hδ : δ = 4 ∨ δ = 5) (hN : N ≤ ω) (hl : l < L) {q0 t0 : List ℕ} (hq : q0 = rootQ δ) (ht : t0 = rootT δ) :
    Rep ω L l (root ω (ones ω L) δ ((6 - δ) * N - 12) q0 t0) (rootSt N δ) := by
  subst hq ht
  have k1 : ∀ δ, δ = 4 ∨ δ = 5 → ∀ i < ω, nth (rootQ δ) i < 2 ^ ω ∧ nth (rootT δ) i < 2 ^ ω := by
    rcases hw.cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rintro δ (rfl | rfl) <;> decide +kernel
  have k2 : ∀ δ, δ = 4 ∨ δ = 5 → ∀ i < ω, ∀ j < ω, ((nth (rootQ δ) i).testBit j = true ↔ (rootSt 0 δ).q i j) ∧
      ((nth (rootT δ) j).testBit i = true ↔ (rootSt 0 δ).q i j) := by
    rcases hw.cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rintro δ (rfl | rfl) <;> decide +kernel
  have k3 : ∀ δ, δ = 4 ∨ δ = 5 → ∀ i < ω, Nat.sub (Nat.shiftLeft 1 (Nat.add δ 1)) 1 < 2 ^ ω ∧
      ((Nat.sub (Nat.shiftLeft 1 (Nat.add δ 1)) 1).testBit i = true ↔ i ≤ δ) := by
    rcases hw.cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rintro δ (rfl | rfl) <;> decide +kernel
  refine ⟨fun i j hi hj => ?_, fun i j hi hj => ?_, fun i hi => ?_, fun k i hi => ?_, ?_, ?_, ?_⟩
  · show bt ω (Nat.mul (nth (rootQ δ) i) _) l j = true ↔ _
    rw [bt_con hl (k1 δ hδ i hi).1 hj]; exact (k2 δ hδ i hi j hj).1
  · show bt ω (Nat.mul (nth (rootT δ) j) _) l i = true ↔ _
    rw [bt_con hl (k1 δ hδ j hj).2 hi]; exact (k2 δ hδ i hi j hj).2
  · show bt ω (Nat.mul _ _) l i = true ↔ _
    rw [bt_con hl (k3 δ hδ i hi).1 hi]; exact (k3 δ hδ i hi).2
  · cases k with
    | zero =>
      show bt ω (Nat.mul (full ω) _) l i = true ↔ 0 ≤ _
      rw [bt_con hl (full_lt ω) hi, full_test hi]; simp
    | succ k =>
      show bt ω (Nat.mul (Bool.rec (Bool.rec 0 1 (Nat.ble k (Nat.sub δ 1))) (Nat.sub (Nat.shiftLeft 1 (Nat.add δ 1)) 1) (Nat.ble k 2)) _) l i =
        true ↔ k + 1 ≤ if i = 0 then δ else if i ≤ δ then 3 else 0
      rcases hb : Nat.ble k 2 with _ | _
      · have hk : ¬ k ≤ 2 := fun h => by rw [Nat.ble_eq_true_of_le h] at hb; cases hb
        rcases hb' : Nat.ble k (Nat.sub δ 1) with _ | _
        · have hk' : ¬ k ≤ δ - 1 := fun h => by
            have := Nat.ble_eq_true_of_le h
            change Nat.ble k (δ - 1) = false at hb'
            rw [this] at hb'; cases hb'
          show bt ω (Nat.mul 0 _) l i = true ↔ _
          rw [bt_con hl (Nat.two_pow_pos ω) hi, Nat.zero_testBit]
          split_ifs <;> simp <;> omega
        · have hk' : k ≤ δ - 1 := Nat.le_of_ble_eq_true hb'
          show bt ω (Nat.mul 1 _) l i = true ↔ _
          rw [bt_con hl (small_lt ω β (by decide)) hi, Nat.testBit_one_eq_true_iff_self_eq_zero]
          split_ifs <;> omega
      · have hk : k ≤ 2 := Nat.le_of_ble_eq_true hb
        show bt ω (Nat.mul (Nat.sub (Nat.shiftLeft 1 (Nat.add δ 1)) 1) _) l i = true ↔ _
        rw [bt_con hl (k3 δ hδ i hi).1 hi, (k3 δ hδ i hi).2]
        split_ifs <;> omega
  · exact con_lt (by lane) (small_lt ω β (by have := Wd.facts ω β; rcases hδ with rfl | rfl <;> omega))
  · exact slot_nat hl (small_lt ω β (by have := Wd.facts ω β; rcases hδ with rfl | rfl <;> omega))
  · show (6 - δ) * N - 12 < half ω
    have := Wd.facts ω β
    have := half_ge ω β
    rcases hδ with rfl | rfl <;> omega

end CAP.Census
