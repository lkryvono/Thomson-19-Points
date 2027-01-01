module

public import CAP.Lanes.Ops
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Operations on many small fields: counting, sums, networks
-/

@[expose] public section

namespace CAP.Lanes

open CAP Finset

variable {ω L l : ℕ}

theorem slot_one {X i : ℕ} (hi : i < ω) (hl : l < L) :
    slot ω (Nat.land (Nat.shiftRight X i) (ones ω L)) l = if bt ω X l i then 1 else 0 := by
  have := slot_bit (w := ω) (X := X) (i := i) (c := 1) (Nat.one_lt_two_pow (by omega)) hi hl
  rw [bt_slot hi] at this
  rw [← this]; congr 1; exact (Nat.one_mul _).symm

/-- The number of elements. -/
theorem slot_cnt (X : ℕ) (hl : l < L) : slot ω (cnt ω (ones ω L) X) l = ((range ω).filter fun j => bt ω X l j = true).card := by
  have key : ∀ n, n ≤ ω → ∀ l, l < L →
      slot ω (Nat.rec 0 (fun i s => Nat.add s (Nat.land (Nat.shiftRight X i) (ones ω L))) n) l =
        ((range n).filter fun j => bt ω X l j = true).card := by
    intro n
    induction n with
    | zero => intro _ l _; exact slot_zero ω l
    | succ n ih =>
      intro hn l hl
      show slot ω (Nat.add _ _) l = _
      rw [slot_add, ih (by omega) l hl, slot_one (by omega) hl, range_add_one, filter_insert]
      · split_ifs with h
        · rw [card_insert_of_notMem (by simp)]
        · rfl
      · intro i hi
        rw [ih (by omega) i (hi.trans_lt hl), slot_one (by omega) (hi.trans_lt hl)]
        have hω := Nat.lt_two_pow_self (n := ω)
        have := card_filter_le (range n) fun j => bt ω X i j = true
        rw [card_range] at this
        split_ifs <;> omega
  exact key ω le_rfl l hl

theorem slot_sp_land {X Y i : ℕ} (hl : l < L) (hi : i < ω) : slot ω (Nat.land Y (sp ω (ones ω L) i X)) l = if bt ω X l i then slot ω Y l else 0 := by
  rw [slot_land, slot_sp hl hi]
  split_ifs
  · show slot ω Y l &&& full ω = _
    rw [full_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (slot_lt ω Y l)]
  · exact Nat.and_zero _

/-- The value of the row that a singleton selects. -/
theorem slot_sel_one {f : ℕ → ℕ} {Y a : ℕ} (hl : l < L) (ha : a < ω) (h : ∀ i, i < ω → bt ω Y l i = decide (i = a)) :
    slot ω (sel ω (ones ω L) f Y) l = slot ω (f a) l := by
  refine slot_ext fun j hj => ?_
  rw [Bool.eq_iff_iff, bt_sel f Y hl hj]
  constructor
  · rintro ⟨i, hi, h1, h2⟩
    rw [h i hi, decide_eq_true_eq] at h1
    rwa [← h1]
  · intro h1
    exact ⟨a, ha, by rw [h a ha]; simp, h1⟩

/-- A network brings to every lane the value of some lane, or zero. The lane does not depend on the values. -/
theorem slot_net (C n l : ℕ) (hl : l < L) (hn : n ≤ ω) :
    (∃ k, ∀ X, slot ω (net ω (ones ω L) C n X) l = slot ω X k) ∨ ∀ X, slot ω (net ω (ones ω L) C n X) l = 0 := by
  have mv_eq : ∀ k, k < ω → ∀ l, l < L → (∃ m, m < L ∧ ∀ X, slot ω (mv ω (ones ω L) C k X) l = slot ω X m) ∨
      ∀ X, slot ω (mv ω (ones ω L) C k X) l = 0 := by
    intro k hk l hl
    have e : ∀ X, slot ω (mv ω (ones ω L) C k X) l = if bt ω C l k then slot ω (Nat.shiftLeft X (ω * 2 ^ k)) l else slot ω X l := by
      intro X
      unfold mv
      rw [slot_xor, slot_sp_land hl hk]
      have hs : Nat.shiftLeft ω k = ω * 2 ^ k := Nat.shiftLeft_eq ω k
      rw [hs]
      split_ifs
      · rw [slot_xor]
        show slot ω X l ^^^ (slot ω X l ^^^ slot ω (Nat.shiftLeft X (ω * 2 ^ k)) l) = _
        rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      · exact Nat.xor_zero _
    by_cases h : bt ω C l k = true
    · by_cases h1 : 2 ^ k ≤ l
      · exact Or.inl ⟨l - 2 ^ k, (Nat.sub_le _ _).trans_lt hl, fun X => by rw [e, if_pos h, slot_shl, if_pos h1]⟩
      · exact Or.inr fun X => by rw [e, if_pos h, slot_shl, if_neg h1]
    · exact Or.inl ⟨l, hl, fun X => by rw [e, if_neg h]⟩
  -- the network with the stages below `n`, applied to a family of numbers
  have zero : ∀ n l, l < L → n ≤ ω → ∀ Y, (∀ m, m < L → slot ω Y m = 0) → slot ω (net ω (ones ω L) C n Y) l = 0 := by
    intro n
    induction n with
    | zero => intro l hl _ Y hY; exact hY l hl
    | succ n ih =>
      intro l hl hn Y hY
      refine ih l hl (by omega) _ fun m hm => ?_
      rcases mv_eq n (by omega) m hm with ⟨k, hk, h⟩ | h
      · rw [h, hY k hk]
      · exact h Y
  have key : ∀ n, n ≤ ω → ∀ l, l < L → (∃ k, k < L ∧ ∀ X, slot ω (net ω (ones ω L) C n X) l = slot ω X k) ∨
      ∀ X, slot ω (net ω (ones ω L) C n X) l = 0 := by
    intro n
    induction n with
    | zero => intro _ l hl; exact Or.inl ⟨l, hl, fun X => rfl⟩
    | succ n ih =>
      intro hn l hl
      rcases ih (by omega) l hl with ⟨k, hk, h⟩ | h
      · rcases mv_eq n (by omega) k hk with ⟨m, hm, h'⟩ | h'
        · exact Or.inl ⟨m, hm, fun X => (h _).trans (h' X)⟩
        · exact Or.inr fun X => (h _).trans (h' X)
      · exact Or.inr fun X => h _
  rcases key n hn l hl with ⟨k, _, h⟩ | h
  · exact Or.inl ⟨k, h⟩
  · exact Or.inr h

end CAP.Lanes
