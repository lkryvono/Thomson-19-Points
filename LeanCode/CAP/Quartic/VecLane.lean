module

public import CAP.Quartic.Vec
public import CAP.Slab.Cast
public import CAP.Core.PackedLemmas
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Lanes of a square array

`V2 w n f` is the integer `∑ c d < n, f c d 2^(w (n c + d))`. If the entries are small, the test `tst` reads them back: `tst_sound`.
-/

@[expose] public section
namespace CAP.Quartic.V
open Finset CAP CAP.Slab.K

/-! ### Sums -/
theorem sv_eq (w s m : ℕ) (f : ℕ → ℕ) : sv w s m f = ∑ d ∈ range m, f d * 2 ^ (w * s * d) := by
  unfold sv; rw [sn_eq]; exact sum_congr rfl fun d _ => Nat.shiftLeft_eq _ _
theorem on_eq {w s : ℕ} (h : 0 < w * s) (m : ℕ) : on w s m = ∑ d ∈ range m, 2 ^ (w * s * d) := by
  have h2 : 2 ≤ 2 ^ (w * s) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (w * s) := Nat.pow_le_pow_right (by norm_num) h
  have := Nat.geomSum_eq h2 m
  show (2 ^ (w * s * m) - 1) / (2 ^ (w * s) - 1) = _
  rw [pow_mul 2 (w * s) m, ← this]
  exact sum_congr rfl fun d _ => (pow_mul 2 (w * s) d).symm
theorem on_sv {w s : ℕ} (h : 0 < w * s) (m : ℕ) : on w s m = sv w s m fun _ => 1 := by rw [on_eq h, sv_eq]; simp
/-- the sum over the second index from `c` on -/
theorem sum_from {M : Type*} [AddCommMonoid M] {n c : ℕ} (h : c ≤ n) (g : ℕ → M) : ∑ d ∈ range n, (if c ≤ d then g d else 0) = ∑ e ∈ range (n - c), g (c + e) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [sum_range_add, Nat.add_sub_cancel_left, sum_eq_zero, zero_add]
  · exact sum_congr rfl fun e _ => if_pos (Nat.le_add_right _ _)
  · exact fun d hd => if_neg (not_le.mpr (mem_range.mp hd))
theorem sum_flat {M : Type*} [AddCommMonoid M] (n m : ℕ) (g : ℕ → M) : ∑ j ∈ range (n * m), g j = ∑ c ∈ range m, ∑ d ∈ range n, g (n * c + d) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

/-- the array `f` as an integer -/
def V2 (w n : ℕ) (f : ℕ → ℕ → ℤ) : ℤ := ∑ c ∈ range n, ∑ d ∈ range n, f c d * 2 ^ (w * (n * c + d))
section
variable {w n : ℕ} {f g : ℕ → ℕ → ℤ}
theorem V2_congr (h : ∀ c < n, ∀ d < n, f c d = g c d) : V2 w n f = V2 w n g := by
  unfold V2; exact sum_congr rfl fun c hc => sum_congr rfl fun d hd => by rw [h c (mem_range.mp hc) d (mem_range.mp hd)]
theorem V2_add (f g : ℕ → ℕ → ℤ) : V2 w n f + V2 w n g = V2 w n fun c d => f c d + g c d := by
  unfold V2; simp only [add_mul, sum_add_distrib]
theorem V2_sub (f g : ℕ → ℕ → ℤ) : V2 w n f - V2 w n g = V2 w n fun c d => f c d - g c d := by
  unfold V2; simp only [sub_mul, sum_sub_distrib]
theorem V2_smul (x : ℤ) (f : ℕ → ℕ → ℤ) : x * V2 w n f = V2 w n fun c d => x * f c d := by
  unfold V2; simp only [mul_sum, mul_assoc]
theorem V2_zero : V2 w n (fun _ _ => 0) = 0 := by unfold V2; simp
theorem V2_sum {ι : Type*} (s : Finset ι) (F : ι → ℕ → ℕ → ℤ) : ∑ i ∈ s, V2 w n (F i) = V2 w n fun c d => ∑ i ∈ s, F i c d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [V2]
  | insert i s hi ih => rw [sum_insert hi, ih, V2_add]; exact V2_congr fun c _ d _ => by rw [sum_insert hi]
/-- a product of two vectors, one in every row and one in every column -/
theorem V2_mul (u v : ℕ → ℤ) : (∑ c ∈ range n, u c * 2 ^ (w * n * c)) * ∑ d ∈ range n, v d * 2 ^ (w * d) = V2 w n fun c d => u c * v d := by
  unfold V2
  rw [sum_mul_sum]
  refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  rw [show w * (n * c + d) = w * n * c + w * d by ring, pow_add]; ring
theorem V2_ones (hw : 0 < w) : (on w 1 (n * n) : ℤ) = V2 w n fun _ _ => 1 := by
  rw [on_eq (by omega), sum_flat]; push_cast
  unfold V2; exact sum_congr rfl fun c _ => sum_congr rfl fun d _ => by rw [mul_one, one_mul]
/-- rows that begin with their diagonal -/
theorem up_V2 {b : ℕ} {h : ℕ → ℕ} {g : ℕ → ℕ → ℤ} (e : ∀ c, b ≤ c → c < n → (h c : ℤ) = ∑ j ∈ range (n - c), g c (c + j) * 2 ^ (w * j)) :
    (up w n b h : ℤ) = V2 w n fun c d => if b ≤ c ∧ c ≤ d then g c d else 0 := by
  unfold up V2; rw [sn_eq]; push_cast
  refine sum_congr rfl fun c hc => ?_
  have hc := mem_range.mp hc
  rw [cond_blt]
  by_cases q : c < b
  · rw [if_pos q]; symm
    refine (sum_congr rfl fun d _ => ?_).trans sum_const_zero
    rw [if_neg fun r => absurd r.1 (not_le.mpr q), zero_mul]
  · rw [if_neg q, show Nat.shiftLeft (h c) (Nat.mul w (Nat.add (Nat.mul n c) c)) = h c * 2 ^ (w * (n * c + c)) from Nat.shiftLeft_eq _ _]
    push_cast
    have e1 : ∀ d ∈ range n, (if b ≤ c ∧ c ≤ d then g c d else 0) * (2 : ℤ) ^ (w * (n * c + d)) = if c ≤ d then g c d * 2 ^ (w * (n * c + d)) else 0 := fun d _ => by
      by_cases r : c ≤ d
      · rw [if_pos ⟨not_lt.mp q, r⟩, if_pos r]
      · rw [if_neg fun z => r z.2, if_neg r, zero_mul]
    rw [sum_congr rfl e1, sum_from hc.le fun d => g c d * 2 ^ (w * (n * c + d)), e c (not_lt.mp q) hc, sum_mul]
    exact sum_congr rfl fun j _ => by rw [mul_assoc, ← pow_add]; congr 2; ring
theorem sel_V2 (hw : 0 < w) (b : ℕ) : (sel w n b : ℤ) = V2 w n fun c d => if b ≤ c ∧ c ≤ d then 1 else 0 := by
  refine up_V2 (g := fun _ _ => 1) fun c _ _ => ?_
  rw [on_eq (by omega)]; push_cast
  exact sum_congr rfl fun j _ => by rw [mul_one, one_mul]

/-! ### Reading the array -/
theorem V2_pack (F : ℕ → ℕ → ℕ) : V2 w n (fun c d => (F c d : ℤ)) = (packSum w (n * n) fun j => F (j / n) (j % n) : ℕ) := by
  unfold packSum; rw [sum_flat]; push_cast
  unfold V2
  refine sum_congr rfl fun c _ => sum_congr rfl fun d hd => ?_
  have hd := mem_range.mp hd
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hd, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hd]
/-- **The test reads the entries.** -/
theorem tst_sound {t b P M : ℕ} (hw : 0 < w) (ht : t + 2 ≤ w) (e : (P : ℤ) - M = V2 w n f) (hb : ∀ c < n, ∀ d < n, |f c d| < 2 ^ (w - 1)) (h : tst w n t b P M = true)
    {c d : ℕ} (h1 : b ≤ c) (h2 : c ≤ d) (h3 : d < n) : |f c d| ≤ 2 ^ t := by
  have n0 : 0 < n := by omega
  have w1 : (2 : ℤ) ^ w = 2 * 2 ^ (w - 1) := by rw [← pow_succ']; congr 1; omega
  have w1' : 2 ^ w = 2 * 2 ^ (w - 1) := by exact_mod_cast w1
  have t1 : 2 ^ (t + 1) ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have t2 : 2 ^ (t + 1) = 2 * 2 ^ t := pow_succ' _ _
  let F : ℕ → ℕ → ℕ := fun c d => (f c d + 2 ^ (w - 1)).toNat
  have hF : ∀ c < n, ∀ d < n, (F c d : ℤ) = f c d + 2 ^ (w - 1) := fun c hc d hd => Int.toNat_of_nonneg (by have := (abs_lt.mp (hb c hc d hd)).1; omega)
  have lt : ∀ c < n, ∀ d < n, F c d < 2 ^ w := fun c hc d hd => by
    have a := hF c hc d hd
    have b := (abs_lt.mp (hb c hc d hd)).2
    have : (F c d : ℤ) < 2 ^ w := by rw [a, w1]; linarith
    exact_mod_cast this
  have dv : ∀ j < n * n, j / n < n ∧ j % n < n := fun j hj => ⟨Nat.div_lt_of_lt_mul hj, Nat.mod_lt _ n0⟩
  -- the difference with an offset
  have eN : Nat.sub (Nat.add P (Nat.mul (Nat.pow 2 (Nat.pred w)) (on w 1 (Nat.mul n n)))) M = packSum w (n * n) fun j => F (j / n) (j % n) := by
    have a : ((packSum w (n * n) fun j => F (j / n) (j % n) : ℕ) : ℤ) = (P : ℤ) + 2 ^ (w - 1) * on w 1 (n * n) - M := by
      rw [← V2_pack, V2_congr hF, ← V2_add, ← e, show (fun _ _ => (2 : ℤ) ^ (w - 1)) = fun _ _ => 2 ^ (w - 1) * 1 from by simp, ← V2_smul, ← V2_ones hw]; ring
    show P + 2 ^ (w - 1) * on w 1 (n * n) - M = _
    have a' : ((packSum w (n * n) fun j => F (j / n) (j % n) : ℕ) : ℤ) = ((P + 2 ^ (w - 1) * on w 1 (n * n) : ℕ) : ℤ) - M := by rw [a]; push_cast; ring
    omega
  let s : ℕ → ℕ := fun j => if b ≤ j / n ∧ j / n ≤ j % n then 1 else 0
  have eS : sel w n b = packSum w (n * n) s := by
    have : ((sel w n b : ℕ) : ℤ) = (packSum w (n * n) s : ℕ) := by
      rw [sel_V2 hw, ← V2_pack fun c d => if b ≤ c ∧ c ≤ d then 1 else 0]
      exact V2_congr fun c _ d _ => by push_cast; rfl
    exact_mod_cast this
  have s1 : ∀ j, s j = 0 ∨ s j = 1 := fun j => by show (if _ then _ else _) = 0 ∨ (if _ then _ else _) = 1; split_ifs <;> simp
  unfold tst at h
  rw [frc_eq, frc_eq, eN, eS] at h
  obtain ⟨t3, t4⟩ := and_iff.mp h
  have t3 := ble_iff.mp t3
  have t4 := beq_iff.mp t4
  set Z := packSum w (n * n) (fun j => F (j / n) (j % n)) with hZ
  have eE : Nat.land Z (Nat.mul (Nat.pred (Nat.pow 2 w)) (packSum w (n * n) s)) = packSum w (n * n) fun j => if s j = 1 then F (j / n) (j % n) else 0 := by
    show Z &&& ((2 ^ w - 1) * packSum w (n * n) s) = _
    rw [← packSum_mul, hZ, packSum_and w (n * n) _ _ (fun j hj => lt _ (dv j hj).1 _ (dv j hj).2) (fun j _ => lt_of_le_of_lt (Nat.mul_le_mul_left _ (show s j ≤ 1 by rcases s1 j with q | q <;> omega)) (by have := Nat.two_pow_pos w; omega))]
    refine packSum_congr _ _ fun j hj => ?_
    rcases s1 j with q | q <;> rw [q]
    · simp
    · rw [if_pos rfl, mul_one, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (lt _ (dv j hj).1 _ (dv j hj).2)]
  rw [eE] at t3 t4
  set E := packSum w (n * n) (fun j => if s j = 1 then F (j / n) (j % n) else 0) with hE
  have t3 : (2 ^ (w - 1) - 2 ^ t) * packSum w (n * n) s ≤ E := t3
  have t4 : (E - (2 ^ (w - 1) - 2 ^ t) * packSum w (n * n) s) &&& ((2 ^ (t + 1) - 1) * packSum w (n * n) s) = E - (2 ^ (w - 1) - 2 ^ t) * packSum w (n * n) s := t4
  set R := E - (2 ^ (w - 1) - 2 ^ t) * packSum w (n * n) s with hR
  have El : E < 2 ^ (w * (n * n)) := packSum_lt w (n * n) _ fun j hj => by split_ifs; exacts [lt _ (dv j hj).1 _ (dv j hj).2, Nat.two_pow_pos w]
  have Rl : R < 2 ^ (w * (n * n)) := lt_of_le_of_lt (Nat.sub_le _ _) El
  have eR : packSum w (n * n) (slot w R) = R := packSum_slot w (n * n) R Rl
  -- the lanes of `R` are small
  have sm : ∀ j < n * n, slot w R j ≤ (2 ^ (t + 1) - 1) * s j := fun j hj => by
    rw [← packSum_mul] at t4
    nth_rewrite 1 [← eR] at t4
    nth_rewrite 2 [← eR] at t4
    have c1 : ∀ j < n * n, (2 ^ (t + 1) - 1) * s j < 2 ^ w := fun j _ => lt_of_le_of_lt (Nat.mul_le_mul_left _ (show s j ≤ 1 by rcases s1 j with q | q <;> omega)) (by have := Nat.two_pow_pos t; omega)
    rw [packSum_and w (n * n) _ _ (fun j _ => slot_lt w R j) c1] at t4
    have := packSum_injective w (n * n) _ _ (fun j _ => lt_of_le_of_lt Nat.and_le_left (slot_lt w R j)) (fun j _ => slot_lt w R j) t4 j hj
    rw [← this]; exact Nat.and_le_right
  have eq : packSum w (n * n) (fun j => if s j = 1 then F (j / n) (j % n) else 0) = packSum w (n * n) fun j => slot w R j + (2 ^ (w - 1) - 2 ^ t) * s j := by
    rw [packSum_add, packSum_mul, eR, ← hE, hR]; exact (Nat.sub_add_cancel t3).symm
  have jj : n * c + d < n * n := by
    have : n * c + n ≤ n * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left n (by omega)
    omega
  have key := packSum_injective w (n * n) _ _ (fun j hj => by split_ifs; exacts [lt _ (dv j hj).1 _ (dv j hj).2, Nat.two_pow_pos w])
    (fun j hj => by
      have a := sm j hj
      have b := Nat.mul_le_mul_left (2 ^ (t + 1) - 1) (show s j ≤ 1 by rcases s1 j with q | q <;> omega)
      have c := Nat.mul_le_mul_left (2 ^ (w - 1) - 2 ^ t) (show s j ≤ 1 by rcases s1 j with q | q <;> omega)
      have := Nat.two_pow_pos t
      omega) eq (n * c + d) jj
  have q1 : (n * c + d) / n = c := by rw [Nat.mul_add_div n0, Nat.div_eq_of_lt h3, add_zero]
  have q2 : (n * c + d) % n = d := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h3]
  have sc : s (n * c + d) = 1 := by show (if _ then _ else _) = 1; rw [q1, q2, if_pos ⟨h1, h2⟩]
  have key : F c d = slot w R (n * c + d) + (2 ^ (w - 1) - 2 ^ t) * 1 := by
    have := key; beta_reduce at this; rw [if_pos sc, q1, q2, sc] at this; exact this
  have l := sm _ jj
  rw [sc] at l
  have a := hF c (by omega) d h3
  rw [abs_le]
  have p1 : ((2 : ℕ) ^ t : ℕ) = 2 ^ t := rfl
  have c3 : (F c d : ℤ) = (slot w R (n * c + d) : ℤ) + (2 ^ (w - 1) - 2 ^ t) := by
    rw [key]; push_cast [Nat.cast_sub (show 2 ^ t ≤ 2 ^ (w - 1) by omega)]; ring
  have l' : (slot w R (n * c + d) : ℤ) ≤ 2 * 2 ^ t - 1 := by
    have l2 : slot w R (n * c + d) ≤ 2 * 2 ^ t - 1 := by rw [← t2]; exact l.trans (le_of_eq (mul_one _))
    have p0 := Nat.two_pow_pos t
    have : slot w R (n * c + d) + 1 ≤ 2 * 2 ^ t := by omega
    have : ((slot w R (n * c + d) + 1 : ℕ) : ℤ) ≤ ((2 * 2 ^ t : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at this; linarith
  have l0 : (0 : ℤ) ≤ slot w R (n * c + d) := Int.natCast_nonneg _
  constructor <;> linarith
end
end CAP.Quartic.V
