import N19.Harmonic
import N19.Bound.HullBound
import CAP.Face.PieceAll

/-! # The harmonic part of a certificate

The coefficients of the pair `i, j` are `gm + ad`: a sum of squares `gm` and further terms `ad`. -/
noncomputable section
namespace N19.Hull
open Finset CAP.Face CAP.Face.K CaseGeometry
open scoped RealInnerProductSpace
local notation "B" => (4294967296 : ℕ)

/-- the functions of the coefficients in the order `s₁⁺, s₁⁻, s₂⁺, …` -/
def leg (k : ℕ) (t : ℝ) : ℝ := if k % 2 = 0 then Zonal.P (k / 2 + 1) t else -Zonal.P (k / 2 + 1) t

theorem ser_two (φ : ℕ → ℝ → ℝ) (a b : ℕ) (H : List ℕ) (t : ℝ) :
    ser φ (a :: b :: H) t = (a : ℝ) / 2 ^ 26 * φ 0 t + (b : ℝ) / 2 ^ 26 * φ 1 t + ser (fun l => φ (l + 2)) H t := by
  unfold ser
  rw [List.length_cons, List.length_cons, sum_range_succ', sum_range_succ']
  simp only [List.getD_cons_succ, List.getD_cons_zero]
  ring

theorem ser_hl {t : ℝ} : ∀ {T : List Lg} {ps qs : List ℕ} (φ : ℕ → ℝ → ℝ), (∀ l, φ (2 * l + 1) t = -φ (2 * l) t) → ps.length = T.length → qs.length = T.length →
    ser φ (hl T ps qs) t = ∑ l ∈ range T.length, ((ps.getD l 0 : ℝ) - qs.getD l 0) / 2 ^ 26 * φ (2 * l) t := by
  intro T
  induction T with
  | nil => intro ps qs φ _ _ _; simp [hl, ser]
  | cons x T ih =>
    intro ps qs φ h hp hq
    cases ps with
    | nil => simp at hp
    | cons p ps => cases qs with
      | nil => simp at hq
      | cons q qs =>
        simp only [hl]
        rw [ser_two, ih (fun l => φ (l + 2)) (fun l => by have := h (l + 1); rw [show 2 * (l + 1) = 2 * l + 2 by ring] at this; exact this)
          (by simpa using hp) (by simpa using hq), List.length_cons, sum_range_succ']
        simp only [List.getD_cons_succ, List.getD_cons_zero]
        have e : ((p - q : ℕ) : ℝ) / 2 ^ 26 * φ 0 t + ((q - p : ℕ) : ℝ) / 2 ^ 26 * φ 1 t = ((p : ℝ) - q) / 2 ^ 26 * φ (2 * 0) t := by
          have := h 0
          rw [show 2 * 0 + 1 = 1 by norm_num, show 2 * 0 = 0 by norm_num] at this
          rw [this]
          have s : ((p - q : ℕ) : ℝ) - ((q - p : ℕ) : ℝ) = p - q := by
            rcases le_total p q with c | c
            · rw [Nat.sub_eq_zero_of_le c, Nat.cast_sub c]; push_cast; ring
            · rw [Nat.sub_eq_zero_of_le c, Nat.cast_sub c]; push_cast; ring
          push_cast
          rw [← s]; ring
        rw [e, add_comm]
        refine congrArg₂ _ (sum_congr rfl fun l _ => ?_) rfl
        rw [show 2 * (l + 1) = 2 * l + 2 by ring]

/-- further terms of the pair `i, j` -/
def ad (Ad : List (List (ℕ × ℕ))) (l i j : ℕ) : ℤ :=
  (lw ((Ad.getD i []).getD l (0, 0)).1 j : ℤ) - ((Ad.getD i []).getD l (0, 0)).2 - ((Ad.getD j []).getD l (0, 0)).2
/-- the coefficient of the pair, unit `2^-26` -/
def co (La : List (List ℕ)) (Ad : List (List (ℕ × ℕ))) (l i j : ℕ) : ℤ := gm (La.getD l []) i j + ad Ad l i j

theorem cast_co {u k v w A a b : ℕ} {g : ℤ} (h : ((u + k : ℕ) : ℤ) - ((8192 * v + 8192 * w : ℕ) : ℤ) = g) :
    ((u + k + A : ℕ) : ℤ) - ((8192 * v + a + (8192 * w + b) : ℕ) : ℤ) = g + ((A : ℤ) - a - b) := by
  rw [← h]; push_cast; ring

section
variable {n : ℕ} {La : List (List ℕ)} {Ad RR : List (List (ℕ × ℕ))} (R : ∀ i < n, RowP n i La (Ad.getD i []) (rowAt RR i))
include R

theorem row_co {i j l : ℕ} (hi : i < n) (hj : j < n) (hl : l < La.length) :
    (((psK (rowAt RR i) j).getD l 0 : ℕ) : ℝ) - ((qsK (rowAt RR i) (rowAt RR j)).getD l 0 : ℕ) = co La Ad l i j := by
  obtain ⟨l1, r1⟩ := R i hi
  obtain ⟨l2, r2⟩ := R j hj
  obtain ⟨a1, a2⟩ := r1 l hl
  obtain ⟨-, b2⟩ := r2 l hl
  have e1 : (psK (rowAt RR i) j).getD l 0 = lw ((rowAt RR i).getD l (0, 0)).1 j := by
    unfold psK; simp [List.getD_eq_getElem?_getD, l1, hl]
  have e2 : (qsK (rowAt RR i) (rowAt RR j)).getD l 0 = ((rowAt RR i).getD l (0, 0)).2 + ((rowAt RR j).getD l (0, 0)).2 := by
    unfold qsK; simp [List.getD_eq_getElem?_getD, l1, l2, hl]
  rw [e1, e2, a1 j hj, a2, b2]
  have s := cast_co (A := lw ((Ad.getD i []).getD l (0, 0)).1 j) (a := ((Ad.getD i []).getD l (0, 0)).2) (b := ((Ad.getD j []).getD l (0, 0)).2)
    (sum_int (La.getD l []) i j)
  have s := congrArg (Int.cast (R := ℝ)) s
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at s
  exact s

/-- **The series of a pair.** -/
theorem ser_pair {T : List Lg} (hT : T.length = La.length) {i j : ℕ} (hi : i < n) (hj : j < n) (t : ℝ) :
    ser leg (hp T RR i j) t = ∑ l ∈ range La.length, (co La Ad l i j : ℝ) / 2 ^ 26 * Zonal.P (l + 1) t := by
  unfold hp
  rw [ser_hl leg (fun l => by
      unfold leg; rw [if_neg (by omega), if_pos (by omega), show (2 * l + 1) / 2 + 1 = l + 1 by omega, show 2 * l / 2 + 1 = l + 1 by omega])
    (by unfold psK; rw [List.length_map, (R i hi).1, hT]) (by unfold qsK; rw [List.length_zipWith, (R i hi).1, (R j hj).1, hT, min_self]), hT]
  refine sum_congr rfl fun l hl => ?_
  rw [row_co R hi hj (mem_range.mp hl)]
  unfold leg; rw [if_pos (by omega), show 2 * l / 2 + 1 = l + 1 by omega]

/-- **The trace.** -/
theorem trace_eq : ((∑ i ∈ range n, rtP i (rowAt RR i) : ℕ) : ℤ) - (∑ i ∈ range n, rtQ (rowAt RR i) : ℕ) =
    ∑ i ∈ range n, ∑ l ∈ range La.length, co La Ad l i i := by
  push_cast
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.mp hi
  obtain ⟨l1, r1⟩ := R i hi
  have toR : ∀ (g : ℕ × ℕ → ℕ), g (0, 0) = g (0, 0) → ((rowAt RR i).map g).sum = ∑ l ∈ range La.length, g ((rowAt RR i).getD l (0, 0)) := fun g _ => by
    rw [← l1]
    generalize rowAt RR i = r
    induction r with
    | nil => simp
    | cons x r ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, sum_range_succ', ih]
      simp only [List.getD_cons_succ, List.getD_cons_zero]; ring
  unfold rtP rtQ
  rw [toR _ rfl, toR _ rfl, Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun l hl => ?_
  obtain ⟨a1, a2⟩ := r1 l (mem_range.mp hl)
  rw [a1 i hi, a2]
  have s := cast_co (A := lw ((Ad.getD i []).getD l (0, 0)).1 i) (a := ((Ad.getD i []).getD l (0, 0)).2) (b := ((Ad.getD i []).getD l (0, 0)).2)
    (sum_int (La.getD l []) i i)
  refine Eq.trans ?_ s
  rw [two_mul, Nat.cast_add]
end

/-- **The sums of squares.** -/
theorem gm_sum {Y : Config} (hy : ∀ i, ‖Y i‖ = 1) (num : Label → ℕ) (l : List ℕ) (k : ℕ) :
    0 ≤ ∑ i, ∑ j, (gm l (num i) (num j) : ℝ) * Zonal.P k ⟪Y i, Y j⟫ := by
  induction l with
  | nil => simp [gm]
  | cons C l ih =>
    have e : ∀ i j : ℕ, (gm (C :: l) i j : ℝ) = (lam C i : ℝ) * lam C j + gm l i j := fun i j => by
      unfold gm; push_cast [List.map_cons, List.sum_cons]; ring
    simp only [e, add_mul, sum_add_distrib]
    exact add_nonneg (zonal_weights (fun i => (lam C (num i) : ℝ)) hy k) ih

/-- **The harmonic part of all pairs.** -/
theorem harm_sum {Y : Config} (hy : ∀ i, ‖Y i‖ = 1) (num : Label → ℕ) (La : List (List ℕ)) (Ad : List (List (ℕ × ℕ))) :
    -(∑ i, ∑ l ∈ range La.length, (co La Ad l (num i) (num i) : ℝ) / 2 ^ 26) +
      ∑ i, ∑ j, ∑ l ∈ range La.length, (ad Ad l (num i) (num j) : ℝ) / 2 ^ 26 * Zonal.P (l + 1) ⟪Y i, Y j⟫ ≤
    ∑ i, ∑ j, if i ≠ j then ∑ l ∈ range La.length, (co La Ad l (num i) (num j) : ℝ) / 2 ^ 26 * Zonal.P (l + 1) ⟪Y i, Y j⟫ else 0 := by
  have one : ∀ i, ⟪Y i, Y i⟫ = (1 : ℝ) := fun i => by rw [real_inner_self_eq_norm_sq, hy]; norm_num
  have split : (∑ i, ∑ j, if i ≠ j then ∑ l ∈ range La.length, (co La Ad l (num i) (num j) : ℝ) / 2 ^ 26 * Zonal.P (l + 1) ⟪Y i, Y j⟫ else 0) =
      (∑ i, ∑ j, ∑ l ∈ range La.length, (co La Ad l (num i) (num j) : ℝ) / 2 ^ 26 * Zonal.P (l + 1) ⟪Y i, Y j⟫) -
        ∑ i, ∑ l ∈ range La.length, (co La Ad l (num i) (num i) : ℝ) / 2 ^ 26 := by
    rw [eq_sub_iff_add_eq, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have : (∑ l ∈ range La.length, (co La Ad l (num i) (num i) : ℝ) / 2 ^ 26) =
        ∑ j, if i = j then ∑ l ∈ range La.length, (co La Ad l (num i) (num j) : ℝ) / 2 ^ 26 * Zonal.P (l + 1) ⟪Y i, Y j⟫ else 0 := by
      rw [sum_ite_eq, if_pos (mem_univ _)]
      exact sum_congr rfl fun l _ => by rw [one, Zonal.P_one, mul_one]
    rw [this, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · simp [h]
    · simp [h]
  rw [split]
  have g : 0 ≤ ∑ i, ∑ j, ∑ l ∈ range La.length, (gm (La.getD l []) (num i) (num j) : ℝ) / 2 ^ 26 * Zonal.P (l + 1) ⟪Y i, Y j⟫ := by
    have : (∑ i, ∑ j, ∑ l ∈ range La.length, (gm (La.getD l []) (num i) (num j) : ℝ) / 2 ^ 26 * Zonal.P (l + 1) ⟪Y i, Y j⟫) =
        ∑ l ∈ range La.length, (∑ i, ∑ j, (gm (La.getD l []) (num i) (num j) : ℝ) * Zonal.P (l + 1) ⟪Y i, Y j⟫) / 2 ^ 26 := by
      simp only [sum_div]
      symm
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring
    rw [this]
    exact sum_nonneg fun l _ => div_nonneg (gm_sum hy num _ _) (by positivity)
  have e : (∑ i, ∑ j, ∑ l ∈ range La.length, (co La Ad l (num i) (num j) : ℝ) / 2 ^ 26 * Zonal.P (l + 1) ⟪Y i, Y j⟫) =
      (∑ i, ∑ j, ∑ l ∈ range La.length, (gm (La.getD l []) (num i) (num j) : ℝ) / 2 ^ 26 * Zonal.P (l + 1) ⟪Y i, Y j⟫) +
        ∑ i, ∑ j, ∑ l ∈ range La.length, (ad Ad l (num i) (num j) : ℝ) / 2 ^ 26 * Zonal.P (l + 1) ⟪Y i, Y j⟫ := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
    unfold co; push_cast; ring
  rw [e]; linarith
end N19.Hull
