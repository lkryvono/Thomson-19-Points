module

public import CAP.Face.Row
public import CAP.Face.SideKernel
public import CAP.Face.Slab

/-! # Meaning of the side functions in lanes -/

@[expose] public noncomputable section
namespace CAP.Face
open Real K

local notation "W" => (18446744073709551616 : ℕ)
local notation "B" => (4294967296 : ℕ)

/-! ### The combination of the tables -/
/-- `∑ |s_l| table_l`, as a number and in a lane; `∑ |s_l|` -/
def rv : List Lg → List ℕ → List ℕ → ℕ
  | t :: T, p :: ps, q :: qs => (p - q) * t.tp + (q - p) * t.tm + rv T ps qs
  | _, _, _ => 0
def rl (g : ℕ → ℕ) : List Lg → List ℕ → List ℕ → ℕ
  | t :: T, p :: ps, q :: qs => (p - q) * g t.tp + (q - p) * g t.tm + rl g T ps qs
  | _, _, _ => 0
def hv : List Lg → List ℕ → List ℕ → ℕ
  | _ :: T, p :: ps, q :: qs => (p - q) + (q - p) + hv T ps qs
  | _, _, _ => 0
/-- the coefficients in the order `s₁⁺, s₁⁻, s₂⁺, s₂⁻, …`, unit `2^-26` -/
def hl : List Lg → List ℕ → List ℕ → List ℕ
  | _ :: T, p :: ps, q :: qs => (p - q) :: (q - p) :: hl T ps qs
  | _, _, _ => []

theorem dotS_sound {f : ℕ → ℕ → Bool} : ∀ {T : List Lg} {ps qs : List ℕ} {s h : ℕ}, dotS f T ps qs s h = true →
    f (s + rv T ps qs) (h + hv T ps qs) = true := by
  intro T
  induction T with
  | nil => intro ps qs s h H; exact H
  | cons t T ih =>
    intro ps qs s h H
    cases ps with
    | nil => exact absurd H Bool.false_ne_true
    | cons p ps =>
      cases qs with
      | nil => exact absurd H Bool.false_ne_true
      | cons q qs =>
        have H : cond (Nat.ble q p) (Nat.ble (p - q) 268435456 && dotS f T ps qs (s + (p - q) * t.tp) (h + (p - q)))
          (Nat.ble (q - p) 268435456 && dotS f T ps qs (s + (q - p) * t.tm) (h + (q - p))) = true := H
        simp only [rv, hv]
        cases c : Nat.ble q p
        · rw [c, cond_false, Bool.and_eq_true] at H
          have l : p ≤ q := by by_contra n; rw [Nat.ble_eq_true_of_le (by omega)] at c; simp at c
          have := ih H.2
          rwa [Nat.sub_eq_zero_of_le l, zero_mul, zero_add, zero_add, ← add_assoc, ← add_assoc]
        · rw [c, cond_true, Bool.and_eq_true] at H
          have l := Nat.le_of_ble_eq_true c
          have := ih H.2
          rwa [Nat.sub_eq_zero_of_le l, zero_mul, add_zero, add_zero, ← add_assoc, ← add_assoc]

/-- all tables have 100 lanes -/
def TabsLt (T : List Lg) : Prop := ∀ t ∈ T, t.tp < W ^ 100 ∧ t.tm < W ^ 100
theorem rv_pk : ∀ {T : List Lg} {ps qs : List ℕ}, TabsLt T → rv T ps qs = pk W 100 fun i => rl (fun x => dg W x i) T ps qs := by
  intro T
  induction T with
  | nil => intro ps qs _; simp only [rv, rl, pk_zero]
  | cons t T ih =>
    intro ps qs h
    cases ps with
    | nil => simp only [rv, rl, pk_zero]
    | cons p ps =>
      cases qs with
      | nil => simp only [rv, rl, pk_zero]
      | cons q qs =>
        have t0 := h t (by simp)
        simp only [rv, rl]
        rw [ih fun x hx => h x (by simp [hx]), ← pk_add, ← pk_add, ← pk_mul, ← pk_mul, pk_dg t0.1, pk_dg t0.2]

/-- the lanes of the tables against a row of the table of the axis: values, curvatures -/
def ValAt (j : ℕ) : List Lg → List ℕ → Prop
  | t :: T, x :: y :: P => dg W t.tp j + x = 33554432 ∧ dg W t.tm j + y = 33554432 ∧ ValAt j T P
  | [], [] => True
  | _, _ => False
def CurAt (j : ℕ) : List Lg → List ℕ → Prop
  | t :: T, x :: y :: Q => dg W t.tp j = x ∧ dg W t.tm j = y ∧ x ≤ 33554432 ∧ y ≤ 33554432 ∧ CurAt j T Q
  | [], [] => True
  | _, _ => False

theorem sum_hl : ∀ (T : List Lg) (ps qs : List ℕ), K.sum (hl T ps qs) = hv T ps qs := by
  intro T
  induction T with
  | nil => intro ps qs; simp [hl, hv, K.sum]
  | cons t T ih =>
    intro ps qs
    cases ps <;> cases qs <;> simp only [hl, hv, K.sum, mul_zero]
    rename_i p ps q qs
    rw [ih]; exact (Nat.add_assoc (p - q) (q - p) _).symm
theorem hl_len (T : List Lg) : ∀ ps qs : List ℕ, (hl T ps qs).length ≤ 2 * T.length := by
  induction T with
  | nil => intro ps qs; simp [hl]
  | cons t T ih =>
    intro ps qs
    cases ps <;> cases qs <;> simp only [hl, List.length_nil, List.length_cons, Nat.zero_le]
    rename_i p ps q qs; have := ih ps qs; omega
theorem val_dot {j : ℕ} : ∀ {T : List Lg} {P ps qs : List ℕ}, ValAt j T P →
    rl (fun x => dg W x j) T ps qs + dot (hl T ps qs) P = 33554432 * hv T ps qs ∧ rl (fun x => dg W x j) T ps qs ≤ 33554432 * hv T ps qs := by
  intro T
  induction T with
  | nil => intro P ps qs _; simp [rl, hl, hv, dot]
  | cons t T ih =>
    intro P ps qs h
    match P, h with
    | x :: y :: P, h =>
      obtain ⟨h1, h2, h3⟩ := h
      cases ps with
      | nil => simp [rl, hl, hv, dot]
      | cons p ps =>
        cases qs with
        | nil => simp [rl, hl, hv, dot]
        | cons q qs =>
          obtain ⟨i1, i2⟩ := ih (ps := ps) (qs := qs) h3
          simp only [rl, hl, hv, dot]
          generalize p - q = d at *
          generalize q - p = d' at *
          have e1 : d * dg W t.tp j + d * x = d * 33554432 := by rw [← mul_add, h1]
          have e2 : d' * dg W t.tm j + d' * y = d' * 33554432 := by rw [← mul_add, h2]
          have dt : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
          have mt : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
          simp only [dt, mt]
          constructor <;> nlinarith
theorem cur_dot {j : ℕ} : ∀ {T : List Lg} {Q ps qs : List ℕ}, CurAt j T Q →
    rl (fun x => dg W x j) T ps qs = dot (hl T ps qs) Q ∧ rl (fun x => dg W x j) T ps qs ≤ 33554432 * hv T ps qs := by
  intro T
  induction T with
  | nil => intro Q ps qs _; simp [rl, hl, hv, dot]
  | cons t T ih =>
    intro Q ps qs h
    match Q, h with
    | x :: y :: Q, h =>
      obtain ⟨h1, h2, b1, b2, h3⟩ := h
      cases ps with
      | nil => simp [rl, hl, hv, dot]
      | cons p ps =>
        cases qs with
        | nil => simp [rl, hl, hv, dot]
        | cons q qs =>
          obtain ⟨i1, i2⟩ := ih (ps := ps) (qs := qs) h3
          simp only [rl, hl, hv, dot]
          rw [h1, h2]
          generalize p - q = d at *
          generalize q - p = d' at *
          have dt : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
          have mt : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
          have e1 : d * x ≤ d * 33554432 := Nat.mul_le_mul_left _ b1
          have e2 : d' * y ≤ d' * 33554432 := Nat.mul_le_mul_left _ b2
          simp only [dt, mt]
          constructor
          · rw [← i1]; ring
          · nlinarith
end CAP.Face
