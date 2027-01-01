module

public import CAP.Quartic.VecGram
public import CAP.Quartic.VecKernel

/-! # Soundness of the test of a pair -/

@[expose] public section
namespace CAP.Quartic.V
open Finset CAP CAP.Slab.K CAP.Quartic.K CAP.Quartic

/-! ### Lists of conditions -/
/-- the matrices of a condition and of its multiplier, and the exponent of the unit -/
abbrev Cd := (ℕ → ℕ → ℤ) × (ℕ → ℕ → ℤ) × ℕ
def COk (w n : ℕ) (x : Mat × Mat × ℕ) (y : Cd) : Prop := MatOk w n x.1 y.1 ∧ MatOk w n x.2.1 y.2.1 ∧ x.2.2 = y.2.2
/-- the coefficients of all products -/
noncomputable def m6s (l : List Cd) (a b c d : ℕ) : ℤ := (l.map fun y => 2 ^ y.2.2 * m6 y.1 y.2.1 a b c d).sum
section
variable {w n : ℕ}
theorem cl_eq (hw : 0 < w) {a b : ℕ} (ha : a < n) (hb : b < n) : ∀ {M : List (Mat × Mat × ℕ)} {l : List Cd}, List.Forall₂ (COk w n) M l →
    (cl (fun A S => cp w n A S a b) M : ℤ) - cl (fun A S => cm w n A S a b) M = V2 w n fun c d => m6s l a b c d
  | _, _, .nil => by show ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) = _; unfold m6s; simp [V2]
  | x :: M, y :: l, .cons h t => by
    show ((cl (fun A S => cp w n A S a b) M + Nat.shiftLeft (cp w n x.1 x.2.1 a b) x.2.2 : ℕ) : ℤ) - ((cl (fun A S => cm w n A S a b) M + Nat.shiftLeft (cm w n x.1 x.2.1 a b) x.2.2 : ℕ) : ℤ) = _
    have := cl_eq hw ha hb t
    have e := cp_cm hw h.1 h.2.1 ha hb
    rw [show Nat.shiftLeft (cp w n x.1 x.2.1 a b) x.2.2 = cp w n x.1 x.2.1 a b * 2 ^ x.2.2 from Nat.shiftLeft_eq _ _, show Nat.shiftLeft (cm w n x.1 x.2.1 a b) x.2.2 = cm w n x.1 x.2.1 a b * 2 ^ x.2.2 from Nat.shiftLeft_eq _ _]
    push_cast
    have f : (cl (fun A S => cp w n A S a b) M : ℤ) + cp w n x.1 x.2.1 a b * 2 ^ x.2.2 - (cl (fun A S => cm w n A S a b) M + cm w n x.1 x.2.1 a b * 2 ^ x.2.2) =
        V2 w n (fun c d => m6s l a b c d) + 2 ^ y.2.2 * V2 w n fun c d => m6 y.1 y.2.1 a b c d := by rw [← this, ← e, h.2.2]; ring
    rw [f, V2_smul, V2_add]
    exact V2_congr fun c _ d _ => by unfold m6s; rw [List.map_cons, List.sum_cons]; ring
theorem m6_abs {A S : ℕ → ℕ → ℤ} {p q : ℤ} (hA : ∀ x < n, ∀ y < n, |A x y| ≤ p) (hS : ∀ x < n, ∀ y < n, |S x y| ≤ q) {a b c d : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n) :
    |m6 A S a b c d| ≤ 6 * (p * q) := by
  have t : ∀ {x y u v : ℕ}, x < n → y < n → u < n → v < n → |A x y * S u v| ≤ p * q := fun h1 h2 h3 h4 => by
    rw [abs_mul]; exact mul_le_mul (hA _ h1 _ h2) (hS _ h3 _ h4) (abs_nonneg _) ((abs_nonneg _).trans (hA _ h1 _ h2))
  have t' : ∀ {x y u v : ℕ}, x < n → y < n → u < n → v < n → |S x y * A u v| ≤ p * q := fun h1 h2 h3 h4 => by rw [mul_comm]; exact t h3 h4 h1 h2
  rw [m6_eq]
  have := abs_add_le (A a b * S c d + S a b * A c d + (A a c * S b d + S a c * A b d)) (A a d * S b c + S a d * A b c)
  have := abs_add_le (A a b * S c d + S a b * A c d) (A a c * S b d + S a c * A b d)
  have := abs_add_le (A a b * S c d) (S a b * A c d)
  have := abs_add_le (A a c * S b d) (S a c * A b d)
  have := abs_add_le (A a d * S b c) (S a d * A b c)
  have := t ha hb hc hd
  have := t' ha hb hc hd
  have := t ha hc hb hd
  have := t' ha hc hb hd
  have := t ha hd hb hc
  have := t' ha hd hb hc
  linarith
theorem m6s_abs {a b c d : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n) : ∀ {M : List (Mat × Mat × ℕ)} {l : List Cd}, List.Forall₂ (COk w n) M l → |m6s l a b c d| ≤ cnB M
  | _, _, .nil => by unfold m6s; simp
  | x :: M, y :: l, .cons h t => by
    have := m6s_abs ha hb hc hd t
    have e := m6_abs h.1.bd h.2.1.bd ha hb hc hd
    show |m6s (y :: l) a b c d| ≤ ((cnB M + Nat.shiftLeft (6 * (x.1.o * x.2.1.o)) x.2.2 : ℕ) : ℤ)
    rw [show Nat.shiftLeft (6 * (x.1.o * x.2.1.o)) x.2.2 = 6 * (x.1.o * x.2.1.o) * 2 ^ x.2.2 from Nat.shiftLeft_eq _ _]
    have f : m6s (y :: l) a b c d = 2 ^ y.2.2 * m6 y.1 y.2.1 a b c d + m6s l a b c d := by unfold m6s; rw [List.map_cons, List.sum_cons]
    rw [f]; push_cast
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ y.2.2), h.2.2]
    have := mul_le_mul_of_nonneg_left e (by positivity : (0 : ℤ) ≤ 2 ^ y.2.2)
    linarith
theorem g3v_abs {N u : ℕ} {L : List ℕ} (h : LOk w N u L) (a b c d : ℕ) : |g3v w n N u L a b c d| ≤ 3 * (N * (2 ^ (u - 1) * 2 ^ (u - 1))) := by
  unfold g3v
  have := abs_add_le (gg w N u L (rx n a b) (rx n c d) + gg w N u L (rx n a c) (rx n b d)) (gg w N u L (rx n a d) (rx n b c))
  have := abs_add_le (gg w N u L (rx n a b) (rx n c d)) (gg w N u L (rx n a c) (rx n b d))
  have := gg_abs h (rx n a b) (rx n c d)
  have := gg_abs h (rx n a c) (rx n b d)
  have := gg_abs h (rx n a d) (rx n b c)
  linarith
theorem tv_eq (b : ℕ) (f : ℕ → ℕ → ℕ) : (tv w n b f : ℤ) = V2 w n fun c d => if b ≤ c ∧ c ≤ d then (f c d : ℤ) else 0 := by
  unfold tv V2; rw [sn_eq]; push_cast
  refine sum_congr rfl fun c _ => ?_
  rw [cond_blt]
  by_cases q : c < b
  · rw [if_pos q]; symm
    refine (sum_congr rfl fun d _ => ?_).trans sum_const_zero
    rw [if_neg fun r => absurd r.1 (not_le.mpr q), zero_mul]
  · rw [if_neg q, show ∀ x : ℕ, Nat.shiftLeft x (Nat.mul (Nat.mul w n) c) = x * 2 ^ (w * n * c) from fun x => Nat.shiftLeft_eq _ _, sn_eq]
    push_cast
    rw [sum_mul]
    refine sum_congr rfl fun d _ => ?_
    rw [cond_blt]
    by_cases r : d < c
    · rw [if_pos r, if_neg fun z => absurd z.2 (not_le.mpr r)]; simp
    · rw [if_neg r, if_pos ⟨not_lt.mp q, not_lt.mp r⟩, show Nat.shiftLeft (f c d) (Nat.mul w d) = f c d * 2 ^ (w * d) from Nat.shiftLeft_eq _ _]
      push_cast; rw [mul_assoc, ← pow_add]; congr 2; ring
/-- **The common part of both tests.** `T`: the polynomial, `Z`: a further term. -/
theorem main_test {N u e t : ℕ} {L : List ℕ} (h : LOk w N u L) (hw : 2 ≤ w) (ht : t + 2 ≤ w) (hN : N = n * (n + 1) / 2) {M : List (Mat × Mat × ℕ)} {l : List Cd} (hM : List.Forall₂ (COk w n) M l)
    {T : ℕ → ℕ → ℤ} {Z : ℕ → ℕ → ℤ} {B1 B2 : ℕ} (hT : ∀ c < n, ∀ d < n, |T c d| ≤ B1) (hZ : ∀ c < n, ∀ d < n, |Z c d| ≤ B2) (hB : bdK w e B1 N u M B2 = true) {a b P Q : ℕ} (hab : a ≤ b) (hb : b < n)
    (eq : (P : ℤ) - Q = 2 ^ e * V2 w n (fun c d => if b ≤ c ∧ c ≤ d then T c d else 0) + 3 * 2 ^ (w - 2) * sel w n b - gp w n (gr w N u L) a b -
      (cl (fun A S => cp w n A S a b) M - cl (fun A S => cm w n A S a b) M) - V2 w n Z) (test : tst w n t b P Q = true) {c d : ℕ} (h1 : b ≤ c) (h2 : c ≤ d) (h3 : d < n) :
    |2 ^ e * T c d - g3v w n N u L a b c d - m6s l a b c d - Z c d| ≤ 2 ^ t := by
  have w0 := h.w0
  have eq' : (P : ℤ) - Q = V2 w n fun c d => (if b ≤ c ∧ c ≤ d then 2 ^ e * T c d - g3v w n N u L a b c d else 0) - m6s l a b c d - Z c d := by
    rw [eq, gp_eq h hw hN hab hb, sel_V2 w0, cl_eq w0 (hab.trans_lt hb) hb hM, V2_smul, V2_smul, V2_add, V2_sub, V2_sub, V2_sub]
    exact V2_congr fun c _ d _ => by split_ifs <;> ring
  have B : (2 : ℤ) ^ e * B1 + 3 * (N * (2 ^ (u - 1) * 2 ^ (u - 1))) + (cnB M + B2) ≤ 2 ^ (w - 2) := by
    have := ble_iff.mp hB
    rw [show Nat.shiftLeft B1 e = B1 * 2 ^ e from Nat.shiftLeft_eq _ _] at this
    have : B1 * 2 ^ e + 3 * (N * (2 ^ (u - 1) * 2 ^ (u - 1))) + (cnB M + B2) ≤ 2 ^ (w - 2) := this
    have : ((B1 * 2 ^ e + 3 * (N * (2 ^ (u - 1) * 2 ^ (u - 1))) + (cnB M + B2) : ℕ) : ℤ) ≤ ((2 ^ (w - 2) : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at this; linarith
  have key := tst_sound w0 ht eq' (fun c hc d hd => ?_) test h1 h2 h3
  · beta_reduce at key; rw [if_pos ⟨h1, h2⟩] at key; exact key
  · have p2 : (2 : ℤ) ^ (w - 1) = 2 * 2 ^ (w - 2) := by rw [← pow_succ']; congr 1; omega
    have p3 : (0 : ℤ) < 2 ^ (w - 2) := by positivity
    have a1 : |(if b ≤ c ∧ c ≤ d then 2 ^ e * T c d - g3v w n N u L a b c d else 0)| ≤ 2 ^ e * B1 + 3 * (N * (2 ^ (u - 1) * 2 ^ (u - 1))) := by
      split_ifs
      · refine (abs_sub _ _).trans (add_le_add ?_ (g3v_abs h a b c d))
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ e)]; exact mul_le_mul_of_nonneg_left (hT c hc d hd) (by positivity)
      · rw [abs_zero]; positivity
    have a2 := m6s_abs (hab.trans_lt hb) hb hc hd hM
    have a3 := hZ c hc d hd
    have b1 := abs_sub ((if b ≤ c ∧ c ≤ d then 2 ^ e * T c d - g3v w n N u L a b c d else 0) - m6s l a b c d) (Z c d)
    have b2 := abs_sub (if b ≤ c ∧ c ≤ d then 2 ^ e * T c d - g3v w n N u L a b c d else 0) (m6s l a b c d)
    linarith
end
end CAP.Quartic.V
