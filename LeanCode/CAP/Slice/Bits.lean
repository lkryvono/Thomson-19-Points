module

public import CAP.Slice.Kernel
public import CAP.Lanes.Ops
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Ring

/-! # The operations on blocks of planes: what they do with a bit -/

@[expose] public section
namespace CAP.Slice
open CAP CAP.Lanes

theorem frc_eq (e : ℕ) (f : ℕ → Bool) : frc e f = f e := by cases e <;> rfl
theorem tb_eq (x i : ℕ) : tb x i = x.testBit i := by
  show Nat.beq ((x >>> i) &&& 1) 1 = _
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  by_cases h : x / 2 ^ i % 2 = 1
  · rw [h]; simp
  · have : x / 2 ^ i % 2 = 0 := by omega
    rw [this]; exact (decide_eq_false (by decide)).symm

variable {K : ℕ}
theorem full_bit (K i : ℕ) : (full K).testBit i = decide (i < K) := by rw [full_eq, Nat.testBit_two_pow_sub_one]
theorem lor_bit (a b i : ℕ) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem land_bit (a b i : ℕ) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem xor_bit (a b i : ℕ) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem shr_bit (a k i : ℕ) : (Nat.shiftRight a k).testBit i = a.testBit (k + i) := Nat.testBit_shiftRight ..
theorem shl_bit (a k i : ℕ) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := Nat.testBit_shiftLeft ..
theorem shl_one (j : ℕ) : Nat.shiftLeft 1 j = 2 ^ j := by show 1 <<< j = _; rw [Nat.shiftLeft_eq, one_mul]
theorem lt_bit {a K i : ℕ} (h : a < 2 ^ K) (hi : K ≤ i) : a.testBit i = false := Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) hi))
theorem lt_of_bits {a K : ℕ} (h : ∀ i, K ≤ i → a.testBit i = false) : a < 2 ^ K := by
  by_contra! c
  obtain ⟨i, hi, t⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow c
  rw [h i hi] at t; cases t
theorem full_lt' (K : ℕ) : full K < 2 ^ K := full_lt K

/-! ### Blocks -/
/-- positions in blocks are unique -/
theorem blk {v w p q : ℕ} (hp : p < K) (hq : q < K) (h : K * v + p = K * w + q) : v = w ∧ p = q := by
  have k : 0 < K := by omega
  have h1 : (K * v + p) / K = v := by rw [Nat.mul_add_div k, Nat.div_eq_of_lt hp, add_zero]
  have h2 : (K * w + q) / K = w := by rw [Nat.mul_add_div k, Nat.div_eq_of_lt hq, add_zero]
  have e : v = w := by rw [← h1, h, h2]
  subst e; exact ⟨rfl, by omega⟩
theorem pl_bit (K X b i : ℕ) : (pl K X b).testBit i = (X.testBit (K * b + i) && decide (i < K)) := by
  unfold pl; rw [land_bit, shr_bit, full_bit]; rfl
theorem pl_lt (K X b : ℕ) : pl K X b < 2 ^ K := lt_of_bits fun i hi => by rw [pl_bit, decide_eq_false (by omega), Bool.and_false]
/-- a block of a number that is moved by `v` blocks -/
theorem shl_blk {P : ℕ} (hP : P < 2 ^ K) {v w p : ℕ} (hp : p < K) : (Nat.shiftLeft P (Nat.mul K w)).testBit (K * v + p) = (decide (v = w) && P.testBit p) := by
  rw [shl_bit]
  show (decide (K * w ≤ K * v + p) && P.testBit (K * v + p - K * w)) = _
  rcases lt_trichotomy v w with h | rfl | h
  · have : K * v + p < K * w := by
      calc K * v + p < K * v + K := by omega
        _ = K * (v + 1) := by ring
        _ ≤ K * w := Nat.mul_le_mul_left K h
    rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
  · simp
  · have : K * w + K ≤ K * v := by
      calc K * w + K = K * (w + 1) := by ring
        _ ≤ K * v := Nat.mul_le_mul_left K h
    rw [lt_bit hP (show K ≤ K * v + p - K * w by omega), decide_eq_false (show ¬v = w by omega), Bool.and_false, Bool.false_and]
theorem dbl_bit {X P n : ℕ} (h : ∀ v p, p < K → X.testBit (K * v + p) = (decide (v < 2 ^ n) && P.testBit p)) (v p : ℕ) (hp : p < K) :
    (dbl K X n).testBit (K * v + p) = (decide (v < 2 ^ (n + 1)) && P.testBit p) := by
  unfold dbl
  rw [lor_bit, h v p hp, shl_bit, shl_one]
  show (_ || (decide (K * 2 ^ n ≤ K * v + p) && X.testBit (K * v + p - K * 2 ^ n))) = _
  have k : 0 < K := by omega
  by_cases c : 2 ^ n ≤ v
  · have e : K * v + p - K * 2 ^ n = K * (v - 2 ^ n) + p := by rw [Nat.mul_sub]; have := Nat.mul_le_mul_left K c; omega
    have : K * 2 ^ n ≤ K * v + p := (Nat.mul_le_mul_left K c).trans (Nat.le_add_right _ _)
    rw [e, h _ p hp, decide_eq_true this, decide_eq_false (by omega), Bool.false_and, Bool.false_or, Bool.true_and]
    congr 1; exact decide_eq_decide.mpr (by rw [pow_succ]; omega)
  · have : ¬K * 2 ^ n ≤ K * v + p := by
      have : K * (v + 1) ≤ K * 2 ^ n := Nat.mul_le_mul_left K (by omega)
      rw [Nat.mul_add] at this; omega
    rw [decide_eq_false this, Bool.false_and, Bool.or_false, decide_eq_true (by omega), decide_eq_true (by rw [pow_succ]; omega)]
theorem rp_bit {P : ℕ} (hP : P < 2 ^ K) (v p : ℕ) (hp : p < K) : (rp K P).testBit (K * v + p) = (decide (v < 32) && P.testBit p) := by
  have h0 : ∀ v p, p < K → P.testBit (K * v + p) = (decide (v < 2 ^ 0) && P.testBit p) := fun v p hp => by
    rcases Nat.eq_zero_or_pos v with rfl | h
    · simp
    · rw [lt_bit hP (by have := Nat.mul_le_mul_left K h; omega), decide_eq_false (by rw [pow_zero]; omega), Bool.false_and]
  exact dbl_bit (dbl_bit (dbl_bit (dbl_bit (dbl_bit h0)))) v p hp
theorem hlv_bit (X j i : ℕ) : (hlv K X j).testBit i = ((X.testBit i || X.testBit (K * 2 ^ j + i)) && decide (i < K * 2 ^ j)) := by
  unfold hlv; rw [land_bit, lor_bit, shr_bit, full_bit, shl_one]; rfl
theorem hlv_ex {X j p : ℕ} (hp : p < K) : (∃ v < 2 ^ j, (hlv K X j).testBit (K * v + p) = true) ↔ ∃ v < 2 ^ (j + 1), X.testBit (K * v + p) = true := by
  have lt : ∀ v < 2 ^ j, K * v + p < K * 2 ^ j := fun v hv => by have := Nat.mul_le_mul_left K hv; rw [Nat.mul_succ] at this; omega
  constructor
  · rintro ⟨v, hv, h⟩
    rw [hlv_bit, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h.1 with h | h
    · exact ⟨v, by rw [pow_succ]; omega, h⟩
    · exact ⟨2 ^ j + v, by rw [pow_succ]; omega, by rw [Nat.mul_add, add_assoc]; exact h⟩
  · rintro ⟨v, hv, h⟩
    by_cases c : v < 2 ^ j
    · exact ⟨v, c, by rw [hlv_bit, h, decide_eq_true (lt v c)]; rfl⟩
    · have hv' : v - 2 ^ j < 2 ^ j := by rw [pow_succ] at hv; omega
      refine ⟨v - 2 ^ j, hv', ?_⟩
      have e : K * 2 ^ j + (K * (v - 2 ^ j) + p) = K * v + p := by
        rw [← add_assoc, ← Nat.mul_add, Nat.add_sub_cancel' (not_lt.mp c)]
      rw [hlv_bit, e, h, decide_eq_true (lt _ hv'), Bool.or_true]; rfl
theorem rd_bit {X p : ℕ} (hp : p < K) : (rd K X).testBit p = true ↔ ∃ v < 32, X.testBit (K * v + p) = true := by
  have h0 : ∀ Y : ℕ, Y.testBit p = true ↔ ∃ v < 2 ^ 0, Y.testBit (K * v + p) = true := fun Y =>
    ⟨fun h => ⟨0, by norm_num, (by simpa using h)⟩, fun ⟨v, hv, h⟩ => by
      rw [pow_zero] at hv
      obtain rfl : v = 0 := by omega
      simpa using h⟩
  unfold rd
  rw [h0, hlv_ex hp, hlv_ex hp, hlv_ex hp, hlv_ex hp, hlv_ex hp]; exact Iff.rfl
theorem rd_lt (X : ℕ) : rd K X < 2 ^ K := lt_of_bits fun i hi => by
  unfold rd; rw [hlv_bit, decide_eq_false (by rw [pow_zero]; omega), Bool.and_false]
theorem ors_eq {P a : ℕ} {f : ℕ → ℕ} (h : f 0 = 0) : ors P f a = Nat.lor a (f P) := by
  unfold ors
  cases e : Nat.beq P 0 with
  | false => rfl
  | true => rw [Nat.eq_of_beq_eq_true e, h]; exact (Nat.or_zero a).symm
theorem rp_zero : rp K 0 = 0 := by
  have h : ∀ j, dbl K 0 j = 0 := fun j => by unfold dbl; exact (Nat.zero_or _).trans (Nat.zero_shiftLeft _)
  unfold rp; simp only [h]

/-! ### Corners -/
/-- the number with the bits `T (K (o + b) + p)`, `b < 5` -/
def fd (K T o p : ℕ) : ℕ := (T.testBit (K * o + p)).toNat + 2 * (T.testBit (K * (o + 1) + p)).toNat + 4 * (T.testBit (K * (o + 2) + p)).toNat +
  8 * (T.testBit (K * (o + 3) + p)).toNat + 16 * (T.testBit (K * (o + 4) + p)).toNat
theorem fd_lt (K T o p : ℕ) : fd K T o p < 32 := by
  have h : ∀ b : Bool, b.toNat ≤ 1 := fun b => by cases b <;> decide
  unfold fd
  have := h (T.testBit (K * o + p)); have := h (T.testBit (K * (o + 1) + p)); have := h (T.testBit (K * (o + 2) + p))
  have := h (T.testBit (K * (o + 3) + p)); have := h (T.testBit (K * (o + 4) + p)); omega
theorem five : ∀ b0 b1 b2 b3 b4 : Bool, ∀ v < 32, ((b0 ^^ !v.testBit 0) && ((b1 ^^ !v.testBit 1) && ((b2 ^^ !v.testBit 2) && ((b3 ^^ !v.testBit 3) && (b4 ^^ !v.testBit 4))))) =
    decide (b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat = v) := by decide
theorem ms_bit (K v b i : ℕ) : (ms K v b).testBit i = (!v.testBit b && decide (i < K)) := by
  unfold ms; rw [tb_eq]
  cases v.testBit b
  · exact (full_bit K i).trans (Bool.true_and _).symm
  · exact Nat.zero_testBit i
theorem ov_bit (K T o : ℕ) {v : ℕ} (hv : v < 32) (i : ℕ) : (ov K T o v).testBit i = (decide (fd K T o i = v) && decide (i < K)) := by
  unfold ov
  simp only [land_bit, xor_bit, pl_bit, ms_bit]
  by_cases h : i < K
  · simp only [h, decide_true, Bool.and_true]
    exact five _ _ _ _ _ v hv
  · simp [h]
theorem ov_lt (K T o : ℕ) {v : ℕ} (hv : v < 32) : ov K T o v < 2 ^ K := lt_of_bits fun i hi => by rw [ov_bit K T o hv, decide_eq_false (by omega : ¬i < K), Bool.and_false]
theorem pk_bit {N : ℕ} (hN : N ≤ 32) (K T o v p : ℕ) (hp : p < K) : (pk N K T o).testBit (K * v + p) = decide (v < N ∧ fd K T o p = v) := by
  have key : ∀ n ≤ 32, (Nat.rec 0 (fun v a => ors (ov K T o v) (fun P => Nat.shiftLeft P (Nat.mul K v)) a) n : ℕ).testBit (K * v + p) = decide (v < n ∧ fd K T o p = v) := by
    intro n
    induction n with
    | zero => intro _; exact (Nat.zero_testBit _).trans (by simp)
    | succ n ih =>
      intro hn
      show (ors (ov K T o n) (fun P => Nat.shiftLeft P (Nat.mul K n)) (Nat.rec 0 (fun v a => ors (ov K T o v) (fun P => Nat.shiftLeft P (Nat.mul K v)) a) n)).testBit _ = _
      rw [ors_eq (f := fun P => Nat.shiftLeft P (Nat.mul K n)) (Nat.zero_shiftLeft _), lor_bit, ih (by omega), shl_blk (ov_lt K T o (by omega)) hp, ov_bit K T o (by omega), decide_eq_true hp, Bool.and_true,
        Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨by omega, h2⟩
        · exact ⟨by omega, h2.trans h1.symm⟩
      · rintro ⟨h1, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h | h
        · exact .inl ⟨h, h2⟩
        · exact .inr ⟨h, h2.trans h⟩
  exact key N hN

/-! ### Labels, sides, colours -/
section
variable {N : ℕ} (hN : N ≤ 32)
include hN
theorem lb_bit (K X T o p : ℕ) (hp : p < K) : (lb N K X T o).testBit p = true ↔ fd K T o p < N ∧ X.testBit (K * fd K T o p + p) = true := by
  unfold lb
  rw [rd_bit hp]
  simp only [land_bit, pk_bit hN K T o _ p hp, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨v, -, ⟨h1, h2⟩, h3⟩; rw [h2]; exact ⟨h1, h3⟩
  · rintro ⟨h1, h2⟩; exact ⟨_, fd_lt K T o p, ⟨h1, rfl⟩, h2⟩
theorem sd_bit (K X T o' o'' : ℕ) {v p : ℕ} (hv : v < 32) (hp : p < K) : (sd N K X T o' o'').testBit (K * v + p) = true ↔
    (v < N ∧ fd K T o' p = v) ∧ fd K T o'' p < N ∧ X.testBit (K * fd K T o'' p + p) = true := by
  unfold sd
  rw [land_bit, pk_bit hN K T o' v p hp, rp_bit (P := lb N K X T o'') (rd_lt _) v p hp, decide_eq_true hv, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, lb_bit hN K X T o'' p hp]
/-- The triangulation `p` has a triangle on the left of the edge from `i` to `v`, and the third vertex has the colour bit `X`. -/
def Lf (N K X : ℕ) (Ts : List ℕ) (p i v : ℕ) : Prop := ∃ T ∈ Ts, ∃ s ∈ [(0, 5, 10), (5, 10, 0), (10, 0, 5)], fd K T s.1 p = i ∧ fd K T s.2.1 p = v ∧ v < N ∧ fd K T s.2.2 p < N ∧
  X.testBit (K * fd K T s.2.2 p + p) = true
theorem rw_bit (K X : ℕ) {i : ℕ} (hi : i < 32) {v p : ℕ} (hv : v < 32) (hp : p < K) : ∀ Ts : List ℕ, (rw N K X i Ts).testBit (K * v + p) = true ↔ Lf N K X Ts p i v := by
  have one : ∀ T o o' o'', ∀ a : ℕ, (ors (ov K T o i) (fun P => Nat.land (rp K P) (sd N K X T o' o'')) a).testBit (K * v + p) = true ↔
      a.testBit (K * v + p) = true ∨ (fd K T o p = i ∧ fd K T o' p = v ∧ v < N ∧ fd K T o'' p < N ∧ X.testBit (K * fd K T o'' p + p) = true) := fun T o o' o'' a => by
    rw [ors_eq (f := fun P => Nat.land (rp K P) (sd N K X T o' o'')) (by rw [rp_zero]; exact Nat.zero_and _), lor_bit, land_bit, rp_bit (ov_lt K T o hi) v p hp, decide_eq_true hv, Bool.true_and,
      ov_bit K T o hi, decide_eq_true hp, Bool.and_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, sd_bit hN K X T o' o'' hv hp]
    tauto
  intro Ts
  induction Ts with
  | nil =>
    constructor
    · intro h; rw [show rw N K X i [] = 0 from rfl, Nat.zero_testBit] at h; cases h
    · rintro ⟨T, h, _⟩; exact absurd h List.not_mem_nil
  | cons T Ts ih =>
    show (ors (ov K T 0 i) (fun P => Nat.land (rp K P) (sd N K X T 5 10)) (ors (ov K T 5 i) (fun P => Nat.land (rp K P) (sd N K X T 10 0))
      (ors (ov K T 10 i) (fun P => Nat.land (rp K P) (sd N K X T 0 5)) (rw N K X i Ts)))).testBit _ = true ↔ _
    rw [one, one, one, ih]
    constructor
    · rintro (((⟨T', h, s, hs, r⟩ | r) | r) | r)
      · exact ⟨T', List.mem_cons_of_mem _ h, s, hs, r⟩
      · exact ⟨T, List.mem_cons_self .., (10, 0, 5), by simp, r⟩
      · exact ⟨T, List.mem_cons_self .., (5, 10, 0), by simp, r⟩
      · exact ⟨T, List.mem_cons_self .., (0, 5, 10), by simp, r⟩
    · rintro ⟨T', h, s, hs, r⟩
      rcases List.mem_cons.mp h with rfl | h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl
        · exact .inr r
        · exact .inl (.inr r)
        · exact .inl (.inl (.inr r))
      · exact .inl (.inl (.inl ⟨T', h, s, hs, r⟩))
end
theorem rws_len (N K X : ℕ) (Ts : List ℕ) (n i : ℕ) : (rws N K X Ts n i).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => exact congrArg (· + 1) (ih (i + 1))
theorem rws_get (N K X : ℕ) (Ts : List ℕ) (n i k : ℕ) (h : k < n) : (rws N K X Ts n i).getD k 0 = rw N K X (i + k) Ts := by
  induction n generalizing i k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => refine (ih (i + 1) k (by omega)).trans ?_; rw [Nat.add_right_comm]; rfl
theorem frL_eq (l : List ℕ) (f : List ℕ → Bool) : frL l f = f l := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => show frc a (fun a => frL l fun l => f (a :: l)) = _; rw [frc_eq, ih]
theorem rsl_bit (K T o : ℕ) {v p : ℕ} (hv : v < 32) (hp : p < K) : ∀ (E : List ℕ) (i : ℕ), i + E.length ≤ 32 →
    ((rsl K T o E i).testBit (K * v + p) = true ↔ ∃ k < E.length, fd K T o p = i + k ∧ (E.getD k 0).testBit (K * v + p) = true) := by
  intro E
  induction E with
  | nil =>
    intro i _
    constructor
    · intro h; rw [show rsl K T o [] i = 0 from rfl, Nat.zero_testBit] at h; cases h
    · rintro ⟨k, h, _⟩; exact absurd h (Nat.not_lt_zero _)
  | cons R E ih =>
    intro i hi
    rw [List.length_cons] at hi
    show (ors (ov K T o i) (fun P => Nat.land (rp K P) R) (rsl K T o E (i + 1))).testBit _ = true ↔ _
    rw [ors_eq (f := fun P => Nat.land (rp K P) R) (by rw [rp_zero]; exact Nat.zero_and _), lor_bit, land_bit, rp_bit (ov_lt K T o (by omega)) v p hp, decide_eq_true hv, Bool.true_and,
      ov_bit K T o (by omega), decide_eq_true hp, Bool.and_true, Bool.or_eq_true, ih (i + 1) (by omega), Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro (⟨k, h1, h2, h3⟩ | ⟨h1, h2⟩)
      · exact ⟨k + 1, by simpa using h1, by omega, by simpa using h3⟩
      · exact ⟨0, by simp, h1, by simpa using h2⟩
    · rintro ⟨k, h1, h2, h3⟩
      cases k with
      | zero => exact .inr ⟨h2, by simpa using h3⟩
      | succ k => exact .inl ⟨k, by simpa using h1, by omega, by simpa using h3⟩
/-- **The colour behind a side.** -/
theorem bh_bit {N : ℕ} (hN : N ≤ 32) (K X : ℕ) (Ts : List ℕ) (T o o' : ℕ) {p : ℕ} (hp : p < K) (h1 : fd K T o p < N) (h2 : fd K T o' p < N) :
    (bh N K (rws N K X Ts N 0) T o o').testBit p = true ↔ Lf N K X Ts p (fd K T o' p) (fd K T o p) := by
  unfold bh
  rw [rd_bit hp]
  simp only [land_bit, pk_bit hN K T o _ p hp, Bool.and_eq_true, decide_eq_true_eq]
  have key : ∀ v < 32, ((rsl K T o' (rws N K X Ts N 0) 0).testBit (K * v + p) = true ↔ Lf N K X Ts p (fd K T o' p) v) := fun v hv => by
    rw [rsl_bit K T o' hv hp _ 0 (by rw [rws_len]; omega), rws_len]
    constructor
    · rintro ⟨k, k1, k2, k3⟩
      rw [rws_get N K X Ts N 0 k k1, zero_add, rw_bit hN K X (by omega) hv hp] at k3
      rw [k2, zero_add]; exact k3
    · intro h
      exact ⟨_, h2, (zero_add _).symm, by rw [rws_get N K X Ts N 0 _ h2, zero_add, rw_bit hN K X (by omega) hv hp]; exact h⟩
  constructor
  · rintro ⟨v, hv, ⟨-, e⟩, h⟩; rw [e]; exact (key v hv).mp h
  · intro h; exact ⟨_, fd_lt K T o p, ⟨h1, rfl⟩, (key _ (fd_lt K T o p)).mpr h⟩
theorem bh_lt (N K : ℕ) (E : List ℕ) (T o o' : ℕ) : bh N K E T o o' < 2 ^ K := rd_lt _
theorem lb_lt (N K X T o : ℕ) : lb N K X T o < 2 ^ K := rd_lt _
end CAP.Slice
