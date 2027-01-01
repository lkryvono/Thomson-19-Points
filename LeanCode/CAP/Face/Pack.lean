module

public import Mathlib.Tactic
public import Mathlib.Data.Nat.Bitwise

/-! # Packed vectors in a base `b`

`pk b n f = f 0 + f 1 b + … + f (n-1) b^(n-1)`. Sums and multiples of packed vectors are packed vectors as identities between
numbers; no bound for the entries is needed. Bounds are used only when entries are read. -/

@[expose] public section
namespace CAP.Face

def pk (b : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => f 0 + b * pk b n fun i => f (i + 1)

section
variable {b n : ℕ} {f g : ℕ → ℕ}

theorem pk_congr (h : ∀ i < n, f i = g i) : pk b n f = pk b n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [pk]; rw [h 0 (by omega), ih fun i hi => h (i+1) (by omega)]
theorem pk_add (b n : ℕ) (f g : ℕ → ℕ) : pk b n f + pk b n g = pk b n fun i => f i + g i := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [pk]; rw [← ih]; ring
theorem pk_mul (b n c : ℕ) (f : ℕ → ℕ) : c * pk b n f = pk b n fun i => c * f i := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [pk]; rw [← ih]; ring
theorem pk_zero (b n : ℕ) : pk b n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pk]; rw [ih]; rfl
theorem pk_append (b n m : ℕ) (f : ℕ → ℕ) : pk b (n + m) f = pk b n f + b ^ n * pk b m fun i => f (n + i) := by
  induction n generalizing f with
  | zero => simp [pk]
  | succ n ih =>
    rw [show n + 1 + m = (n + m) + 1 by ring]
    simp only [pk]
    rw [ih, pow_succ]
    have : (fun i => f (n + i + 1)) = fun i => f (n + 1 + i) := funext fun i => by congr 1; ring
    rw [this]; ring
/-- Entries that vanish at the end do not count. -/
theorem pk_extend {m : ℕ} (h : ∀ i, n ≤ i → f i = 0) (hm : n ≤ m) : pk b m f = pk b n f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pk_append, pk_congr (g := fun _ => 0) (n := k) fun i _ => h _ (by omega), pk_zero, mul_zero, add_zero]
/-- A matrix of `m` rows with `n` entries. -/
theorem pk_rows (b n m : ℕ) (hn : 0 < n) (F : ℕ → ℕ → ℕ) :
    pk (b ^ n) m (fun j => pk b n (F j)) = pk b (n * m) fun t => F (t / n) (t % n) := by
  induction m generalizing F with
  | zero => rfl
  | succ m ih =>
    rw [show n * (m + 1) = n + n * m by ring, pk_append b n (n * m), show pk (b ^ n) (m + 1) (fun j => pk b n (F j)) =
      pk b n (F 0) + b ^ n * pk (b ^ n) m fun j => pk b n (F (j + 1)) from rfl, ih fun j => F (j + 1)]
    congr 1
    · exact pk_congr fun i hi => by rw [Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
    · congr 1
      exact pk_congr fun i _ => by rw [Nat.add_div_left _ hn, Nat.add_mod_left]
/-- The same row in all rows. -/
theorem pk_same_row (b n m : ℕ) (hn : 0 < n) (f : ℕ → ℕ) :
    pk b n f * pk (b ^ n) m (fun _ => 1) = pk b (n * m) fun t => f (t % n) := by
  rw [mul_comm, mul_comm (pk (b ^ n) m _), pk_mul, ← pk_rows b n m hn fun _ => f]
  exact pk_congr fun i _ => by simp
/-- The same entry in a whole row. -/
theorem pk_same_col (b n m : ℕ) (hn : 0 < n) (f : ℕ → ℕ) :
    pk (b ^ n) m f * pk b n (fun _ => 1) = pk b (n * m) fun t => f (t / n) := by
  rw [mul_comm, pk_mul, ← pk_rows b n m hn fun j _ => f j]
  exact pk_congr fun i _ => by rw [mul_comm, pk_mul]; simp

/-- the entry `i` of a number -/
def dg (b T i : ℕ) : ℕ := T / b ^ i % b
theorem dg_lt (hb : 0 < b) (T i : ℕ) : dg b T i < b := Nat.mod_lt _ hb
theorem dg_succ (b T i : ℕ) : dg b T (i + 1) = dg b (T / b) i := by
  unfold dg; rw [pow_succ', Nat.div_div_eq_div_mul]
theorem pk_dg {T : ℕ} (h : T < b ^ n) : pk b n (dg b T) = T := by
  induction n generalizing T with
  | zero => simp only [pow_zero, Nat.lt_one_iff] at h; simp [pk, h]
  | succ n ih =>
    have e : (fun i => dg b T (i + 1)) = dg b (T / b) := funext (dg_succ b T)
    simp only [pk]
    rw [e, ih (Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at h))]
    unfold dg
    rw [pow_zero, Nat.div_one]
    exact Nat.mod_add_div ..
theorem dg_pk (h : ∀ i < n, f i < b) {i : ℕ} (hi : i < n) : dg b (pk b n f) i = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    have h0 := h 0 (by omega)
    cases i with
    | zero => unfold dg; simp only [pk, pow_zero, Nat.div_one]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    | succ i =>
      rw [dg_succ]; simp only [pk]
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h0, zero_add]
      exact ih (f := fun i => f (i + 1)) (fun i hi => h (i + 1) (by omega)) (by omega)
theorem pk_lt (h : ∀ i < n, f i < b) : pk b n f < b ^ n := by
  induction n generalizing f with
  | zero => simp [pk]
  | succ n ih =>
    simp only [pk, pow_succ']
    have h0 := h 0 (by omega)
    have := ih (f := fun i => f (i + 1)) fun i hi => h (i + 1) (by omega)
    calc f 0 + b * pk b n (fun i => f (i + 1)) < b + b * pk b n fun i => f (i + 1) := by omega
      _ = b * (pk b n (fun i => f (i + 1)) + 1) := by ring
      _ ≤ b * b ^ n := Nat.mul_le_mul_left _ this
end

/-! ### Bit operations -/
section
variable {w n : ℕ}
theorem pk_land {f g : ℕ → ℕ} (hf : ∀ i < n, f i < 2 ^ w) (hg : ∀ i < n, g i < 2 ^ w) :
    pk (2 ^ w) n f &&& pk (2 ^ w) n g = pk (2 ^ w) n fun i => f i &&& g i := by
  induction n generalizing f g with
  | zero => simp [pk]
  | succ n ih =>
    have f0 := hf 0 (by omega)
    have g0 := hg 0 (by omega)
    have := ih (f := fun i => f (i + 1)) (g := fun i => g (i + 1)) (fun i hi => hf (i+1) (by omega)) fun i hi => hg (i+1) (by omega)
    simp only [pk]
    rw [← this]
    generalize pk (2 ^ w) n (fun i => f (i + 1)) = F
    generalize pk (2 ^ w) n (fun i => g (i + 1)) = G
    have e : ∀ a A : ℕ, a < 2 ^ w → (a + 2 ^ w * A) % 2 ^ w = a ∧ (a + 2 ^ w * A) / 2 ^ w = A := fun a A h =>
      ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h], by rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h, zero_add]⟩
    have l : (f 0 &&& g 0) < 2 ^ w := lt_of_le_of_lt Nat.and_le_left f0
    rw [← Nat.mod_add_div ((f 0 + 2 ^ w * F) &&& (g 0 + 2 ^ w * G)) (2 ^ w), Nat.and_mod_two_pow, Nat.and_div_two_pow,
      (e _ F f0).1, (e _ F f0).2, (e _ G g0).1, (e _ G g0).2]

/-- **The test of all lanes**: the highest bits of the first `n` lanes are set. -/
theorem top_test {f : ℕ → ℕ} (hw : 0 < w) (h : ∀ i < n, f i < 2 ^ w)
    (t : pk (2 ^ w) n (fun _ => 2 ^ (w - 1)) &&& pk (2 ^ w) n f = pk (2 ^ w) n fun _ => 2 ^ (w - 1)) :
    ∀ i < n, 2 ^ (w - 1) ≤ f i := by
  have p : 2 ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  rw [pk_land (fun _ _ => p) h] at t
  intro i hi
  have := congrArg (fun T => dg (2 ^ w) T i) t
  have this : dg _ _ i = dg _ _ i := this
  rw [dg_pk (fun j hj => lt_of_le_of_lt Nat.and_le_left p) hi, dg_pk (fun _ _ => p) hi] at this
  rw [← this]; exact Nat.and_le_right

/-- **From a row to a column**: the entries of `f` are repeated with the period `N - 1`, and a mask selects the entry `j` of the copy `j`. -/
theorem pk_spread {N m : ℕ} {f : ℕ → ℕ} (hw : 0 < w) (hN : 1 < N) (hm : m < N) (hf : ∀ i < m, f i < 2 ^ w) (h0 : ∀ i, m ≤ i → f i = 0) :
    (pk (2 ^ w) (N - 1) f * pk ((2 ^ w) ^ (N - 1)) (N + 1) (fun _ => 1)) &&&
        pk (2 ^ w) ((N - 1) * (N + 1)) (fun t => if t % N = 0 ∧ t / N < m then 2 ^ w - 1 else 0) =
      pk ((2 ^ w) ^ N) m f := by
  have p1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have lt : ∀ i, f i < 2 ^ w := fun i => by
    rcases lt_or_ge i m with h | h
    · exact hf i h
    · rw [h0 i h]; omega
  rw [pk_same_row _ _ _ (by omega), pk_land (fun _ _ => lt _) (fun i _ => by split_ifs <;> omega)]
  have A : pk (2 ^ w) ((N - 1) * (N + 1)) (fun i => f (i % (N - 1)) &&& if i % N = 0 ∧ i / N < m then 2 ^ w - 1 else 0) =
      pk (2 ^ w) ((N - 1) * (N + 1)) fun i => if i % N = 0 ∧ i / N < m then f (i / N) else 0 := by
    refine pk_congr fun i _ => ?_
    split_ifs with h
    · have e : i % (N - 1) = i / N := by
        obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero h.1
        rw [Nat.mul_div_cancel_left _ (by omega)] at h ⊢
        obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
        rw [Nat.add_sub_cancel, show (M + 1) * k = k + M * k by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [e, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (lt _)]
    · exact Nat.and_zero _
  rw [A]
  -- rows with one entry
  have B : pk ((2 ^ w) ^ N) m f = pk (2 ^ w) (N * m) fun t => if t % N = 0 then f (t / N) else 0 := by
    rw [← pk_rows (2 ^ w) N m (by omega) fun j k => if k = 0 then f j else 0]
    refine pk_congr fun j _ => ?_
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    simp [pk, pk_zero]
  have L : N * m ≤ (N - 1) * (N + 1) := by
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have : m ≤ M := by omega
    nlinarith
  rw [B, pk_extend (n := N * m) (fun i hi => ?_) L]
  · refine pk_congr fun i hi => ?_
    have : i / N < m := Nat.div_lt_of_lt_mul hi
    simp [this]
  · have : ¬ i / N < m := by rw [not_lt]; exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [mul_comm])
    simp [this]
end
end CAP.Face
