module

public import CAP.Quartic.VecMat

/-!
# The Gram matrix `L Lᵀ` in lanes

`lw` are the entries of the factor, `gg` those of the product. `gr_slot`: the lanes of the rows; `gp_eq`: the three pairings for the first two indices.
-/

@[expose] public section
namespace CAP.Quartic.V
open Finset CAP CAP.Slab.K CAP.Quartic.K

/-- the column `k` -/
def cL (L : List ℕ) (k : ℕ) : ℕ := L.getD k 0
/-- the entry of the factor -/
noncomputable def lw (w u : ℕ) (L : List ℕ) (i k : ℕ) : ℤ := if k ≤ i then (slot w (cL L k) (i - k) : ℤ) - 2 ^ (u - 1) else 0
/-- the entry of `L Lᵀ` -/
noncomputable def gg (w N u : ℕ) (L : List ℕ) (i j : ℕ) : ℤ := ∑ k ∈ range N, lw w u L i k * lw w u L j k
theorem gg_comm (w N u : ℕ) (L : List ℕ) (i j : ℕ) : gg w N u L j i = gg w N u L i j := sum_congr rfl fun _ _ => mul_comm _ _

section
variable {w N u : ℕ} {L : List ℕ}
/-- the columns have small lanes -/
theorem lsK_sound (hw : 0 < w) (hu : u ≤ w) : ∀ {L : List ℕ} {N : ℕ}, lsK w N u L = true → ∀ k < L.length, cL L k < 2 ^ (w * (N - k)) ∧ ∀ q, slot w (cL L k) q < 2 ^ u
  | [], _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | C :: L, N, h, k, hk => by
    obtain ⟨h1, h2⟩ := and_iff.mp h
    cases k with
    | succ k =>
      have := lsK_sound hw hu h2 k (Nat.lt_of_succ_lt_succ hk)
      rw [show Nat.pred N - k = N - (k + 1) by show N - 1 - k = _; omega] at this
      exact this
    | zero =>
      show C < 2 ^ (w * N) ∧ ∀ q, slot w C q < 2 ^ u
      have h1 : C &&& ((2 ^ u - 1) * on w 1 N) = C := beq_iff.mp h1
      have pu := Nat.two_pow_pos u
      have uw : 2 ^ u ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hu
      have o : on w 1 N = packSum w N fun _ => 1 := by rw [on_eq (by omega)]; unfold packSum; exact sum_congr rfl fun d _ => by rw [mul_one, one_mul]
      have b : (2 ^ u - 1) * on w 1 N < 2 ^ (w * N) := by rw [o, ← packSum_mul]; exact packSum_lt w N _ fun j _ => by omega
      have l : C < 2 ^ (w * N) := by rw [← h1]; exact lt_of_le_of_lt Nat.and_le_right b
      refine ⟨l, fun q => ?_⟩
      rcases lt_or_ge q N with hq | hq
      · have e := h1
        rw [o, ← packSum_mul, ← packSum_slot w N C l, packSum_and w N _ _ (fun j _ => slot_lt w C j) (fun j _ => by omega)] at e
        have := packSum_injective w N _ _ (fun j _ => lt_of_le_of_lt Nat.and_le_left (slot_lt w C j)) (fun j _ => slot_lt w C j) e q hq
        rw [← this]
        exact lt_of_le_of_lt Nat.and_le_right (by omega)
      · rw [slot_eq, Nat.div_eq_of_lt (l.trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left w hq))), Nat.zero_mod]; exact pu
/-- the lanes from `j` on -/
theorem shr_eq (X j : ℕ) : Nat.shiftRight X (Nat.mul w j) = X / 2 ^ (w * j) := Nat.shiftRight_eq_div_pow _ _
theorem fp_eq : ∀ (L : List ℕ) (j : ℕ), j ≤ L.length → fp w L j = ∑ k ∈ range j, cL L k / 2 ^ (w * (j - 1 - k)) % 2 ^ w * (cL L k / 2 ^ (w * (j - 1 - k)))
  | [], 0, _ => rfl
  | C :: L, 0, _ => rfl
  | C :: L, j + 1, h => by
    show fp w L j + (Nat.shiftRight C (Nat.mul w j) % 2 ^ w) * Nat.shiftRight C (Nat.mul w j) = _
    rw [sum_range_succ', fp_eq L j (Nat.le_of_succ_le_succ h), shr_eq]
    congr 1
    exact sum_congr rfl fun k hk => by
      have hk := mem_range.mp hk
      rw [show j + 1 - 1 - (k + 1) = j - 1 - k by omega]; rfl
theorem fs_eq : ∀ (L : List ℕ) (j : ℕ), j ≤ L.length → fs w L j = ∑ k ∈ range j, cL L k / 2 ^ (w * (j - 1 - k))
  | [], 0, _ => rfl
  | C :: L, 0, _ => rfl
  | C :: L, j + 1, h => by
    show fs w L j + Nat.shiftRight C (Nat.mul w j) = _
    rw [sum_range_succ', fs_eq L j (Nat.le_of_succ_le_succ h), shr_eq]
    congr 1
    exact sum_congr rfl fun k hk => by
      have hk := mem_range.mp hk
      rw [show j + 1 - 1 - (k + 1) = j - 1 - k by omega]; rfl

/-- what the lengths and the bounds give -/
structure LOk (w N u : ℕ) (L : List ℕ) : Prop where
  w0 : 0 < w
  u0 : 0 < u
  uw : u ≤ w
  len : L.length = N
  ls : lsK w N u L = true
  bd : 4 * (N * (2 ^ (u - 1) * 2 ^ (u - 1))) < 2 ^ w
theorem lw_abs (h : LOk w N u L) (i k : ℕ) (hk : k < N) : |lw w u L i k| ≤ 2 ^ (u - 1) := by
  unfold lw; split_ifs with q
  · have a := (lsK_sound h.w0 h.uw h.ls k (by rw [h.len]; exact hk)).2 (i - k)
    have e : (2 : ℕ) ^ u = 2 * 2 ^ (u - 1) := two_pow_pred h.u0
    have a : ((slot w (cL L k) (i - k) : ℕ) : ℤ) < 2 * 2 ^ (u - 1) := by rw [e] at a; exact_mod_cast a
    rw [abs_le]; constructor <;> have := Int.natCast_nonneg (slot w (cL L k) (i - k)) <;> linarith
  · rw [abs_zero]; positivity
theorem gg_abs (h : LOk w N u L) (i j : ℕ) : |gg w N u L i j| ≤ N * (2 ^ (u - 1) * 2 ^ (u - 1)) := by
  unfold gg
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _k ∈ range N, (2 : ℤ) ^ (u - 1) * 2 ^ (u - 1) := sum_le_sum fun k hk => by
        rw [abs_mul]; exact mul_le_mul (lw_abs h i k (mem_range.mp hk)) (lw_abs h j k (mem_range.mp hk)) (abs_nonneg _) (by positivity)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
/-- **A row of the Gram matrix.** -/
theorem gr_eq (h : LOk w N u L) (hw : 2 ≤ w) {i : ℕ} (hi : i < N) : (gr w N u L i : ℤ) = ∑ q ∈ range (N - i), (gg w N u L i (i + q) + 2 ^ (w - 2)) * 2 ^ (w * q) := by
  have hl : i + 1 ≤ L.length := by rw [h.len]; exact hi
  have om : (4 : ℤ) * 2 ^ (w - 2) = 2 ^ w := by rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  have bd : (4 : ℤ) * (N * (2 ^ (u - 1) * 2 ^ (u - 1))) < 2 ^ w := by exact_mod_cast h.bd
  -- the columns from the lane of the row on
  have col : ∀ k ∈ range (i + 1), ((cL L k / 2 ^ (w * (i + 1 - 1 - k)) : ℕ) : ℤ) = ∑ q ∈ range (N - i), (lw w u L (i + q) k + 2 ^ (u - 1)) * 2 ^ (w * q) := fun k hk => by
    have hk := mem_range.mp hk
    have a := lsK_sound h.w0 h.uw h.ls k (by omega)
    have b : cL L k / 2 ^ (w * (i - k)) < 2 ^ (w * (N - i)) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, ← Nat.mul_add, show N - i + (i - k) = N - k by omega]; exact a.1
    rw [show i + 1 - 1 - k = i - k by omega, ← packSum_slot w (N - i) _ b]
    unfold packSum; push_cast
    refine sum_congr rfl fun q _ => ?_
    rw [slot_div]; unfold lw
    rw [if_pos (show k ≤ i + q by omega), show i + q - k = i - k + q by omega]; ring
  have fst : ∀ k ∈ range (i + 1), ((cL L k / 2 ^ (w * (i + 1 - 1 - k)) % 2 ^ w : ℕ) : ℤ) = lw w u L i k + 2 ^ (u - 1) := fun k hk => by
    have hk := mem_range.mp hk
    unfold lw
    rw [if_pos (show k ≤ i by omega), slot_eq, show i + 1 - 1 - k = i - k by omega]; push_cast; ring
  have cut : ∀ f : ℕ → ℤ, (∀ k, i < k → f k = 0) → ∑ k ∈ range N, f k = ∑ k ∈ range (i + 1), f k := fun f hf => by
    symm; refine sum_subset (fun k hk => mem_range.mpr ((mem_range.mp hk).trans_le hi)) fun k _ hk => hf k (by have := mt mem_range.mpr hk; omega)
  have ggi : ∀ q, gg w N u L i (i + q) = ∑ k ∈ range (i + 1), lw w u L i k * lw w u L (i + q) k := fun q => by
    unfold gg; refine cut _ fun k hk => ?_
    unfold lw; rw [if_neg (show ¬k ≤ i by omega), zero_mul]
  -- the sum of the first lanes
  have T : ((fs w L (i + 1) % 2 ^ w : ℕ) : ℤ) = ∑ k ∈ range (i + 1), (lw w u L i k + 2 ^ (u - 1)) := by
    have a : fs w L (i + 1) % 2 ^ w = ∑ k ∈ range (i + 1), cL L k / 2 ^ (w * (i + 1 - 1 - k)) % 2 ^ w := by
      rw [fs_eq L (i + 1) hl, sum_nat_mod]
      refine Nat.mod_eq_of_lt ?_
      have : ((∑ k ∈ range (i + 1), cL L k / 2 ^ (w * (i + 1 - 1 - k)) % 2 ^ w : ℕ) : ℤ) < 2 ^ w := by
        push_cast
        calc _ ≤ ∑ _k ∈ range (i + 1), (2 : ℤ) * (2 ^ (u - 1) * 2 ^ (u - 1)) := sum_le_sum fun k hk => by
              have f := fst k hk
              push_cast at f
              rw [f]
              have a := (abs_le.mp (lw_abs h i k (lt_of_lt_of_le (mem_range.mp hk) hi))).2
              have p : (1 : ℤ) ≤ 2 ^ (u - 1) := one_le_pow₀ (by norm_num)
              nlinarith
          _ = (i + 1) * (2 * (2 ^ (u - 1) * 2 ^ (u - 1))) := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
          _ ≤ N * (2 * (2 ^ (u - 1) * 2 ^ (u - 1))) := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by positivity)
          _ < 2 ^ w := by nlinarith [show (0 : ℤ) ≤ N * (2 ^ (u - 1) * 2 ^ (u - 1)) by positivity]
      exact_mod_cast this
    rw [a, Nat.cast_sum]; exact sum_congr rfl fst
  unfold gr
  refine sub_cast (P := fp w L (i + 1) + (2 ^ (w - 2) + (i + 1) * (2 ^ (u - 1) * 2 ^ (u - 1))) * on w 1 (N - i))
    (Q := 2 ^ (u - 1) * (fs w L (i + 1) + fs w L (i + 1) % 2 ^ w * on w 1 (N - i))) ?_ (sum_nonneg fun q _ => mul_nonneg ?_ (by positivity))
  · have S : (fs w L (i + 1) : ℤ) = ∑ q ∈ range (N - i), (∑ k ∈ range (i + 1), (lw w u L (i + q) k + 2 ^ (u - 1))) * 2 ^ (w * q) := by
      rw [fs_eq L (i + 1) hl, Nat.cast_sum, sum_congr rfl col, sum_comm]
      exact sum_congr rfl fun q _ => (sum_mul _ _ _).symm
    have P : (fp w L (i + 1) : ℤ) = ∑ q ∈ range (N - i), (∑ k ∈ range (i + 1), (lw w u L i k + 2 ^ (u - 1)) * (lw w u L (i + q) k + 2 ^ (u - 1))) * 2 ^ (w * q) := by
      rw [fp_eq L (i + 1) hl, Nat.cast_sum]
      simp only [sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun k hk => ?_
      rw [Nat.cast_mul, fst k hk, col k hk, mul_sum]
      exact sum_congr rfl fun q _ => by ring
    have O : (on w 1 (N - i) : ℤ) = ∑ q ∈ range (N - i), 2 ^ (w * q) := by rw [on1 h.w0]; exact sum_congr rfl fun _ _ => one_mul _
    push_cast at T ⊢
    rw [P, T, S, O, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun q _ => ?_
    have := off_sum (2 ^ (u - 1)) (lw w u L i) (lw w u L (i + q)) (i + 1)
    push_cast at this
    rw [ggi]
    have e : ∑ k ∈ range (i + 1), lw w u L i k * lw w u L (i + q) k = ∑ k ∈ range (i + 1), (lw w u L i k + 2 ^ (u - 1)) * (lw w u L (i + q) k + 2 ^ (u - 1)) + 2 * (i + 1) * (2 ^ (u - 1) * 2 ^ (u - 1)) -
        2 ^ (u - 1) * (∑ k ∈ range (i + 1), (lw w u L (i + q) k + 2 ^ (u - 1)) + ∑ k ∈ range (i + 1), (lw w u L i k + 2 ^ (u - 1))) - (i + 1) * (2 ^ (u - 1) * 2 ^ (u - 1)) := by rw [this]; ring
    rw [e]; ring
  · have := (abs_le.mp (gg_abs h i (i + q))).1; linarith
/-- the lanes of a row -/
theorem gr_slot (h : LOk w N u L) (hw : 2 ≤ w) {i j : ℕ} (hij : i ≤ j) (hj : j < N) : (slot w (gr w N u L i) (j - i) : ℤ) = gg w N u L i j + 2 ^ (w - 2) := by
  have om : (4 : ℤ) * 2 ^ (w - 2) = 2 ^ w := by rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  have bd : (4 : ℤ) * (N * (2 ^ (u - 1) * 2 ^ (u - 1))) < 2 ^ w := by exact_mod_cast h.bd
  have p : ∀ q, 0 ≤ gg w N u L i (i + q) + 2 ^ (w - 2) := fun q => by have := (abs_le.mp (gg_abs h i (i + q))).1; linarith
  have t : gr w N u L i = packSum w (N - i) fun q => (gg w N u L i (i + q) + 2 ^ (w - 2)).toNat := by
    have a := gr_eq h hw (hij.trans_lt hj)
    have : ((gr w N u L i : ℕ) : ℤ) = (packSum w (N - i) fun q => (gg w N u L i (i + q) + 2 ^ (w - 2)).toNat : ℕ) := by
      rw [a]; unfold packSum; push_cast
      exact sum_congr rfl fun q _ => by rw [Int.toNat_of_nonneg (p q)]
    exact_mod_cast this
  rw [t, slot_packSum w (N - i) _ (fun q _ => ?_) (j - i) (by omega), Int.toNat_of_nonneg (p _), show i + (j - i) = j by omega]
  have : ((gg w N u L i (i + q) + 2 ^ (w - 2)).toNat : ℤ) < 2 ^ w := by
    rw [Int.toNat_of_nonneg (p q)]; have := (abs_le.mp (gg_abs h i (i + q))).2; have p0 : (0 : ℤ) < 2 ^ w := by positivity
    linarith
  exact_mod_cast this
theorem cut_eq (hw : 0 < w) (X j m : ℕ) : cut w X j m = ∑ e ∈ range m, slot w X (j + e) * 2 ^ (w * e) := by
  show Nat.shiftRight X (Nat.mul w j) % 2 ^ (w * m) = _
  rw [shr_eq, ← packSum_slot w m (X / 2 ^ (w * j) % 2 ^ (w * m)) (Nat.mod_lt _ (Nat.two_pow_pos _))]
  unfold packSum
  exact sum_congr rfl fun e he => by rw [slot_mod _ _ _ _ (mem_range.mp he), slot_div]
end

/-! ### The numbers of the products -/
section
variable {n a b c d : ℕ}
theorem rx_two (n a b : ℕ) (h : a < n) : 2 * rx n a b = 2 * (a * n) - a * (a + 1) + 2 * b := by
  show 2 * (a * n - a * (a + 1) / 2 + b) = _
  have e : 2 * (a * (a + 1) / 2) = a * (a + 1) := Nat.mul_div_cancel' (Nat.even_mul_succ_self a).two_dvd
  have : a * (a + 1) ≤ a * n := Nat.mul_le_mul_left a h
  omega
theorem rx_step (a : ℕ) (e : ℕ) (b : ℕ) : rx n a (b + e) = rx n a b + e := by
  show a * n - a * (a + 1) / 2 + (b + e) = a * n - a * (a + 1) / 2 + b + e; omega
/-- the numbers grow with the first index -/
theorem rx_next (h : a + 1 < n) (hb : b < n) : rx n a b < rx n (a + 1) (a + 1) := by
  have e1 := rx_two n a b (by omega)
  have e2 := rx_two n (a + 1) (a + 1) h
  have h1 : a * (a + 1) ≤ a * n := Nat.mul_le_mul_left a (by omega)
  have h2 : (a + 1) * n = a * n + n := by ring
  have h3 : (a + 1) * (a + 1 + 1) = a * (a + 1) + 2 * (a + 1) := by ring
  rw [h2, h3] at e2
  omega
theorem rx_mono1 (hac : a < c) (hc : c < n) (hb : b < n) : rx n a b < rx n c c := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hac
  induction k with
  | zero => exact rx_next hc hb
  | succ k ih =>
    have := ih (by omega) (by omega)
    exact this.trans (rx_next (a := a + k + 1) (b := a + k + 1) hc (by omega))
theorem rx_le (h1 : a < c ∨ a = c ∧ b ≤ d) (hb : b < n) (hc : c ≤ d) (hd : d < n) : rx n a b ≤ rx n c d := by
  rcases h1 with h1 | ⟨rfl, h1⟩
  · have := rx_mono1 h1 (hc.trans_lt hd) hb
    have e := rx_step (n := n) c (d - c) c
    rw [show c + (d - c) = d by omega] at e; omega
  · have e := rx_step (n := n) a (d - b) b
    rw [show b + (d - b) = d by omega] at e; omega
theorem rx_lt (hab : a ≤ b) (hb : b < n) : rx n a b < n * (n + 1) / 2 := by
  have h1 : rx n a b ≤ rx n (n - 1) (n - 1) := rx_le (by omega) hb le_rfl (by omega)
  have h2 := rx_two n (n - 1) (n - 1) (by omega)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h1 h2
  have h3 : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
  rw [h3]
  omega
end

/-- the coefficients of the Gram form: the three pairings -/
noncomputable def g3v (w n N u : ℕ) (L : List ℕ) (a b c d : ℕ) : ℤ :=
  gg w N u L (rx n a b) (rx n c d) + gg w N u L (rx n a c) (rx n b d) + gg w N u L (rx n a d) (rx n b c)
theorem gp_eq {w n N u : ℕ} {L : List ℕ} (h : LOk w N u L) (hw : 2 ≤ w) (hN : N = n * (n + 1) / 2) {a b : ℕ} (hab : a ≤ b) (hb : b < n) :
    (gp w n (gr w N u L) a b : ℤ) = V2 w n fun c d => if b ≤ c ∧ c ≤ d then g3v w n N u L a b c d + 3 * 2 ^ (w - 2) else 0 := by
  refine up_V2 (g := fun c d => g3v w n N u L a b c d + 3 * 2 ^ (w - 2)) fun c hbc hc => ?_
  have rl : ∀ {x y : ℕ}, x ≤ y → y < n → rx n x y < N := fun {x y} h1 h2 => by rw [hN]; exact rx_lt h1 h2
  unfold g3
  have s1 : ∀ {p q : ℕ} {f : ℕ → ℕ}, p ≤ q → (∀ e, f e = q + e) → (∀ e < n - c, f e < N) → ((cut w (gr w N u L p) (Nat.sub q p) (Nat.sub n c) : ℕ) : ℤ) =
      ∑ e ∈ range (n - c), (gg w N u L p (f e) + 2 ^ (w - 2)) * 2 ^ (w * e) := fun {p q f} h1 h2 h3 => by
    rw [cut_eq h.w0]; push_cast
    refine sum_congr rfl fun e he => ?_
    have he := h3 e (mem_range.mp he)
    rw [← gr_slot h hw (show p ≤ f e by rw [h2]; omega) he, show Nat.sub q p + e = f e - p by rw [h2]; show q - p + e = _; omega]
  have c1 := s1 (p := rx n a b) (q := rx n c c) (f := fun e => rx n c (c + e)) (rx_le (by omega) (by omega) le_rfl hc) (fun e => rx_step c e c) (fun e he => rl (Nat.le_add_right _ _) (by omega))
  have c2 := s1 (p := rx n a c) (q := rx n b c) (f := fun e => rx n b (c + e)) (rx_le (by omega) hc hbc hc) (fun e => rx_step b e c) (fun e he => rl (by omega) (by omega))
  rw [show ∀ x y z : ℕ, Nat.add (Nat.add x y) z = x + y + z from fun _ _ _ => rfl, cond_beq, Nat.cast_add, Nat.cast_add, c1, c2]
  have c3 : (((if a = b then cut w (gr w N u L (rx n a c)) (Nat.sub (rx n b c) (rx n a c)) (Nat.sub n c) else
      sv w 1 (Nat.sub n c) fun d => slot w (gr w N u L (rx n a (Nat.add c d))) (Nat.sub (rx n b c) (rx n a (Nat.add c d))) : ℕ)) : ℤ) =
      ∑ e ∈ range (n - c), (gg w N u L (rx n a (c + e)) (rx n b c) + 2 ^ (w - 2)) * 2 ^ (w * e) := by
    split_ifs with q
    · subst q; rw [c2]; exact sum_congr rfl fun e _ => by rw [gg_comm w N u L (rx n a (c + e)) (rx n a c)]
    · rw [sv1]
      refine sum_congr rfl fun e he => ?_
      have he := mem_range.mp he
      rw [← gr_slot h hw (i := rx n a (c + e)) (rx_le (by omega) (by omega) hbc hc) (rl hbc hc)]; rfl
  rw [c3, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun e _ => by unfold g3v; ring
end CAP.Quartic.V
