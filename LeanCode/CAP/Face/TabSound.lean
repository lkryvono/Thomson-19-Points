module

public import CAP.Face.TabKernel
public import CAP.Face.CubeReal
public import CAP.Face.SideMrg
public import CAP.Face.Slab

/-! # Meaning of the tests of the tables -/

@[expose] public noncomputable section
namespace CAP.Face
open Real K

local notation "B" => (4294967296 : ℕ)
local notation "W" => (18446744073709551616 : ℕ)
attribute [local irreducible] pk

/-! ### Layout constants from closed forms -/
theorem ones_of {b n O : ℕ} (h : O * (b - 1) + 1 = b ^ n) (hb : 2 ≤ b) : O = pk b n fun _ => 1 := by
  have g : ∀ n, pk b n (fun _ => 1) * (b - 1) + 1 = b ^ n := by
    intro n
    induction n with
    | zero => simp [pk]
    | succ n ih =>
      have e : pk b (n + 1) (fun _ => 1) = 1 + b * pk b n fun _ => 1 := by rw [pk]
      rw [e, pow_succ', ← ih]
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hb
      simp only [show 2 + c - 1 = 1 + c by omega]; ring
  have := g n
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < b - 1) (by omega)
theorem scaled {b n O c : ℕ} (h : O = pk b n fun _ => 1) : c * O = pk b n fun _ => c := by rw [h, pk_mul]; simp

/-- the first `k` of `n` lanes -/
theorem first_of {b n k c O : ℕ} (hk : k ≤ n) (h : O = pk b k fun _ => 1) : c * O = pk b n fun t => if t < k then c else 0 := by
  rw [scaled h, pk_extend (n := k) (m := n) (fun i hi => if_neg (by omega)) hk]
  exact pk_congr fun i hi => (if_pos hi).symm

/-- the layout from ones -/
theorem lay_of {L : Lay} {H4 : ℕ} (hO : L.O * 4294967295 + 1 = B ^ 2600) (hR : L.R1 * 4294967295 + 1 = B ^ 52)
    (hC : L.C1 * (B ^ 52 - 1) + 1 = (B ^ 52) ^ 50) (hP : L.P63 * (B ^ 51 - 1) + 1 = (B ^ 51) ^ 53) (hM : L.Md = 4294967295 * L.C1)
    (hRm : ∀ k ≤ 50, sl L.Rm k * 4294967295 + 2147483648 = 2147483648 * B ^ (52 * k))
    (hCm : ∀ k ≤ 50, sl L.Cm k * 4294967295 + 2147483648 * L.C1 = 2147483648 * L.C1 * B ^ k) (h4 : H4 * 4294967295 + 4026531840 = 4026531840 * B ^ 50) :
    LayP L H4 := by
  have O1 := ones_of (b := B) (n := NL) hO (by norm_num)
  have C1 := ones_of (b := B ^ 52) (n := 50) hC (by norm_num)
  have ex : ∀ k, ∃ o, o * 4294967295 + 1 = B ^ k := fun k => by
    refine ⟨pk B k fun _ => 1, ?_⟩
    induction k with
    | zero => simp [pk]
    | succ k ih =>
      have e : pk B (k + 1) (fun _ => 1) = 1 + B * pk B k fun _ => 1 := by rw [pk]
      rw [e, pow_succ', ← ih]; ring
  refine ⟨O1, ones_of (b := B) (n := 52) hR (by norm_num), C1, ones_of (b := B ^ 51) (n := 53) hP (by norm_num), ?_, fun k hk => ?_, fun k hk => ?_, ?_⟩
  · -- the mask of the first column
    rw [hM, C1, pk_mul]
    have h1 := pk_rows B 52 50 (by norm_num) fun _ i => if i = 0 then 4294967295 else 0
    have h2 : ∀ _j : ℕ, pk B 52 (fun i => if i = 0 then 4294967295 else 0) = 4294967295 * 1 := fun _ => by
      rw [show (52 : ℕ) = 51 + 1 by norm_num, pk, if_pos rfl, pk_congr (g := fun _ => 0) (fun i _ => if_neg (by omega)), pk_zero]
    have h3 : pk (B ^ 52) 50 (fun _ => 4294967295 * 1) = _ := (pk_congr fun j _ => (h2 j).symm).trans h1
    rw [h3]
    rw [pk_extend (n := 52 * 50) (m := 51 * 53) (fun i hi => if_neg fun h => by omega) (by norm_num)]
    exact pk_congr fun t ht => by
      by_cases c : t % 52 = 0
      · rw [if_pos c, if_pos ⟨c, by omega⟩]
      · rw [if_neg c, if_neg fun h => c h.1]
  · obtain ⟨o, ho⟩ := ex (52 * k)
    have q : sl L.Rm k = 2147483648 * o := by
      have := hRm k hk
      rw [← ho] at this
      omega
    have h64 : 52 * k ≤ NL := by unfold NL; omega
    rw [q, first_of h64 (ones_of (b := B) (n := 52 * k) (O := o) ho (by norm_num))]
    exact pk_congr fun t _ => if_congr ⟨fun h => by omega, fun h => by omega⟩ rfl rfl
  · obtain ⟨o, ho⟩ := ex k
    have q : sl L.Cm k = 2147483648 * o * L.C1 := by
      have := hCm k hk
      rw [← ho] at this
      have : sl L.Cm k * 4294967295 = 2147483648 * o * L.C1 * 4294967295 := by nlinarith
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) this
    have k64 : k ≤ 52 := by omega
    rw [q, first_of k64 (ones_of (b := B) (n := k) (O := o) ho (by norm_num)), C1, pk_same_row B 52 50 (by norm_num)]
  · obtain ⟨o, ho⟩ := ex 50
    have q : H4 = 4026531840 * o := by rw [← ho] at h4; omega
    rw [q]; exact scaled (ones_of ho (by norm_num))

theorem lo_of {c : Lo} (h1 : c.O * 18446744073709551615 + 1 = W ^ 50) (h2 : c.H = 9223372036854775808 * c.O)
    (h3 : c.M * 18446744073709551615 + 4294967295 = 4294967295 * W ^ 25) (h4 : c.P1 = W ^ 25) (h5 : c.P2 = W ^ 50) : LoP c := by
  have O := ones_of (b := W) (n := 50) h1 (by norm_num)
  refine ⟨O, by rw [h2]; exact scaled O, ?_, h4, h5⟩
  have g : ∃ o, o * 18446744073709551615 + 1 = W ^ 25 := ⟨(W ^ 25 - 1) / 18446744073709551615, by norm_num⟩
  obtain ⟨o, ho⟩ := g
  have q : c.M = 4294967295 * o := by rw [← ho] at h3; omega
  rw [q]; exact scaled (ones_of ho (by norm_num))

/-! ### Rows and lanes -/
theorem ln_dg (T i : ℕ) : ln T i = dg B T i := by rw [ln_eq]; norm_num
theorem ln_row {T b c : ℕ} (hc : c < 52) : ln (rwK T b) c = ln T (52 * b + c) := by
  have e : rwK T b = T / B ^ (52 * b) % B ^ 52 := by
    show (T >>> (1664 * b)) % 2 ^ 1664 = _
    rw [Nat.shiftRight_eq_div_pow, show (2 : ℕ) ^ (1664 * b) = B ^ (52 * b) by rw [show B = 2 ^ 32 by norm_num, ← pow_mul]; congr 1; ring,
      show (2 : ℕ) ^ 1664 = B ^ 52 by rw [show B = 2 ^ 32 by norm_num, ← pow_mul]]
  rw [ln_dg, ln_dg, e]
  unfold dg
  rw [pow_add, ← Nat.div_div_eq_div_mul]
  generalize T / B ^ (52 * b) = x
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hc
  rw [show 52 = c + (k + 1) by omega, pow_add, Nat.mod_mul_right_div_self, pow_succ', Nat.mod_mul_right_mod]

theorem swapT_sound {n : ℕ} {L M : List ℕ} (h : swapT n L M = true) {a b c : ℕ} (ha : a < n) (hb : b < n) (hc : c < 52) : en L a b c = en M b a c := by
  have h := allN_iff.mp h a ha
  rw [frc_eq] at h
  have h := Nat.eq_of_beq_eq_true (allN_iff.mp h b hb)
  unfold en
  show ln (sl L a) (52 * b + c) = ln (sl M b) (52 * a + c)
  rw [← ln_row hc, ← ln_row hc, h]
theorem trT_sound {n f g : ℕ} (h : trT n f g = true) (hn : n ≤ 52) {b c : ℕ} (hb : b < n) (hc : c < n) : ln f (52 * b + c) = ln g (52 * c + b) := by
  have h := allN_iff.mp h b hb
  rw [frc_eq] at h
  have h := Nat.eq_of_beq_eq_true (allN_iff.mp h c hc)
  rw [← ln_row (by omega : c < 52)]; exact h

/-- lanes below a power of two -/
theorem lowT_sound {M T k : ℕ} (hk : k ≤ 32) (hM : M = pk B NL fun _ => 2 ^ 32 - 2 ^ k) (h : lowT M T = true) : T < B ^ NL ∧ ∀ t < NL, dg B T t < 2 ^ k := by
  unfold lowT at h
  rw [Bool.and_eq_true] at h
  have h1 : T &&& M = 0 := Nat.eq_of_beq_eq_true h.1
  have h2 : T < 2 ^ 83200 := Nat.le_of_ble_eq_true h.2
  have h2 : T < B ^ NL := by
    have e : (2 ^ 32) ^ NL = 2 ^ 83200 := (pow_mul 2 32 NL).symm
    rw [show B = 2 ^ 32 by norm_num, e]; exact h2
  refine ⟨h2, fun t ht => ?_⟩
  have e := pk_dg h2
  rw [hM, ← e, show B = 2 ^ 32 by norm_num, pk_land (fun i _ => dg_lt (by norm_num) _ _) (fun _ _ => Nat.sub_lt (by norm_num) (by positivity))] at h1
  have q := congrArg (fun T => dg (2 ^ 32) T t) h1
  have q : dg (2 ^ 32) _ t = dg (2 ^ 32) 0 t := q
  rw [dg_pk (fun j _ => lt_of_le_of_lt Nat.and_le_right (Nat.sub_lt (by norm_num) (by positivity))) ht, show dg (2 ^ 32) 0 t = 0 by unfold dg; simp] at q
  have lt : dg (2 ^ 32) T t < 2 ^ 32 := dg_lt (by norm_num) _ _
  rw [show B = 2 ^ 32 by norm_num]
  generalize dg (2 ^ 32) T t = y at *
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk
  have g : y / 2 ^ k &&& (2 ^ j - 1) = 0 := by
    have := congrArg (· / 2 ^ k) q
    simp only [Nat.and_div_two_pow, Nat.zero_div] at this
    rwa [show 2 ^ 32 - 2 ^ k = 2 ^ k * (2 ^ j - 1) by rw [hj, pow_add, Nat.mul_sub, mul_one], Nat.mul_div_cancel_left _ (by positivity)] at this
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rw [← pow_add, ← hj]; exact lt))] at g
  exact (Nat.div_eq_zero_iff.mp g).resolve_left (by positivity)

/-! ### Sums with the hats -/
theorem hatsT_sound {t a b c x y z : ℕ} : ∀ {hs qs : List ℕ}, hatsT t a b c x y z hs qs = true → HatsAt t a b c x y z hs qs := by
  intro hs
  induction hs with
  | nil => intro qs h; cases qs with
    | nil => trivial
    | cons q qs => exact absurd h Bool.false_ne_true
  | cons k hs ih =>
    intro qs h
    cases qs with
    | nil => exact absurd h Bool.false_ne_true
    | cons q qs =>
      have h : (Bool.and (Nat.ble (ln q t * 16384) (ln k a * x + (ln k b * y + ln k c * z))) (hatsT t a b c x y z hs qs)) = true := h
      rw [Bool.and_eq_true] at h
      refine ⟨?_, ih h.2⟩
      rw [← ln_dg]; exact Nat.le_of_ble_eq_true h.1
theorem slabM_sound {n S T : ℕ} {hats : List ℕ} {Q1 Q2 Q3 d a : ℕ} {q : List ℕ} (h : slabM n S T hats Q1 Q2 Q3 d q a = true) {b c : ℕ} (hb : b < n) (hc : c < n)
    (u : used S T a b c = true) : ln d (52 * b + c) = 0 ∧ HatsAt (52 * b + c) a b c (ln Q1 (52 * b + c)) (ln Q2 (52 * b + c)) (ln Q3 (52 * b + c)) hats q := by
  have h := allN_iff.mp (allN_iff.mp h b hb) c hc
  rw [u] at h
  have h : frc (52 * b + c) (fun t => Bool.and (Nat.beq (ln d t) 0) (hatsT t a b c (ln Q1 t) (ln Q2 t) (ln Q3 t) hats q)) = true := h
  rw [frc_eq, Bool.and_eq_true] at h
  exact ⟨Nat.eq_of_beq_eq_true h.1, hatsT_sound h.2⟩

theorem credT_sound {n S T : ℕ} {L : List Nd} {C a : ℕ} (h : credT n S T L C a = true) {b c : ℕ} (hb : b + 1 < n) (hc : c + 1 < n)
    (l : lv S T (a + 1) (b + 1) (c + 1) = true) : ∃ e d, credOK (iv L a) (iv L b) (iv L c) e d = true := by
  unfold credT at h
  rw [frc_eq] at h
  have h := allN_iff.mp (allN_iff.mp h b (by show b < n - 1; omega)) c (by show c < n - 1; omega)
  rw [show lv S T (Nat.succ a) (Nat.succ b) (Nat.succ c) = true from l] at h
  have h : frc _ _ = true := h
  rw [frc_eq] at h
  exact ⟨_, _, h⟩
end CAP.Face
