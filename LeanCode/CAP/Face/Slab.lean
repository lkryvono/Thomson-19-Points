module

public import CAP.Face.SlabKernel
public import CAP.Face.Cube

/-! # Meaning of the test of a face -/

@[expose] public noncomputable section
namespace CAP.Face
open Real K

local notation "B" => (4294967296 : ℕ)
abbrev NL : ℕ := 2600

/-- What the constants are; proved by evaluation. -/
structure LayP (L : Lay) (H4 : ℕ) : Prop where
  O : L.O = pk B NL fun _ => 1
  R1 : L.R1 = pk B 52 fun _ => 1
  C1 : L.C1 = pk (B ^ 52) 50 fun _ => 1
  P63 : L.P63 = pk (B ^ 51) 53 fun _ => 1
  Md : L.Md = pk B (51 * 53) fun t => if t % 52 = 0 ∧ t / 52 < 50 then B - 1 else 0
  Rm : ∀ k ≤ 50, sl L.Rm k = pk B NL fun t => if t / 52 < k then 2147483648 else 0
  Cm : ∀ k ≤ 50, sl L.Cm k = pk B NL fun t => if t % 52 < k then 2147483648 else 0
  H4 : H4 = pk B 50 fun _ => 4026531840

theorem pk_sub {b n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, g i ≤ f i) : pk b n f - pk b n g = pk b n fun i => f i - g i := by
  have : pk b n f = pk b n g + pk b n fun i => f i - g i := by rw [pk_add]; exact pk_congr fun i hi => by have := h i hi; omega
  omega

/-- the test with a mask -/
theorem mask_test {n : ℕ} {f : ℕ → ℕ} {p : ℕ → Prop} [DecidablePred p] (h : ∀ i < n, f i < B)
    (t : pk B n f &&& pk B n (fun i => if p i then 2147483648 else 0) = pk B n fun i => if p i then 2147483648 else 0) :
    ∀ i < n, p i → 2147483648 ≤ f i := by
  have e : B = 2 ^ 32 := by norm_num
  have q : ∀ i < n, (if p i then 2147483648 else 0) < B := fun i _ => by split_ifs <;> norm_num
  rw [e] at t h q
  rw [pk_land h q] at t
  intro i hi hp
  have t : dg (2 ^ 32) _ i = dg (2 ^ 32) _ i := congrArg (fun T => dg (2 ^ 32) T i) t
  rw [dg_pk (fun j hj => lt_of_le_of_lt Nat.and_le_right (q j hj)) hi, dg_pk q hi, if_pos hp] at t
  rw [← t]; exact Nat.and_le_left

section
variable {L : Lay} {H4 : ℕ} (P : LayP L H4)
include P

/-- the vector of a side -/
theorem vec_sound {X : ℕ} (h : vecOK H4 X = true) : X = pk B 50 (dg B X) ∧ ∀ i < 50, dg B X i < 268435456 := by
  unfold vecOK at h
  rw [Bool.and_eq_true] at h
  have h1 : X &&& H4 = 0 := Nat.eq_of_beq_eq_true h.1
  have h2 : X < 2 ^ 1600 := Nat.le_of_ble_eq_true h.2
  have h2 : X < B ^ 50 := by
    have e : (2 ^ 32) ^ 50 = 2 ^ 1600 := (pow_mul 2 32 50).symm
    rw [show B = 2 ^ 32 by norm_num, e]; exact h2
  have e := pk_dg h2
  refine ⟨e.symm, fun i hi => ?_⟩
  rw [P.H4, ← e, show B = 2 ^ 32 by norm_num, pk_land (fun i _ => dg_lt (by norm_num) _ _) (fun _ _ => by norm_num)] at h1
  have t := congrArg (fun T => dg (2 ^ 32) T i) h1
  have t : dg (2 ^ 32) _ i = dg (2 ^ 32) 0 i := t
  rw [dg_pk (fun j _ => lt_of_le_of_lt Nat.and_le_right (by norm_num)) hi] at t
  have z : dg (2 ^ 32) 0 i = 0 := by unfold dg; simp
  rw [z] at t
  have lt : dg (2 ^ 32) X i < 2 ^ 32 := dg_lt (by norm_num) _ _
  generalize dg (2 ^ 32) X i = y at *
  -- the four highest bits vanish
  have h28 : y / 2 ^ 28 &&& 15 = 0 := by
    have := congrArg (· / 2 ^ 28) t
    simp only [Nat.and_div_two_pow] at this
    norm_num at this ⊢; exact this
  rw [show 15 = 2 ^ 4 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by norm_num at lt ⊢; exact lt))] at h28
  have := (Nat.div_eq_zero_iff).mp h28
  norm_num at this; omega

theorem mat_eq {X2 X3 K : ℕ} (h2 : vecOK H4 X2 = true) (h3 : vecOK H4 X3 = true) :
    matK L X2 X3 K = pk B NL fun t => dg B X2 (t / 52) + (dg B X3 (t % 52) + K) := by
  obtain ⟨e2, b2⟩ := vec_sound P h2
  obtain ⟨e3, b3⟩ := vec_sound P h3
  have z : ∀ {X : ℕ}, X = pk B 50 (dg B X) → ∀ i, 50 ≤ i → dg B X i = 0 := fun {X} e i hi => by
    have lt : X < B ^ 50 := by rw [e]; exact pk_lt fun _ _ => dg_lt (by norm_num) _ _
    unfold dg
    rw [Nat.div_eq_of_lt (lt_of_lt_of_le lt (Nat.pow_le_pow_right (by norm_num) hi)), Nat.zero_mod]
  unfold matK
  show ((X2 * L.P63) &&& L.Md) * L.R1 + (X3 * L.C1 + K * L.O) = _
  have s : (X2 * L.P63) &&& L.Md = pk (B ^ 52) 50 (dg B X2) := by
    have := pk_spread (w := 32) (N := 52) (m := 50) (f := dg B X2) (by norm_num) (by norm_num) (by norm_num) (fun i hi => (b2 i hi).trans (by norm_num)) (z e2)
    norm_num at this
    rw [P.P63, P.Md]
    have x : X2 = pk B 51 (dg B X2) := by rw [pk_extend (n := 50) (z e2) (by norm_num)]; exact e2
    nth_rewrite 1 [x]
    norm_num
    exact this
  have c : X3 = pk B 52 (dg B X3) := by rw [pk_extend (n := 50) (z e3) (by norm_num)]; exact e3
  rw [s, P.R1, P.C1, P.O]
  nth_rewrite 1 [c]
  rw [pk_same_col B 52 50 (by norm_num), pk_same_row B 52 50 (by norm_num), pk_mul, pk_add, pk_add]
  exact pk_congr fun i _ => by simp

theorem mask_eq {b0 b1 c0 c1 : ℕ} (hb : b0 ≤ b1) (hb1 : b1 ≤ 50) (hc : c0 ≤ c1) (hc1 : c1 ≤ 50) :
    maskK L b0 b1 c0 c1 = pk B NL fun t => if (b0 ≤ t / 52 ∧ t / 52 < b1) ∧ c0 ≤ t % 52 ∧ t % 52 < c1 then 2147483648 else 0 := by
  unfold maskK
  show (sl L.Rm b1 - sl L.Rm b0) &&& (sl L.Cm c1 - sl L.Cm c0) = _
  rw [P.Rm b1 hb1, P.Rm b0 (hb.trans hb1), P.Cm c1 hc1, P.Cm c0 (hc.trans hc1), pk_sub fun i _ => by split_ifs <;> omega,
    pk_sub fun i _ => by split_ifs <;> omega, show B = 2 ^ 32 by norm_num, pk_land (fun i _ => by split_ifs <;> norm_num) (fun i _ => by split_ifs <;> norm_num)]
  refine pk_congr fun i _ => ?_
  by_cases h1 : i / 52 < b1 <;> by_cases h2 : i / 52 < b0 <;> by_cases h3 : i % 52 < c1 <;> by_cases h4 : i % 52 < c0 <;>
    simp [h1, h2, h3, h4, Nat.not_lt.mp, not_le] <;> omega
end

/-- A slab is packed; its entries are small. -/
structure SlP (s : Sl) (b v1 v2 v3 : ℕ → ℕ) : Prop where
  eb : s.b = pk B NL b
  e1 : s.v1 = pk B NL v1
  e2 : s.v2 = pk B NL v2
  e3 : s.v3 = pk B NL v3
  lb : ∀ t < NL, b t < 1073741824
  l1 : ∀ t < NL, v1 t < 262144
  l2 : ∀ t < NL, v2 t < 262144
  l3 : ∀ t < NL, v3 t < 262144

theorem slab_sound {O C d1 d2 d3 X : ℕ} {s : Sl} {b v1 v2 v3 q : ℕ → ℕ} (S : SlP s b v1 v2 v3) (hO : O = pk B NL fun _ => 1)
    (hC : C = pk B NL q) (hq : ∀ t < NL, q t < 2684354560) (hd : d1 + (d2 + d3) ≤ 1024) (hX : X % B < 268435456) {p : ℕ → Prop} [DecidablePred p]
    (h : slabT (pk B NL fun i => if p i then 2147483648 else 0) O C d1 d2 d3 X s = true) :
    ∀ t < NL, p t → 2147483648 ≤ b t + (d1 * v1 t + (d2 * v2 t + (d3 * v3 t + (q t + X % B)))) := by
  have h : (s.b + (d1 * s.v1 + (d2 * s.v2 + (d3 * s.v3 + (C + X % B * O))))) &&& _ = _ := Nat.eq_of_beq_eq_true h
  rw [S.eb, S.e1, S.e2, S.e3, hO, hC, pk_mul, pk_mul, pk_mul, pk_mul, pk_add, pk_add, pk_add, pk_add, pk_add] at h
  have := mask_test (fun t ht => ?_) h
  · intro t ht hp; have := this t ht hp; simpa using this
  · have e1 : d1 * v1 t ≤ d1 * 262143 := Nat.mul_le_mul_left _ (by have := S.l1 t ht; omega)
    have e2 : d2 * v2 t ≤ d2 * 262143 := Nat.mul_le_mul_left _ (by have := S.l2 t ht; omega)
    have e3 : d3 * v3 t ≤ d3 * 262143 := Nat.mul_le_mul_left _ (by have := S.l3 t ht; omega)
    have := S.lb t ht
    have := hq t ht
    simp only [mul_one]
    omega

theorem slabs_sound {O C d1 d2 d3 : ℕ} {q : ℕ → ℕ} (hO : O = pk B NL fun _ => 1)
    (hC : C = pk B NL q) (hq : ∀ t < NL, q t < 2684354560) (hd : d1 + (d2 + d3) ≤ 1024) {p : ℕ → Prop} [DecidablePred p] :
    ∀ {l : List Sl} {b v1 v2 v3 : ℕ → ℕ → ℕ} (S : ∀ a < l.length, SlP (l.getD a ⟨0, 0, 0, 0⟩) (b a) (v1 a) (v2 a) (v3 a)) {j k X : ℕ}
      (hX : ∀ a, dg B X a < 268435456) (h : slabsT (pk B NL fun i => if p i then 2147483648 else 0) O C d1 d2 d3 l j k X = true),
      ∀ a, j ≤ a → a < j + k → a < l.length ∧ ∀ t < NL, p t → 2147483648 ≤ b a t + (d1 * v1 a t + (d2 * v2 a t + (d3 * v3 a t + (q t + dg B X a)))) := by
  intro l
  induction l with
  | nil =>
    intro b v1 v2 v3 _ j k X _ h a h1 h2
    have : k = 0 := Nat.eq_of_beq_eq_true h
    omega
  | cons s l ih =>
    intro b v1 v2 v3 S j k X hX h a h1 h2
    have sh : ∀ a, dg B (X >>> 32) a = dg B X (a + 1) := fun a => by rw [dg_succ, Nat.shiftRight_eq_div_pow]
    have S' : ∀ a < l.length, SlP (l.getD a ⟨0, 0, 0, 0⟩) (b (a + 1)) (v1 (a + 1)) (v2 (a + 1)) (v3 (a + 1)) := fun a ha => by
      have := S (a + 1) (by simpa using ha); simpa using this
    cases j with
    | succ j' =>
      have h : slabsT _ O C d1 d2 d3 l j' k (X >>> 32) = true := h
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      have := ih S' (fun a => by rw [sh]; exact hX _) h a' (by omega) (by omega)
      rw [sh] at this
      exact ⟨by simpa using this.1, this.2⟩
    | zero =>
      cases k with
      | zero => omega
      | succ k' =>
        have h : (slabT _ O C d1 d2 d3 X s && slabsT _ O C d1 d2 d3 l 0 k' (X >>> 32)) = true := h
        rw [Bool.and_eq_true] at h
        have x0 : dg B X 0 = X % B := by unfold dg; rw [pow_zero, Nat.div_one]
        cases a with
        | zero =>
          refine ⟨by simp, ?_⟩
          have S0 := S 0 (by simp)
          rw [x0]
          exact slab_sound (by simpa using S0) hO hC hq hd (by rw [← x0]; exact hX 0) h.1
        | succ a' =>
          have := ih S' (fun a => by rw [sh]; exact hX _) h.2 a' (by omega) (by omega)
          rw [sh] at this
          exact ⟨by simpa using this.1, this.2⟩

/-- **The test of a face.** -/
theorem face_test {L : Lay} {H4 : ℕ} (P : LayP L H4) {l : List Sl} {b v1 v2 v3 : ℕ → ℕ → ℕ}
    (S : ∀ a < l.length, SlP (l.getD a ⟨0, 0, 0, 0⟩) (b a) (v1 a) (v2 a) (v3 a)) {d1 d2 d3 X1 X2 X3 K a0 a1 b0 b1 c0 c1 : ℕ}
    (h : faceT L H4 l d1 d2 d3 X1 X2 X3 K a0 a1 b0 b1 c0 c1 = true) :
    ∀ a b' c, a0 ≤ a → a < a1 → b0 ≤ b' → b' < b1 → c0 ≤ c → c < c1 →
      2147483648 ≤ b a (52 * b' + c) + (d1 * v1 a (52 * b' + c) + (d2 * v2 a (52 * b' + c) + (d3 * v3 a (52 * b' + c) +
        (dg B X2 b' + (dg B X3 c + K) + dg B X1 a)))) := by
  unfold faceT at h
  simp only [Bool.and_eq_true, frc_eq] at h
  obtain ⟨⟨⟨x1, x2, x3⟩, hd, hK⟩, ⟨ha, ha1, hb, hb1, hc, hc1⟩, h⟩ := h
  have hd := Nat.le_of_ble_eq_true hd
  have hK := Nat.le_of_ble_eq_true hK
  have ha : a0 < a1 := Nat.le_of_ble_eq_true ha
  have ha1 := Nat.le_of_ble_eq_true ha1
  have hb : b0 < b1 := Nat.le_of_ble_eq_true hb
  have hb1 := Nat.le_of_ble_eq_true hb1
  have hc : c0 < c1 := Nat.le_of_ble_eq_true hc
  have hc1 := Nat.le_of_ble_eq_true hc1
  obtain ⟨e1, l1⟩ := vec_sound P x1
  obtain ⟨e2, l2⟩ := vec_sound P x2
  obtain ⟨e3, l3⟩ := vec_sound P x3
  have all : ∀ {X : ℕ}, X = pk B 50 (dg B X) → (∀ i < 50, dg B X i < 268435456) → ∀ i, dg B X i < 268435456 := fun {X} e l i => by
    rcases lt_or_ge i 50 with hi | hi
    · exact l i hi
    · have lt : X < B ^ 50 := by rw [e]; exact pk_lt fun _ _ => dg_lt (by norm_num) _ _
      unfold dg
      rw [Nat.div_eq_of_lt (lt_of_lt_of_le lt (Nat.pow_le_pow_right (by norm_num) hi))]; norm_num
  rw [mask_eq P hb.le hb1 hc.le hc1] at h
  intro a b' c h1 h2 h3 h4 h5 h6
  have r := (slabs_sound P.O (mat_eq P x2 x3 (K := K)) (fun t _ => ?_) hd S (all e1 l1) h a h1 (by show a < a0 + (a1 - a0); omega)).2 (52 * b' + c)
    (by show 52 * b' + c < 2600; omega) (by rw [show (52 * b' + c) / 52 = b' by omega, show (52 * b' + c) % 52 = c by omega]; exact ⟨⟨h3, h4⟩, h5, h6⟩)
  · rw [show (52 * b' + c) / 52 = b' by omega, show (52 * b' + c) % 52 = c by omega] at r
    exact r
  · have := all e2 l2 (t / 52)
    have := all e3 l3 (t % 52)
    omega
end CAP.Face
