module

public import CAP.Lanes.Field
public import CAP.Lanes.Kernel

/-!
# Operations on many small fields: what they do in a lane

`bt ω X l j` is the bit `j` of the lane `l`, `nib ω β X l b` the label in the bits `b, …, b + β - 1` of this lane. The lemmas describe the operations of `CAP.Lanes.Kernel` by these bits.
`Wd ω β` says that the width is one of the two that the library uses; it is found by the search for instances.
-/

@[expose] public section

namespace CAP.Lanes

open CAP

/-- The widths of the lanes: 16 bits with labels of 4 bits, or 32 bits with labels of 5 bits. -/
class Wd (ω : ℕ) (β : outParam ℕ) : Prop where
  cases : ω = 16 ∧ β = 4 ∨ ω = 32 ∧ β = 5

instance : Wd 16 4 := ⟨Or.inl ⟨rfl, rfl⟩⟩
instance : Wd 32 5 := ⟨Or.inr ⟨rfl, rfl⟩⟩

/-- What the proofs use of the two widths. -/
theorem Wd.facts (ω β : ℕ) [h : Wd ω β] : 16 ≤ ω ∧ ω ≤ 32 ∧ 4 ≤ β ∧ β ≤ 5 ∧ 3 * β + 2 ≤ ω := by
  rcases h.cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem Wd.bounds {ω β : ℕ} (h : Wd ω β) : 16 ≤ ω ∧ ω ≤ 32 ∧ 4 ≤ β ∧ β ≤ 5 ∧ 3 * β + 2 ≤ ω := Wd.facts ω β

/-- Closes a linear goal on places in a lane, with the bounds of the width. -/
macro "lane" : tactic => `(tactic| (have := Wd.bounds ‹Wd _ _›; first | omega | (simp only [Nat.mul_eq, Nat.add_eq, Nat.succ_eq_add_one, Nat.pred_eq_sub_one]; omega)))

theorem Wd.pow (ω β : ℕ) [h : Wd ω β] : 2 ^ β = ω := by
  rcases h.cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

theorem full_eq (ω : ℕ) : full ω = 2 ^ ω - 1 := by
  show 1 <<< ω - 1 = _
  rw [Nat.shiftLeft_eq, Nat.one_mul]

theorem half_eq (ω : ℕ) : half ω = 2 ^ (ω - 1) := by
  show 1 <<< (ω - 1) = _
  rw [Nat.shiftLeft_eq, Nat.one_mul]

theorem low_eq (ω : ℕ) : low ω = 2 ^ (ω - 1) - 1 := congrArg (· - 1) (half_eq ω)

theorem full_lt (ω : ℕ) : full ω < 2 ^ ω := by
  rw [full_eq]; exact Nat.sub_lt (Nat.two_pow_pos _) one_pos

theorem two_half {ω : ℕ} (hω : 0 < ω) : 2 * half ω = 2 ^ ω := by
  rw [half_eq, ← pow_succ', Nat.sub_add_cancel hω]

theorem half_pos (ω : ℕ) : 0 < half ω := by rw [half_eq]; exact Nat.two_pow_pos _

theorem low_add (ω : ℕ) : low ω + 1 = half ω := Nat.sub_add_cancel (half_pos ω)

theorem full_test {ω j : ℕ} (hj : j < ω) : (full ω).testBit j = true := by
  rw [full_eq, Nat.testBit_two_pow_sub_one]; simp [hj]

/-- Small numbers fit into every lane. -/
theorem half_ge (ω β : ℕ) [Wd ω β] : 32768 ≤ half ω := by
  rw [half_eq]
  exact Nat.pow_le_pow_right (n := 2) (by decide) (show 15 ≤ ω - 1 by have := Wd.facts ω β; omega)

theorem small_lt (ω β : ℕ) [Wd ω β] {c : ℕ} (h : c < 65536) : c < 2 ^ ω :=
  h.trans_le (Nat.pow_le_pow_right (n := 2) (by decide) (Wd.facts ω β).1)

/-! ## The bits -/

def bt (ω X l j : ℕ) : Bool := Nat.testBit X (ω * l + j)

section General

variable {ω L l : ℕ}

theorem bt_slot {X j : ℕ} (hj : j < ω) : (slot ω X l).testBit j = bt ω X l j := by
  rw [slot_testBit]; simp [hj, bt]

@[simp] theorem bt_land (X Y l j : ℕ) : bt ω (Nat.land X Y) l j = (bt ω X l j && bt ω Y l j) := Nat.testBit_and X Y _

@[simp] theorem bt_lor (X Y l j : ℕ) : bt ω (Nat.lor X Y) l j = (bt ω X l j || bt ω Y l j) := Nat.testBit_or X Y _

@[simp] theorem bt_xor (X Y l j : ℕ) : bt ω (Nat.xor X Y) l j = (bt ω X l j ^^ bt ω Y l j) := Nat.testBit_xor X Y _

@[simp] theorem bt_zero (l j : ℕ) : bt ω 0 l j = false := Nat.zero_testBit _

/-- A shift by one lane. -/
@[simp] theorem bt_shr (X l j : ℕ) : bt ω (Nat.shiftRight X ω) l j = bt ω X (l + 1) j := by
  show (X >>> ω).testBit _ = _
  rw [Nat.testBit_shiftRight, bt]; congr 1; ring

theorem bt_shl_succ (X l : ℕ) {j : ℕ} : bt ω (Nat.shiftLeft X ω) (l + 1) j = bt ω X l j := by
  show (X <<< ω).testBit _ = _
  rw [Nat.testBit_shiftLeft, bt, Nat.mul_succ, show ω * l + ω + j - ω = ω * l + j by omega]
  simp [show ω ≤ ω * l + ω + j by omega]

theorem bt_shl_zero (X : ℕ) {j : ℕ} (hj : j < ω) : bt ω (Nat.shiftLeft X ω) 0 j = false := by
  show (X <<< ω).testBit _ = _
  rw [Nat.testBit_shiftLeft]; simp [hj]

theorem bt_con {c j : ℕ} (hl : l < L) (hc : c < 2 ^ ω) (hj : j < ω) : bt ω (Nat.mul c (ones ω L)) l j = c.testBit j := by
  rw [← bt_slot hj, slot_const (by omega) hc hl]

theorem bt_ones {j : ℕ} (hl : l < L) (hj : j < ω) : bt ω (ones ω L) l j = decide (j = 0) := by
  rw [← bt_slot hj, slot_ones (by omega) hl]
  cases j with
  | zero => rfl
  | succ j => rw [Nat.testBit_succ]; simp

theorem slot_ext' {X Y a b : ℕ} (h : ∀ j, j < ω → bt ω X a j = bt ω Y b j) : slot ω X a = slot ω Y b := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < ω
  · rw [bt_slot hj, bt_slot hj, h j hj]
  · rw [slot_testBit, slot_testBit]; simp [hj]

theorem slot_ext {X Y : ℕ} (h : ∀ j, j < ω → bt ω X l j = bt ω Y l j) : slot ω X l = slot ω Y l := slot_ext' h

theorem slot_eq_zero {X : ℕ} : slot ω X l = 0 ↔ ∀ j, j < ω → bt ω X l j = false := by
  constructor
  · intro h j hj; rw [← bt_slot hj, h, Nat.zero_testBit]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < ω
    · rw [bt_slot hj, h j hj, Nat.zero_testBit]
    · rw [slot_testBit]; simp [hj]

theorem slot_sp {X i : ℕ} (hl : l < L) (hi : i < ω) : slot ω (sp ω (ones ω L) i X) l = if bt ω X l i then full ω else 0 := by
  unfold sp
  rw [slot_bit (full_lt ω) hi hl, bt_slot hi]

theorem bt_sp {X i j : ℕ} (hl : l < L) (hi : i < ω) (hj : j < ω) : bt ω (sp ω (ones ω L) i X) l j = bt ω X l i := by
  rw [← bt_slot hj, slot_sp hl hi]
  split_ifs with h
  · rw [full_test hj, h]
  · rw [Nat.zero_testBit]; simpa using h

theorem bt_no {X j : ℕ} (hl : l < L) (hj : j < ω) : bt ω (no ω (ones ω L) X) l j = !bt ω X l j := by
  unfold no
  rw [bt_xor, bt_con hl (full_lt ω) hj, full_test hj, Bool.true_xor]

theorem low_lt (hω : 0 < ω) : low ω < 2 ^ ω := by
  have := two_half hω; have := low_add ω; omega

theorem half_lt (hω : 0 < ω) : half ω < 2 ^ ω := by
  have := two_half hω; have := half_pos ω; omega

theorem slot_lo {X : ℕ} (hω : 0 < ω) (hl : l < L) : slot ω (lo ω (ones ω L) X) l = slot ω X l % half ω := by
  unfold lo
  rw [slot_land, slot_const hω (low_lt hω) hl, low_eq, half_eq]
  exact Nat.and_two_pow_sub_one_eq_mod _ _

theorem con_lt {c : ℕ} (hω : 0 < ω) (hc : c < 2 ^ ω) : Nat.mul c (ones ω L) < 2 ^ (ω * L) := by
  show c * ones ω L < _
  rw [ones_eq ω L hω, ← packSum_const]
  exact packSum_lt ω L _ fun _ _ => hc

theorem lo_lt (hω : 0 < ω) (X : ℕ) : lo ω (ones ω L) X < 2 ^ (ω * L) := lt_of_le_of_lt Nat.and_le_right (con_lt hω (low_lt hω))

theorem add_lt {w : ℕ} {X Y : ℕ} (hX : X < 2 ^ (w * L)) (hY : Y < 2 ^ (w * L))
    (h : ∀ i, i < L → slot w X i + slot w Y i < 2 ^ w) : Nat.add X Y < 2 ^ (w * L) := by
  show X + Y < _
  rw [← packSum_slot w L X hX, ← packSum_slot w L Y hY, ← packSum_add]
  exact packSum_lt w L _ h

/-- The highest bit. -/
theorem test_top {z : ℕ} (hω : 0 < ω) (hz : z < 2 ^ ω) : z.testBit (Nat.pred ω) = decide (half ω ≤ z) := by
  have e : z.testBit (ω - 1) = decide (z / 2 ^ (ω - 1) % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
  show z.testBit (ω - 1) = _
  rw [e, ← half_eq]
  congr 1
  have h2 := two_half hω
  have h3 := half_pos ω
  apply propext
  by_cases h : half ω ≤ z
  · have : z / half ω = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    simp [this, h]
  · rw [Nat.div_eq_of_lt (by omega)]; simp; omega

theorem mod_half (z : ℕ) : z % half ω < half ω := Nat.mod_lt _ (half_pos ω)

theorem bt_nz {X j : ℕ} (hl : l < L) (hj : j < ω) : bt ω (nz ω (ones ω L) X) l j = decide (slot ω X l ≠ 0) := by
  have hω : 0 < ω := by omega
  have h2 := two_half hω
  have h3 := low_add ω
  have hp : Nat.pred ω < ω := Nat.pred_lt hω.ne'
  unfold nz
  rw [bt_sp hl hp hj, bt_lor, ← bt_slot hp, ← bt_slot hp]
  have hz := slot_lt ω X l
  have hm := mod_half (ω := ω) (slot ω X l)
  rw [slot_add, slot_lo hω hl, slot_const hω (low_lt hω) hl, test_top hω (by omega), test_top hω hz]
  · rw [← Bool.decide_or]
    congr 1
    apply propext
    by_cases h : half ω ≤ slot ω X l
    · simp [h]; have := half_pos ω; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · intro i hi
    have := mod_half (ω := ω) (slot ω X i)
    rw [slot_lo hω (hi.trans_lt hl), slot_const hω (low_lt hω) (hi.trans_lt hl)]
    omega

theorem bt_lt {A B j : ℕ} (hl : l < L) (hj : j < ω) :
    bt ω (lt ω (ones ω L) A B) l j = decide (slot ω A l % half ω < slot ω B l % half ω) := by
  have hω : 0 < ω := by omega
  have h2 := two_half hω
  have h3 := low_add ω
  have hp : Nat.pred ω < ω := Nat.pred_lt hω.ne'
  unfold lt
  have hs : ∀ i, i < L → slot ω (Nat.add (lo ω (ones ω L) B) (Nat.mul (low ω) (ones ω L))) i = slot ω B i % half ω + low ω := by
    intro i hi
    rw [slot_add, slot_lo hω hi, slot_const hω (low_lt hω) hi]
    intro k hk
    have := mod_half (ω := ω) (slot ω B k)
    rw [slot_lo hω (hk.trans_lt hi), slot_const hω (low_lt hω) (hk.trans_lt hi)]
    omega
  have ma := mod_half (ω := ω) (slot ω A l)
  have mb := mod_half (ω := ω) (slot ω B l)
  rw [bt_sp hl hp hj, ← bt_slot hp, slot_sub (L := L) _ (lo_lt hω A) hl, hs l hl, slot_lo hω hl, test_top hω]
  · congr 1
    apply propext; omega
  · omega
  · intro i hi
    have := mod_half (ω := ω) (slot ω A i)
    rw [hs i hi, slot_lo hω hi]; omega
  · refine add_lt (lo_lt hω B) (con_lt hω (low_lt hω)) fun i hi => ?_
    have := mod_half (ω := ω) (slot ω B i)
    rw [slot_lo hω hi, slot_const hω (low_lt hω) hi]; omega

theorem slot_ad {A B : ℕ} (hω : 0 < ω) (hl : l < L) : slot ω (ad ω (ones ω L) A B) l = slot ω A l % half ω + slot ω B l % half ω := by
  have h2 := two_half hω
  unfold ad
  rw [slot_add, slot_lo hω hl, slot_lo hω hl]
  intro k hk
  have := mod_half (ω := ω) (slot ω A k)
  have := mod_half (ω := ω) (slot ω B k)
  rw [slot_lo hω (hk.trans_lt hl), slot_lo hω (hk.trans_lt hl)]
  omega

theorem slot_top {A : ℕ} (hω : 0 < ω) (hl : l < L) : slot ω (Nat.lor A (Nat.mul (half ω) (ones ω L))) l = slot ω A l % half ω + half ω := by
  rw [slot_lor, slot_const hω (half_lt hω) hl]
  have hz := slot_lt ω A l
  generalize slot ω A l = z at hz ⊢
  obtain ⟨k, rfl⟩ : ∃ k, ω = k + 1 := ⟨ω - 1, by omega⟩
  rw [half_eq, Nat.add_sub_cancel]
  apply Nat.eq_of_testBit_eq
  intro i
  show (z ||| 2 ^ k).testBit i = (z % 2 ^ k + 2 ^ k).testBit i
  rw [Nat.testBit_or, Nat.testBit_two_pow, Nat.add_comm (z % 2 ^ k) (2 ^ k)]
  rcases lt_trichotomy i k with h | h | h
  · rw [Nat.testBit_two_pow_add_gt h, Nat.testBit_mod_two_pow]; simp [h, h.ne']
  · subst h
    rw [Nat.testBit_two_pow_add_eq, Nat.testBit_mod_two_pow]; simp
  · have hp : 2 ^ (k + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) h
    have h2 : z % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
    have h3 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    rw [Nat.testBit_lt_two_pow (hz.trans_le hp), Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega) hp)]
    simp [h.ne]

theorem lor_lt {A B n : ℕ} (hA : A < 2 ^ n) (hB : B < 2 ^ n) : Nat.lor A B < 2 ^ n := Nat.or_lt_two_pow hA hB

theorem slot_dec {A M : ℕ} (hω : 0 < ω) (hA : A < 2 ^ (ω * L)) (hl : l < L) : slot ω (dec ω (ones ω L) A M) l =
    (slot ω A l % half ω + half ω - if bt ω M l 0 then 1 else 0) % half ω := by
  have h3 := half_pos ω
  unfold dec
  have hm : ∀ i, i < L → slot ω (Nat.land M (ones ω L)) i = if bt ω M i 0 then 1 else 0 := by
    intro i hi
    have := slot_bit (w := ω) (X := M) (i := 0) (c := 1) (Nat.one_lt_two_pow hω.ne') hω hi
    rw [bt_slot hω] at this
    rw [← this]
    congr 1
    show M &&& _ = 1 * ((M >>> 0) &&& _)
    rw [Nat.shiftRight_zero, Nat.one_mul]
  have hM : Nat.land M (ones ω L) < 2 ^ (ω * L) := lt_of_le_of_lt Nat.and_le_right (ones_lt ω L hω)
  rw [slot_lo hω hl, slot_sub (L := L) (lor_lt hA (con_lt hω (half_lt hω))) hM hl, slot_top hω hl, hm l hl]
  intro i hi
  rw [hm i hi, slot_top hω hi]
  split_ifs <;> omega

theorem slot_blw {C c : ℕ} (hC : C < 2 ^ (ω * L)) (hl : l < L) (hc : c < ω) (h : slot ω C l = 2 ^ c) :
    slot ω (blw ω (ones ω L) C) l = 2 ^ c - 1 := by
  have hω : 0 < ω := by omega
  have h3 := half_pos ω
  unfold blw
  rw [slot_lo hω hl, slot_sub (L := L) (lor_lt hC (con_lt hω (half_lt hω))) (ones_lt ω L hω) hl, slot_top hω hl, slot_ones hω hl, h]
  · rcases Nat.lt_or_ge c (ω - 1) with h1 | h1
    · have h4 : 2 ^ c < half ω := by rw [half_eq]; exact Nat.pow_lt_pow_right (by decide) h1
      have h5 := Nat.two_pow_pos c
      rw [Nat.mod_eq_of_lt h4, show 2 ^ c + half ω - 1 = 2 ^ c - 1 + half ω by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have h4 : 2 ^ c = half ω := by rw [half_eq, show c = ω - 1 by omega]
      rw [h4, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  · intro i hi
    rw [slot_ones hω hi, slot_top hω hi]; omega

theorem bt_next {X j : ℕ} (hl : l < L) (hj : j < ω) : bt ω (next ω (ones ω L) X) l j = (decide (j = 0) || bt ω X l (j - 1)) := by
  have hω : 0 < ω := by omega
  unfold next
  rw [bt_lor, bt_ones hl hj]
  have h1 : bt ω (Nat.shiftLeft (lo ω (ones ω L) X) 1) l j = (decide (1 ≤ ω * l + j) && (lo ω (ones ω L) X).testBit (ω * l + j - 1)) := by
    show ((lo ω (ones ω L) X) <<< 1).testBit _ = _
    rw [Nat.testBit_shiftLeft]
  rw [h1]
  by_cases h0 : j = 0
  · simp [h0]
  · have e : ω * l + j - 1 = ω * l + (j - 1) := by omega
    have h2 : bt ω (lo ω (ones ω L) X) l (j - 1) = bt ω X l (j - 1) := by
      unfold lo
      rw [bt_land, bt_con hl (low_lt hω) (by omega), low_eq, Nat.testBit_two_pow_sub_one, decide_eq_true (by omega), Bool.and_true]
    rw [e, show (lo ω (ones ω L) X).testBit (ω * l + (j - 1)) = bt ω (lo ω (ones ω L) X) l (j - 1) from rfl, h2]
    simp [h0, show 1 ≤ ω * l + j by omega]

theorem orN_succ (f : ℕ → ℕ) (n : ℕ) : orN f (n + 1) = Nat.lor (orN f n) (f n) := rfl

theorem bt_orN (f : ℕ → ℕ) (n l j : ℕ) : bt ω (orN f n) l j = true ↔ ∃ i, i < n ∧ bt ω (f i) l j = true := by
  induction n with
  | zero => simp [orN]
  | succ n ih =>
    rw [orN_succ, bt_lor, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, by omega, h⟩
      · exact ⟨n, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      by_cases e : i = n
      · exact Or.inr (e ▸ h)
      · exact Or.inl ⟨i, by omega, h⟩

theorem bt_sel (f : ℕ → ℕ) (X : ℕ) {j : ℕ} (hl : l < L) (hj : j < ω) :
    bt ω (sel ω (ones ω L) f X) l j = true ↔ ∃ i, i < ω ∧ bt ω X l i = true ∧ bt ω (f i) l j = true := by
  unfold sel
  rw [bt_orN]
  constructor
  · rintro ⟨i, hi, h⟩
    rw [bt_land, bt_sp hl hi hj, Bool.and_eq_true] at h
    exact ⟨i, hi, h.2, h.1⟩
  · rintro ⟨i, hi, h1, h2⟩
    exact ⟨i, hi, by rw [bt_land, bt_sp hl hi hj, h1, h2]; rfl⟩

/-- The number in the bits `b, …, b + β - 1`. -/
def nib (ω β X l b : ℕ) : ℕ := Nat.rec 0 (fun i s => s + 2 ^ i * (bt ω X l (b + i)).toNat) β

theorem nib_congr {β X Y a b k : ℕ} (h : ∀ j, k ≤ j → j < k + β → bt ω X a j = bt ω Y b j) : nib ω β X a k = nib ω β Y b k := by
  induction β with
  | zero => rfl
  | succ β ih =>
    show nib ω β X a k + _ = nib ω β Y b k + _
    rw [ih fun j h1 h2 => h j h1 (by omega), h (k + β) (by omega) (by omega)]

end General

variable {ω β L l : ℕ} [hw : Wd ω β]

theorem nib_lt (X l b : ℕ) : nib ω β X l b < ω := by
  have key : ∀ β, nib ω β X l b < 2 ^ β := by
    intro β
    induction β with
    | zero => exact Nat.one_pos
    | succ β ih =>
      show nib ω β X l b + 2 ^ β * _ < _
      rw [pow_succ]
      cases bt ω X l (b + β) <;> simp <;> omega
  calc _ < 2 ^ β := key β
    _ = ω := Wd.pow ω β

theorem oh_bits : ∀ b0 b1 b2 b3 : Bool, ∀ j, j < 16 →
    ((((true && (Nat.testBit 21845 j ^^ b0)) && (Nat.testBit 13107 j ^^ b1)) && (Nat.testBit 3855 j ^^ b2)) && (Nat.testBit 255 j ^^ b3)) =
      decide (j = 0 + 2 ^ 0 * b0.toNat + 2 ^ 1 * b1.toNat + 2 ^ 2 * b2.toNat + 2 ^ 3 * b3.toNat) := by
  decide

theorem oh_bits' : ∀ b0 b1 b2 b3 b4 : Bool, ∀ j, j < 32 →
    (((((true && (Nat.testBit 1431655765 j ^^ b0)) && (Nat.testBit 858993459 j ^^ b1)) && (Nat.testBit 252645135 j ^^ b2)) && (Nat.testBit 16711935 j ^^ b3)) &&
      (Nat.testBit 65535 j ^^ b4)) = decide (j = 0 + 2 ^ 0 * b0.toNat + 2 ^ 1 * b1.toNat + 2 ^ 2 * b2.toNat + 2 ^ 3 * b3.toNat + 2 ^ 4 * b4.toNat) := by
  decide +kernel

theorem pat_lt (ω i : ℕ) : pat ω i < 2 ^ ω := lt_of_le_of_lt (Nat.div_le_self _ _) (full_lt ω)

/-- The singleton of a label. -/
theorem bt_oh {D b j : ℕ} (hl : l < L) (hb : b + β ≤ ω) (hj : j < ω) : bt ω (oh ω β (ones ω L) D b) l j = decide (j = nib ω β D l b) := by
  have h0 : bt ω (Nat.mul (full ω) (ones ω L)) l j = true := by rw [bt_con hl (full_lt ω) hj, full_test hj]
  have hs : ∀ i, i < β → bt ω (Nat.xor (Nat.mul (pat ω i) (ones ω L)) (sp ω (ones ω L) (Nat.add b i) D)) l j = ((pat ω i).testBit j ^^ bt ω D l (b + i)) := fun i hi => by
    rw [bt_xor, bt_con hl (pat_lt ω i) hj, bt_sp hl (show Nat.add b i < ω from lt_of_lt_of_le (Nat.add_lt_add_left hi b) hb) hj]; rfl
  rcases hw.cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · show bt 16 (Nat.land (Nat.land (Nat.land (Nat.land _ _) _) _) _) l j = _
    rw [bt_land, bt_land, bt_land, bt_land, h0, hs 0 (by decide), hs 1 (by decide), hs 2 (by decide), hs 3 (by decide)]
    exact oh_bits _ _ _ _ j hj
  · show bt 32 (Nat.land (Nat.land (Nat.land (Nat.land (Nat.land _ _) _) _) _) _) l j = _
    rw [bt_land, bt_land, bt_land, bt_land, bt_land, h0, hs 0 (by decide), hs 1 (by decide), hs 2 (by decide), hs 3 (by decide), hs 4 (by decide)]
    exact oh_bits' _ _ _ _ _ j hj

end CAP.Lanes
