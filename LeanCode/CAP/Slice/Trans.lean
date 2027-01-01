module

public import CAP.Slice.Bits

/-! # From lanes to planes

`K = 32 m` lanes of 32 bits become 32 blocks of `K` bits: the block `b` holds the bits `b` of all lanes. The lane `m g + l` has the place `32 l + g` in a block. -/

@[expose] public section
namespace CAP.Slice
open CAP CAP.Lanes

variable {K m : ℕ}
theorem dsw_bit {X s M a : ℕ} (h : M.testBit a = true → ¬(s ≤ a ∧ M.testBit (a - s) = true)) : (dsw X s M).testBit a =
    if M.testBit a = true then X.testBit (a + s) else if s ≤ a ∧ M.testBit (a - s) = true then X.testBit (a - s) else X.testBit a := by
  unfold dsw
  simp only [xor_bit, land_bit, shr_bit, shl_bit]
  by_cases h1 : M.testBit a = true
  · have h2 := h h1
    rw [if_pos h1, h1, Bool.and_true, Nat.add_comm s a]
    have : (decide (s ≤ a) && ((X.testBit (a - s) ^^ X.testBit (s + (a - s))) && M.testBit (a - s))) = false := by
      by_cases c : s ≤ a
      · have : M.testBit (a - s) = false := by simpa using fun e => h2 ⟨c, e⟩
        rw [this]; simp
      · rw [decide_eq_false c]; rfl
    rw [this]; cases X.testBit a <;> cases X.testBit (a + s) <;> rfl
  · rw [if_neg h1, (Bool.not_eq_true _).mp h1, Bool.and_false]
    by_cases h2 : s ≤ a ∧ M.testBit (a - s) = true
    · rw [if_pos h2, decide_eq_true h2.1, h2.2, Nat.add_sub_cancel' h2.1]; cases X.testBit a <;> cases X.testBit (a - s) <;> rfl
    · rw [if_neg h2]
      have : (decide (s ≤ a) && ((X.testBit (a - s) ^^ X.testBit (s + (a - s))) && M.testBit (a - s))) = false := by
        by_cases c : s ≤ a
        · have : M.testBit (a - s) = false := by simpa using fun e => h2 ⟨c, e⟩
          rw [this]; simp
        · rw [decide_eq_false c]; rfl
      rw [this]; cases X.testBit a <;> rfl

/-- a union of blocks -/
theorem orN_blk {A : ℕ → ℕ} (hA : ∀ b, A b < 2 ^ K) (n v p : ℕ) (hp : p < K) :
    (orN (fun b => Nat.shiftLeft (A b) (Nat.mul K b)) n).testBit (K * v + p) = (decide (v < n) && (A v).testBit p) := by
  induction n with
  | zero => exact (Nat.zero_testBit _).trans (by simp)
  | succ n ih =>
    rw [orN_succ, lor_bit, ih, shl_blk (hA n) hp]
    by_cases h : v = n
    · subst h; simp
    · rw [decide_eq_false h, Bool.false_and, Bool.or_false, decide_eq_decide.mpr (show v < n ↔ v < n + 1 by omega)]
theorem pt_bit : ∀ j < 5, ∀ g < 32, (pt j).testBit g = g.testBit j ∧ pt j < 2 ^ 32 := by decide +kernel
/-- the bits of the mask -/
theorem tm_bit (hK : K = 32 * m) {j : ℕ} (hj : j < 5) {b l g : ℕ} (hb : b < 32) (hl : l < m) (hg : g < 32) :
    (tm K j).testBit (K * b + (32 * l + g)) = (g.testBit j && !b.testBit j) := by
  have q : Nat.div K 32 = m := by show K / 32 = m; omega
  have A : ∀ b, (Bool.rec (Nat.mul (pt j) (ones 32 m)) 0 (tb b j) : ℕ) < 2 ^ K := fun b => by
    have := con_lt (ω := 32) (L := m) (by norm_num) (pt_bit j hj 0 (by norm_num)).2
    rw [← hK] at this
    cases tb b j
    · exact this
    · exact Nat.two_pow_pos K
  have e : tm K j = orN (fun b => Nat.shiftLeft (Bool.rec (Nat.mul (pt j) (ones 32 m)) 0 (tb b j)) (Nat.mul K b)) 32 := by
    unfold tm; rw [q]; congr 1; funext b; cases tb b j
    · rfl
    · exact (Nat.zero_shiftLeft _).symm
  rw [e, orN_blk A 32 b _ (by omega), decide_eq_true hb, Bool.true_and, tb_eq]
  cases b.testBit j
  · exact (bt_con (ω := 32) hl (pt_bit j hj 0 (by norm_num)).2 hg).trans (by rw [(pt_bit j hj g hg).1]; simp)
  · exact (Nat.zero_testBit _).trans (by simp)
theorem tm_ex (hK : K = 32 * m) {j : ℕ} (hj : j < 5) {a : ℕ} (h : (tm K j).testBit a = true) : a < 32 * K := by
  by_contra! c
  have q : 0 < K := by
    rcases Nat.eq_zero_or_pos K with z | z
    · subst z; exfalso
      have : ∀ b, (Bool.rec (Nat.shiftLeft (Nat.mul (pt j) (ones 32 (Nat.div 0 32))) (Nat.mul 0 b)) 0 (tb b j) : ℕ) = 0 := fun b => by
        cases tb b j
        · show (pt j * ones 32 0) <<< (0 * b) = 0
          rw [show ones 32 0 = 0 by decide +kernel]; simp
        · rfl
      have : tm 0 j = 0 := by
        unfold tm; simp only [this]; decide
      rw [this, Nat.zero_testBit] at h; cases h
    · exact z
  have A : ∀ b, (Bool.rec (Nat.mul (pt j) (ones 32 (Nat.div K 32))) 0 (tb b j) : ℕ) < 2 ^ K := fun b => by
    have := con_lt (ω := 32) (L := Nat.div K 32) (by norm_num) (pt_bit j hj 0 (by norm_num)).2
    rw [show 32 * Nat.div K 32 = K by show 32 * (K / 32) = K; omega] at this
    cases tb b j
    · exact this
    · exact Nat.two_pow_pos K
  have e : tm K j = orN (fun b => Nat.shiftLeft (Bool.rec (Nat.mul (pt j) (ones 32 (Nat.div K 32))) 0 (tb b j)) (Nat.mul K b)) 32 := by
    unfold tm; congr 1; funext b; cases tb b j
    · rfl
    · exact (Nat.zero_shiftLeft _).symm
  rw [e, ← Nat.div_add_mod a K, orN_blk A 32 _ _ (Nat.mod_lt _ q), decide_eq_false (by rw [not_lt]; exact (Nat.le_div_iff_mul_le q).mpr c), Bool.false_and] at h
  cases h

/-- the exchange of the bit `j` of `b` with that of `g` -/
def sg (j b g : ℕ) : ℕ × ℕ := if b.testBit j = g.testBit j then (b, g) else (b ^^^ 2 ^ j, g ^^^ 2 ^ j)
theorem sg_lt : ∀ j < 5, ∀ b < 32, ∀ g < 32, (sg j b g).1 < 32 ∧ (sg j b g).2 < 32 := by decide +kernel
theorem sg_a1 : ∀ j < 5, ∀ b < 32, ∀ g < 32, g.testBit j = b.testBit j ∨ g.testBit j = false ∨ ((sg j b g).1 = b + 2 ^ j ∧ (sg j b g).2 + 2 ^ j = g) := by decide +kernel
theorem sg_a2 : ∀ j < 5, ∀ b < 32, ∀ g < 32, g.testBit j = b.testBit j ∨ g.testBit j = true ∨ ((sg j b g).1 + 2 ^ j = b ∧ (sg j b g).2 = g + 2 ^ j) := by decide +kernel
theorem sg_a3 : ∀ j < 5, ∀ b < 32, ∀ g < 32, g.testBit j = b.testBit j ∨ ((sg j b g).1.testBit j = g.testBit j ∧ (sg j b g).2.testBit j = b.testBit j) := by decide +kernel
theorem sg_ar : ∀ j < 5, ∀ b < 32, ∀ g < 32, (g.testBit j = true → b.testBit j = false → (sg j b g).1 = b + 2 ^ j ∧ (sg j b g).2 + 2 ^ j = g) ∧
    (g.testBit j = false → b.testBit j = true → (sg j b g).1 + 2 ^ j = b ∧ (sg j b g).2 = g + 2 ^ j) := fun j hj b hb g hg => by
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · exact ((sg_a1 j hj b hb g hg).resolve_left (by rw [h1, h2]; simp)).resolve_left (by rw [h1]; simp)
  · exact ((sg_a2 j hj b hb g hg).resolve_left (by rw [h1, h2]; simp)).resolve_left (by rw [h1]; simp)
theorem sg_tb : ∀ j < 5, ∀ b < 32, ∀ g < 32, g.testBit j ≠ b.testBit j → (sg j b g).1.testBit j = g.testBit j ∧ (sg j b g).2.testBit j = b.testBit j := fun j hj b hb g hg h =>
  (sg_a3 j hj b hb g hg).resolve_left h
theorem sg_all : ∀ b < 32, ∀ g < 32, (fun a : ℕ × ℕ => sg 0 a.1 a.2) ((fun a : ℕ × ℕ => sg 1 a.1 a.2) ((fun a : ℕ × ℕ => sg 2 a.1 a.2) ((fun a : ℕ × ℕ => sg 3 a.1 a.2) (sg 4 b g)))) = (g, b) := by decide +kernel
theorem sg_bits : ∀ j < 5, ∀ b < 32, ∀ g < 32, b.testBit j = g.testBit j → sg j b g = (b, g) := fun j _ b _ g _ h => if_pos h

theorem rnd_bit (hK : K = 32 * m) (X : ℕ) {j : ℕ} (hj : j < 5) {b l g : ℕ} (hb : b < 32) (hl : l < m) (hg : g < 32) :
    (rnd K X j).testBit (K * b + (32 * l + g)) = X.testBit (K * (sg j b g).1 + (32 * l + (sg j b g).2)) := by
  obtain ⟨g1, g2⟩ := sg_lt j hj b hb g hg
  obtain ⟨a1, a2⟩ := sg_ar j hj b hb g hg
  have K1 : 1 ≤ K := by omega
  have s0 : Nat.mul (Nat.sub K 1) (Nat.shiftLeft 1 j) = K * 2 ^ j - 2 ^ j := by rw [shl_one]; show (K - 1) * 2 ^ j = _; rw [Nat.sub_mul, one_mul]
  have p0 : 2 ^ j ≤ K * 2 ^ j := Nat.le_mul_of_pos_left _ K1
  have M := fun b l g hb hl hg => tm_bit hK hj (b := b) (l := l) (g := g) hb hl hg
  -- a bit of the mask `s` places below
  have low : ∀ a, K * 2 ^ j - 2 ^ j ≤ a → a = K * b + (32 * l + g) → (tm K j).testBit (a - (K * 2 ^ j - 2 ^ j)) = true → g.testBit j = false ∧ b.testBit j = true := fun a ha ea t => by
    have lt := tm_ex hK hj t
    generalize hc : a - (K * 2 ^ j - 2 ^ j) = c at t lt
    have c0 : c = K * (c / K) + (32 * (c % K / 32) + c % K % 32) := by rw [Nat.div_add_mod, Nat.div_add_mod]
    have c1 : c / K < 32 := (Nat.div_lt_iff_lt_mul K1).mpr lt
    have c2 : c % K / 32 < m := by have := Nat.mod_lt c K1; omega
    have c3 : c % K % 32 < 32 := Nat.mod_lt _ (by norm_num)
    rw [c0, M _ _ _ c1 c2 c3, Bool.and_eq_true, Bool.not_eq_true'] at t
    generalize c / K = b' at *
    generalize c % K / 32 = l' at *
    generalize c % K % 32 = g' at *
    obtain ⟨u1, u2⟩ := (sg_ar j hj b' c1 g' c3).1 t.1 t.2
    obtain ⟨v1, v2⟩ := sg_lt j hj b' c1 g' c3
    have e : K * (sg j b' g').1 + (32 * l' + (sg j b' g').2) = K * b + (32 * l + g) := by rw [u1, Nat.mul_add]; omega
    obtain ⟨w1, w2⟩ := blk (by omega) (by omega) e
    have w3 : (sg j b' g').2 = g := by omega
    have w := sg_tb j hj b' c1 g' c3 (by rw [t.1, t.2]; simp)
    rw [w1, w3, t.1, t.2] at w; exact ⟨w.2, w.1⟩
  unfold rnd
  rw [s0, dsw_bit fun h1 ⟨h2, h3⟩ => by
    rw [M b l g hb hl hg, Bool.and_eq_true] at h1
    rw [(low _ h2 rfl h3).1] at h1; exact Bool.noConfusion h1.1]
  rw [M b l g hb hl hg]
  cases eg : g.testBit j <;> cases eb : b.testBit j
  · rw [sg_bits j hj b hb g hg (eb.trans eg.symm), if_neg (by simp), if_neg fun ⟨h1, h2⟩ => by rw [(low _ h1 rfl h2).2] at eb; cases eb]
  · obtain ⟨u1, u2⟩ := a2 eg eb
    have e0 : K * b = K * (sg j b g).1 + K * 2 ^ j := by rw [← Nat.mul_add, u1]
    have e : K * b + (32 * l + g) - (K * 2 ^ j - 2 ^ j) = K * (sg j b g).1 + (32 * l + (sg j b g).2) := by rw [e0, u2]; omega
    have le : K * 2 ^ j - 2 ^ j ≤ K * b + (32 * l + g) := by rw [e0]; omega
    have t : (tm K j).testBit (K * b + (32 * l + g) - (K * 2 ^ j - 2 ^ j)) = true := by
      have w := sg_tb j hj b hb g hg (by rw [eg, eb]; simp)
      rw [e, M _ _ _ g1 hl g2, w.1, w.2, eg, eb]; rfl
    rw [if_neg (by simp), if_pos ⟨le, t⟩, e]
  · obtain ⟨u1, u2⟩ := a1 eg eb
    rw [if_pos (by simp)]
    congr 1
    rw [u1, Nat.mul_add]; omega
  · rw [sg_bits j hj b hb g hg (eb.trans eg.symm), if_neg (by simp), if_neg fun ⟨h1, h2⟩ => by rw [(low _ h1 rfl h2).1] at eg; cases eg]
/-- **The transposition.** -/
theorem trs_bit (hK : K = 32 * m) (X : ℕ) {b l g : ℕ} (hb : b < 32) (hl : l < m) (hg : g < 32) :
    (trs K X).testBit (K * b + (32 * l + g)) = X.testBit (32 * (m * g + l) + b) := by
  have r := fun X j (hj : j < 5) (a : ℕ × ℕ) (h : a.1 < 32 ∧ a.2 < 32) => rnd_bit hK X hj h.1 hl h.2
  have h4 := sg_lt 4 (by norm_num) b hb g hg
  have h3 := sg_lt 3 (by norm_num) _ h4.1 _ h4.2
  have h2 := sg_lt 2 (by norm_num) _ h3.1 _ h3.2
  have h1 := sg_lt 1 (by norm_num) _ h2.1 _ h2.2
  have e := sg_all b hb g hg
  unfold trs
  rw [r _ 4 (by norm_num) (b, g) ⟨hb, hg⟩, r _ 3 (by norm_num) _ h4, r _ 2 (by norm_num) _ h3, r _ 1 (by norm_num) _ h2, r _ 0 (by norm_num) _ h1]
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp only at e1 e2
  rw [e1, e2, hK]; congr 1; ring
end CAP.Slice
