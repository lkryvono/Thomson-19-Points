module

public import CAP.Face.SideLane

/-! # Even and odd nodes together -/

@[expose] public noncomputable section
namespace CAP.Face
open Real K

local notation "W" => (18446744073709551616 : ℕ)
local notation "B" => (4294967296 : ℕ)
attribute [local irreducible] pk

structure LoP (c : Lo) : Prop where
  O : c.O = pk W 50 fun _ => 1
  H : c.H = pk W 50 fun _ => 9223372036854775808
  M : c.M = pk W 25 fun _ => 4294967295
  P1 : c.P1 = W ^ 25
  P2 : c.P2 = W ^ 50

theorem shift_mask : ∀ {n : ℕ} {u : ℕ → ℕ}, (∀ t < n, u t < 72057594037927936) →
    (pk W n u / 16777216) &&& pk W n (fun _ => 4294967295) = pk W n fun t => u t / 16777216 := by
  intro n
  induction n with
  | zero => intro u _; simp [pk]
  | succ n ih =>
    intro u h
    have u0 := h 0 (by omega)
    have r := ih (u := fun t => u (t + 1)) fun t ht => h (t + 1) (by omega)
    simp only [pk]
    rw [← r]
    generalize pk W n (fun i => u (i + 1)) = Q
    generalize pk W n (fun _ => 4294967295) = M
    have w : W = 2 ^ 64 := by norm_num
    have e1 : (u 0 + W * Q) / 16777216 / 2 ^ 64 = Q / 16777216 := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm 16777216, ← Nat.div_div_eq_div_mul, w, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt (show u 0 < 2 ^ 64 by omega), zero_add]
    have e2 : (u 0 + W * Q) / 16777216 = u 0 / 16777216 + 4294967296 * (256 * Q) := by
      rw [show W * Q = 16777216 * (1099511627776 * Q) by ring, Nat.add_mul_div_left _ _ (by norm_num)]; ring
    have m1 : (4294967295 + W * M) / 2 ^ 64 = M ∧ (4294967295 + W * M) % 2 ^ 64 = 4294967295 := by
      rw [w, Nat.add_mul_div_left _ _ (by norm_num), Nat.add_mul_mod_self_left]; norm_num
    have lt : u 0 / 16777216 < 4294967296 := by omega
    rw [← Nat.mod_add_div ((u 0 + W * Q) / 16777216 &&& (4294967295 + W * M)) (2 ^ 64), Nat.and_mod_two_pow, Nat.and_div_two_pow, e1, m1.1, m1.2, e2, w]
    congr 1
    rw [show 4294967295 = 2 ^ 32 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by norm_num),
      show (2 : ℕ) ^ 32 = 4294967296 by norm_num, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]

/-- lane of the node `a` -/
def nl (a : ℕ) : ℕ := a / 2 + 25 * (a % 2)
theorem nl_lt {a : ℕ} (h : a < 50) : nl a < 50 := by unfold nl; omega

theorem mrg_sound {c : Lo} (P : LoP c) {v : ℕ → ℕ} (h : ∀ t < 50, v t < 72057594037927936) :
    mrg c (pk W 50 v) = pk B 50 fun a => v (nl a) / 16777216 := by
  have sp : pk W 50 v = pk W 25 v + W ^ 25 * pk W 25 fun i => v (25 + i) := pk_append W 25 25 v
  have l0 : pk W 25 v < W ^ 25 := pk_lt fun i hi => (h i (by omega)).trans (by norm_num)
  have p0 : 0 < W ^ 25 := Nat.pow_pos (by norm_num)
  unfold mrg
  rw [P.P1, P.M]
  generalize W ^ 25 = Z at *
  show ((pk W 50 v % Z) / 16777216 &&& pk W 25 _) + 4294967296 * ((pk W 50 v / Z) / 16777216 &&& pk W 25 _) = _
  have e1 : pk W 50 v % Z = pk W 25 v := by rw [sp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l0]
  have e2 : pk W 50 v / Z = pk W 25 fun i => v (25 + i) := by rw [sp, Nat.add_mul_div_left _ _ p0, Nat.div_eq_of_lt l0, zero_add]
  rw [e1, e2, shift_mask fun t ht => h t (by omega), shift_mask fun t ht => h (25 + t) (by omega), pk_mul, pk_add]
  have r := pk_rows B 2 25 (by norm_num) fun j k => v (j + 25 * k) / 16777216
  rw [show B ^ 2 = W by norm_num] at r
  show _ = pk B (2 * 25) _
  rw [show (fun a => v (nl a) / 16777216) = fun t => v (t / 2 + 25 * (t % 2)) / 16777216 from rfl, ← r]
  refine pk_congr fun i _ => ?_
  simp only [pk]
  rw [show i + 25 * (0 + 1) = 25 + i by ring]
  ring_nf
end CAP.Face
