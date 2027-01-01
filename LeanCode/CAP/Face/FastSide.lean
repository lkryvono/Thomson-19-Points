module

public import CAP.Face.FastPair
public import CAP.Face.SideMrg
public import CAP.Face.CubeReal

/-! # The vectors of the sides in the fast test -/

@[expose] public noncomputable section
namespace CAP.Face
open Real K

local notation "W" => (18446744073709551616 : ℕ)
local notation "B" => (4294967296 : ℕ)
attribute [local irreducible] pk

/-! ### Lanes of 64 bits that hold two lanes of 32 bits -/
theorem W_pow (i : ℕ) : W ^ i = B ^ (2 * i) := by rw [pow_mul, show B ^ 2 = W by norm_num]
theorem dgW (v i : ℕ) : dg W v i % B = dg B v (2 * i) := by
  unfold dg; rw [Nat.mod_mod_of_dvd _ (by norm_num), W_pow]
theorem dgW' (v i : ℕ) : dg W (v >>> 32) i % B = dg B v (2 * i + 1) := by
  rw [dgW, Nat.shiftRight_eq_div_pow, dg_succ]
theorem dg_shift24 (x i : ℕ) : dg W (x >>> 24) i % B = dg W x i / 16777216 % B := by
  unfold dg
  rw [Nat.mod_mod_of_dvd _ (by norm_num), Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul,
    show W = 2 ^ 24 * 1099511627776 by norm_num, show 16777216 = 2 ^ 24 by norm_num, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (by norm_num)]
theorem dg_mod {b x n i : ℕ} (hi : i < n) : dg b (x % b ^ n) i = dg b x i := by
  unfold dg
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hi
  rw [show i + k + 1 = i + (k + 1) by ring, pow_add, Nat.mod_mul_right_div_self, pow_succ', Nat.mod_mul_right_mod]
theorem dg_div (b x n i : ℕ) : dg b (x / b ^ n) i = dg b x (n + i) := by
  unfold dg; rw [Nat.div_div_eq_div_mul, ← pow_add]
theorem land32 (n x : ℕ) : x &&& pk W n (fun _ => 4294967295) = pk W n fun i => dg W x i % B := by
  have := land_low (w := 64) (k := 32) (by norm_num) (n := n) (x := x)
  norm_num at this
  exact this
theorem two1920 : (2 : ℕ) ^ 1600 = W ^ 25 := by rw [show W = 2 ^ 64 by norm_num, ← pow_mul]
theorem two1920' : (2 : ℕ) ^ 1600 = B ^ 50 := by rw [show B = 2 ^ 32 by norm_num, ← pow_mul]
theorem two3840 : (2 : ℕ) ^ 3200 = W ^ 50 := by rw [show W = 2 ^ 64 by norm_num, ← pow_mul]

/-- the node of the lane `j` -/
def nn (j : ℕ) : ℕ := 2 * (j % 25) + j / 25
theorem nn_nl {a : ℕ} (h : a < 50) : nn (nl a) = a := by unfold nn nl; omega
theorem nn_lt {j : ℕ} (h : j < 50) : nn j < 50 := by unfold nn; omega
theorem spd_eq {c : Sc} (hM : c.M = pk W 25 fun _ => 4294967295) (v : ℕ) : spd c v = pk W 50 fun j => dg B v (nn j) := by
  unfold spd
  show (v &&& c.M) + ((v >>> 32) &&& c.M) <<< 1600 = _
  rw [hM, land32, land32, Nat.shiftLeft_eq, two1920, mul_comm, show 50 = 25 + 25 by norm_num, pk_append]
  congr 1
  · exact pk_congr fun i hi => by rw [dgW]; unfold nn; congr 1; omega
  · congr 1; exact pk_congr fun i hi => by rw [dgW']; unfold nn; congr 1; omega
/-- the values of the nodes after the shift, 32 bits each -/
theorem mrF_eq {c : Lo} (P : LoP c) {u : ℕ → ℕ} (hu : ∀ j < 50, u j < W) : mrF c (pk W 50 u) = pk B 50 fun a => u (nl a) / 16777216 % B := by
  have d : ∀ i < 50, dg W (pk W 50 u) i = u i := fun i hi => dg_pk hu hi
  generalize pk W 50 u = T at d ⊢
  unfold mrF
  show ((T % c.P1) >>> 24 &&& c.M) + ((T >>> 1624) &&& c.M) <<< 32 = _
  rw [P.P1, P.M, show T >>> 1624 = (T / W ^ 25) >>> 24 by rw [← two1920, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_add], land32, land32, Nat.shiftLeft_eq,
    mul_comm _ (2 ^ 32), show (2 : ℕ) ^ 32 = B by norm_num, pk_mul, pk_add]
  have r := pk_rows B 2 25 (by norm_num) fun j k => u (j + 25 * k) / 16777216 % B
  rw [show B ^ 2 = W by norm_num] at r
  show _ = pk B (2 * 25) _
  rw [show (fun a => u (nl a) / 16777216 % B) = fun t => u (t / 2 + 25 * (t % 2)) / 16777216 % B from rfl, ← r]
  refine pk_congr fun i hi => ?_
  simp only [pk]
  rw [dg_shift24, dg_shift24, dg_mod hi, dg_div, d i (by omega), d (25 + i) (by omega), show i + 25 * (0 + 1) = 25 + i by ring]
  ring_nf

/-! ### The losses -/
/-- what the shared constants are; `hat`, `gg`: hats of the multiplier and losses of its slopes in lanes, `e`: credits -/
structure ScP (n far o1 o2 oc : ℕ) (R : List Row) (hats : List ℕ) (c : Sc) (bb : ℕ → ℕ) (hk gk : ℕ → ℕ → ℕ) (e : ℕ → ℕ) : Prop where
  BB : c.BB = pk W 100 bb
  h0 : c.h0 = pk W 100 (hk 0)
  h1 : c.h1 = pk W 100 (hk 1)
  h2 : c.h2 = pk W 100 (hk 2)
  h3 : c.h3 = pk W 100 (hk 3)
  h4 : c.h4 = pk W 100 (hk 4)
  h5 : c.h5 = pk W 100 (hk 5)
  g0 : c.g0 = pk W 100 (gk 0)
  g1 : c.g1 = pk W 100 (gk 1)
  g2 : c.g2 = pk W 100 (gk 2)
  g3 : c.g3 = pk W 100 (gk 3)
  g4 : c.g4 = pk W 100 (gk 4)
  g5 : c.g5 = pk W 100 (gk 5)
  M : c.M = pk W 25 fun _ => 4294967295
  H : c.H = pk B 50 fun _ => 2147483648
  E : c.E = pk B 50 e
  e1 : ∀ a < 50, e a ≤ 2097151
  eR : ∀ i, i + 1 < n → (R.getD i r0).e ≤ e i
  lo : ∀ j < 100, 4629700416936869888 ≤ bb j
  hi : ∀ j < 100, bb j ≤ 9230372036854775808
  hl : ∀ k < 6, ∀ j < 100, hk k j ≤ 4398046511104
  gl : ∀ k < 6, ∀ j < 100, gk k j ≤ 4398046511104
  hz : ∀ k < 6, ∀ j < 50, hk k (50 + j) = 0
  gz : ∀ k < 6, ∀ j < 50, gk k j = 0
  hat : ∀ k < 6, ∀ a < n, hk k (nl a) = 4294967296 * ln (hats.getD k 0) a
  slope : ∀ nu : ℕ → ℕ, ∀ i, i + 1 < n → Nat.div ((Nat.sub (1024 * dt nu fun k => ln (hats.getD k 0) i) (1024 * dt nu fun k => ln (hats.getD k 0) (i + 1)) *
    Nat.sub (R.getD (i+1) r0).x (R.getD i r0).x) * 262144) far ≤
      (nu 0 - nu 1) * gk 0 (50 + nl i) + ((nu 1 - nu 2) * gk 1 (50 + nl i) + ((nu 2 - nu 3) * gk 2 (50 + nl i) + ((nu 3 - nu 4) * gk 3 (50 + nl i) +
        ((nu 4 - nu 5) * gk 4 (50 + nl i) + nu 5 * gk 5 (50 + nl i)))))
  nd : ∀ a < n, bb (nl a) + (o1 * (R.getD a r0).P.getD 1 0 + o2 * ((R.getD a r0).P.getD 3 0 + (R.getD a r0).P.getD 5 0 + (R.getD a r0).P.getD 7 0 +
    (R.getD a r0).P.getD 9 0 + (R.getD a r0).P.getD 11 0)) ≤ 9223372036854775808 + (R.getD a r0).I + oc + (o1 + 5 * o2) * 16777216
  iv : ∀ i, i + 1 < n → bb (50 + nl i) + (R.getD i r0).C + 1 + (o1 * (R.getD i r0).Q.getD 1 0 + o2 * ((R.getD i r0).Q.getD 3 0 + (R.getD i r0).Q.getD 5 0 +
    (R.getD i r0).Q.getD 7 0 + (R.getD i r0).Q.getD 9 0 + (R.getD i r0).Q.getD 11 0)) ≤ 9223372036854775808 + (o1 + 5 * o2) * 16777216

/-- the losses: 50 numbers `l` at the nodes, `l'` on the intervals, unit `2^-40` -/
structure LosP (m : ℕ) (e : ℕ → ℕ) (l l' : ℕ) : Prop where
  a : ∀ a < 50, dg B l a < 2147483648
  b : ∀ a < 50, dg B l' a < 2147483648
  c : ∀ a < 50, dg B l' a ≤ dg B l a
  d : ∀ a < 49, dg B l' a ≤ dg B l (a + 1)
  e : ∀ a < 50, m * e a ≤ dg B l' a
theorem lt_of_shift {x k : ℕ} (h : x >>> k = 0) : x < 2 ^ k := by
  rw [Nat.shiftRight_eq_div_pow] at h
  exact (Nat.div_eq_zero_iff.mp h).resolve_left (by positivity)
theorem low31 {v : ℕ} (hv : v < B ^ 50) (h : v &&& pk B 50 (fun _ => 2147483648) = 0) : ∀ a < 50, dg B v a < 2147483648 := fun a ha => by
  have e := pk_dg hv
  rw [← e] at h
  have w : (2 : ℕ) ^ 32 = B := by norm_num
  have := zero_lanes (w := 32) (n := 50) (f := dg B v) (h := fun _ => 2147483648) (fun i _ => by rw [w]; exact dg_lt (by norm_num) _ _) (fun _ _ => by norm_num) (by rw [w]; exact h) a ha
  exact lt_of_high (w := 32) (k := 31) (by norm_num) (by rw [w]; exact dg_lt (by norm_num) _ _) this
theorem losOK_sound {n far o1 o2 oc : ℕ} {R : List Row} {hats : List ℕ} {c : Sc} {bb : ℕ → ℕ} {hk gk : ℕ → ℕ → ℕ} {e : ℕ → ℕ} (P : ScP n far o1 o2 oc R hats c bb hk gk e)
    {m l l' : ℕ} (hm : m ≤ 1024) (h : losOK c m l l' = true) : LosP m e l l' := by
  unfold losOK at h
  simp only [Bool.and_eq_true, noB_iff, allB_iff] at h
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7⟩ := h
  have h3 : l >>> 1600 = 0 := Nat.eq_of_beq_eq_true h3
  have h4 : l' >>> 1568 = 0 := Nat.eq_of_beq_eq_true h4
  have l1 : l < B ^ 50 := by rw [← two1920']; exact lt_of_shift h3
  have l2' : l' < B ^ 49 := by have := lt_of_shift h4; rwa [show (2 : ℕ) ^ 1568 = B ^ 49 by rw [show B = 2 ^ 32 by norm_num, ← pow_mul]] at this
  have l2 : l' < B ^ 50 := l2'.trans_le (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  rw [P.H] at h1 h2 h5 h6 h7
  have a1 := low31 l1 h1
  have a2 := low31 l2 h2
  have e1 := pk_dg l1
  have e2 := pk_dg l2
  have lt : ∀ {f : ℕ → ℕ}, (∀ a < 50, f a < 2147483648) → ∀ a < 50, ∀ g, f a + 2147483648 - g < B := fun {f} h a ha g => by have := h a ha; omega
  have h5 : (l + pk B 50 (fun _ => 2147483648) - l') &&& pk B 50 (fun _ => 2147483648) = pk B 50 fun _ => 2147483648 := h5
  have h6 : (l + pk B 50 (fun _ => 2147483648) - l' <<< 32) &&& pk B 50 (fun _ => 2147483648) = pk B 50 fun _ => 2147483648 := h6
  have h7 : (l' + pk B 50 (fun _ => 2147483648) - m * c.E) &&& pk B 50 (fun _ => 2147483648) = pk B 50 fun _ => 2147483648 := h7
  refine ⟨a1, a2, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · rw [← e1, ← e2, pk_add, pk_sub fun i hi => by have := a2 i hi; omega] at h5
    have := top_lanes' (t := h5) (hf := fun i hi => lt a1 i hi _) a ha
    have := a2 a ha
    omega
  · have sh : l' <<< 32 = pk B 50 fun i => if i = 0 then 0 else dg B l' (i - 1) := by
      rw [Nat.shiftLeft_eq, show (2 : ℕ) ^ 32 = B by norm_num, mul_comm]
      nth_rewrite 1 [← pk_dg l2']
      show _ = pk B (49 + 1) _
      rw [pk_succ B 49, if_pos rfl, zero_add]
      congr 1
    rw [sh, ← e1, pk_add, pk_sub fun i hi => by
      split_ifs
      · omega
      · have := a2 (i - 1) (by omega); omega] at h6
    have := top_lanes' (t := h6) (hf := fun i hi => lt a1 i hi _) (a + 1) (by omega)
    rw [if_neg (by omega), Nat.add_sub_cancel] at this
    have := a2 a (by omega)
    omega
  · have b : ∀ i < 50, m * e i ≤ 2147482624 := fun i hi => (Nat.mul_le_mul hm (P.e1 i hi)).trans (by norm_num)
    rw [P.E, ← e2, pk_mul, pk_add, pk_sub fun i hi => by have := b i hi; omega] at h7
    have := top_lanes' (t := h7) (hf := fun i hi => lt a2 i hi _) a ha
    have := b a ha
    omega
end CAP.Face
