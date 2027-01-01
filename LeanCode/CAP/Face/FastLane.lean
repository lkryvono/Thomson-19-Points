module

public import CAP.Face.FastKernel
public import CAP.Face.Harm
public import CAP.Face.Slab

/-! # Packed matrices of the fast test -/

@[expose] public noncomputable section
namespace CAP.Face
open K

local notation "W" => (18446744073709551616 : ℕ)
local notation "B" => (4294967296 : ℕ)
theorem pk_succ (b n : ℕ) (f : ℕ → ℕ) : pk b (n + 1) f = f 0 + b * pk b n fun i => f (i + 1) := rfl
attribute [local irreducible] pk

/-! ### Bits of lanes -/
theorem allB_iff {x H : ℕ} : allB x H = true ↔ x &&& H = H := ⟨Nat.eq_of_beq_eq_true, fun h => by unfold allB; exact (congrArg (Nat.beq · H) h).trans (Nat.beq_refl H)⟩
theorem noB_iff {x H : ℕ} : noB x H = true ↔ x &&& H = 0 := ⟨Nat.eq_of_beq_eq_true, fun h => by unfold noB; exact (congrArg (Nat.beq · 0) h).trans rfl⟩

section
variable {w n : ℕ} {f h : ℕ → ℕ}
theorem and_lanes (hf : ∀ i < n, f i < 2 ^ w) (hh : ∀ i < n, h i < 2 ^ w) (t : pk (2 ^ w) n f &&& pk (2 ^ w) n h = pk (2 ^ w) n h) :
    ∀ i < n, f i &&& h i = h i := by
  rw [pk_land hf hh] at t
  intro i hi
  have t : dg (2 ^ w) _ i = dg (2 ^ w) _ i := congrArg (fun T => dg (2 ^ w) T i) t
  rwa [dg_pk (fun j hj => lt_of_le_of_lt Nat.and_le_right (hh j hj)) hi, dg_pk hh hi] at t
theorem zero_lanes (hf : ∀ i < n, f i < 2 ^ w) (hh : ∀ i < n, h i < 2 ^ w) (t : pk (2 ^ w) n f &&& pk (2 ^ w) n h = 0) :
    ∀ i < n, f i &&& h i = 0 := by
  rw [pk_land hf hh] at t
  intro i hi
  have t : dg (2 ^ w) _ i = dg (2 ^ w) 0 i := congrArg (fun T => dg (2 ^ w) T i) t
  rwa [dg_pk (fun j hj => lt_of_le_of_lt Nat.and_le_right (hh j hj)) hi, show dg (2 ^ w) 0 i = 0 by unfold dg; simp] at t
/-- the same for an arbitrary number -/
theorem zero_dg {w : ℕ} (hw : 0 < w) : ∀ {n x : ℕ} {h : ℕ → ℕ}, (∀ i < n, h i < 2 ^ w) → x &&& pk (2 ^ w) n h = 0 → ∀ i < n, dg (2 ^ w) x i &&& h i = 0 := by
  intro n
  induction n with
  | zero => intro x h _ _ i hi; omega
  | succ n ih =>
    intro x h hh t
    rw [pk_succ] at t
    have h0 := hh 0 (by omega)
    have t1 := congrArg (· % 2 ^ w) t
    have t2 := congrArg (· / 2 ^ w) t
    simp only [Nat.and_mod_two_pow, Nat.and_div_two_pow, Nat.zero_mod, Nat.zero_div, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0,
      Nat.add_mul_div_left _ _ (show 0 < 2 ^ w by positivity), Nat.div_eq_of_lt h0, zero_add] at t1 t2
    intro i hi
    cases i with
    | zero => unfold dg; rw [pow_zero, Nat.div_one]; exact t1
    | succ i => rw [dg_succ]; exact ih (h := fun i => h (i + 1)) (fun i hi => hh (i + 1) (by omega)) t2 i (by omega)
/-- a number without the bits from `k` on -/
theorem lt_of_high {w k x : ℕ} (hk : k ≤ w) (hx : x < 2 ^ w) (h : x &&& (2 ^ w - 2 ^ k) = 0) : x < 2 ^ k := by
  have g : x / 2 ^ k &&& (2 ^ (w - k) - 1) = 0 := by
    have := congrArg (· / 2 ^ k) h
    simp only [Nat.and_div_two_pow, Nat.zero_div] at this
    have e : (2 ^ w - 2 ^ k) / 2 ^ k = 2 ^ (w - k) - 1 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [Nat.add_sub_cancel_left, pow_add, ← Nat.mul_sub_one, Nat.mul_div_cancel_left _ (by positivity)]
    rwa [e] at this
  have lt : x / 2 ^ k < 2 ^ (w - k) := Nat.div_lt_of_lt_mul (by rw [← pow_add, Nat.add_sub_cancel' hk]; exact hx)
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt lt] at g
  exact (Nat.div_eq_zero_iff.mp g).resolve_left (by positivity)
/-- the lowest `k` bits of the first `n` lanes -/
theorem land_low {k : ℕ} (hk : k ≤ w) : ∀ {n x : ℕ}, x &&& pk (2 ^ w) n (fun _ => 2 ^ k - 1) = pk (2 ^ w) n fun i => dg (2 ^ w) x i % 2 ^ k := by
  intro n
  induction n with
  | zero => intro x; simp [pk]
  | succ n ih =>
    intro x
    have p : 2 ^ k ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hk
    have p0 : 0 < 2 ^ k := by positivity
    have q0 : 0 < 2 ^ w := by positivity
    have r := ih (x := x / 2 ^ w)
    simp only [pk]
    have e : (fun i => dg (2 ^ w) x (i + 1) % 2 ^ k) = fun i => dg (2 ^ w) (x / 2 ^ w) i % 2 ^ k := funext fun i => by rw [dg_succ]
    rw [e, ← r]
    generalize pk (2 ^ w) n (fun _ => 2 ^ k - 1) = M
    rw [← Nat.mod_add_div (x &&& (2 ^ k - 1 + 2 ^ w * M)) (2 ^ w), Nat.and_mod_two_pow, Nat.and_div_two_pow, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show 2 ^ k - 1 < 2 ^ w by omega),
      Nat.add_mul_div_left _ _ q0, Nat.div_eq_of_lt (show 2 ^ k - 1 < 2 ^ w by omega), zero_add, Nat.and_two_pow_sub_one_eq_mod]
    unfold dg
    rw [pow_zero, Nat.div_one]
end

/-- the test of the highest bits of lanes with 64 bits -/
theorem top_lanes {n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < W) (t : pk W n f &&& pk W n (fun _ => 9223372036854775808) = pk W n fun _ => 9223372036854775808) :
    ∀ i < n, 9223372036854775808 ≤ f i := fun i hi => by
  have w : (2 : ℕ) ^ 64 = W := by norm_num
  have := and_lanes (w := 64) (n := n) (f := f) (h := fun _ => 9223372036854775808) (fun j hj => by rw [w]; exact hf j hj) (fun _ _ => by norm_num) (by rw [w]; exact t) i hi
  rw [← this]; exact Nat.and_le_left
/-- the test of the highest bits of lanes with 32 bits -/
theorem top_lanes' {n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < B) (t : pk B n f &&& pk B n (fun _ => 2147483648) = pk B n fun _ => 2147483648) :
    ∀ i < n, 2147483648 ≤ f i := fun i hi => by
  have w : (2 : ℕ) ^ 32 = B := by norm_num
  have := and_lanes (w := 32) (n := n) (f := f) (h := fun _ => 2147483648) (fun j hj => by rw [w]; exact hf j hj) (fun _ _ => by norm_num) (by rw [w]; exact t) i hi
  rw [← this]; exact Nat.and_le_left

/-! ### Matrices with 19 rows of 20 lanes -/
def mt (F : ℕ → ℕ → ℕ) : ℕ := pk W 380 fun t => F (t / 20) (t % 20)
theorem mt_congr {F G : ℕ → ℕ → ℕ} (h : ∀ i < 19, ∀ j < 20, F i j = G i j) : mt F = mt G := pk_congr fun t ht => h _ (by omega) _ (by omega)
theorem mt_add (F G : ℕ → ℕ → ℕ) : mt F + mt G = mt fun i j => F i j + G i j := pk_add ..
theorem mt_mul (c : ℕ) (F : ℕ → ℕ → ℕ) : c * mt F = mt fun i j => c * F i j := pk_mul ..
theorem mt_sub {F G : ℕ → ℕ → ℕ} (h : ∀ i < 19, ∀ j < 20, G i j ≤ F i j) : mt F - mt G = mt fun i j => F i j - G i j := pk_sub fun t ht => h _ (by omega) _ (by omega)
theorem mt_zero : mt (fun _ _ => 0) = 0 := pk_zero ..
theorem lnS_mt {F : ℕ → ℕ → ℕ} (h : ∀ i < 19, ∀ j < 20, F i j < W) {i j : ℕ} (hi : i < 19) (hj : j < 20) : lnS (mt F) (64 * (20 * i + j)) = F i j := by
  show lw _ _ = _
  rw [lw_eq, mt, dg_pk (fun t ht => h _ (by omega) _ (by omega)) (by omega)]
  congr 1 <;> omega
theorem pk_outer (b n m : ℕ) (hn : 0 < n) (f g : ℕ → ℕ) : pk (b ^ n) m f * pk b n g = pk b (n * m) fun t => f (t / n) * g (t % n) := by
  rw [mul_comm, pk_mul, ← pk_rows b n m hn fun j k => f j * g k]
  exact pk_congr fun j _ => by rw [mul_comm, pk_mul]
theorem mt_outer (f g : ℕ → ℕ) : pk (W ^ 20) 19 f * pk W 20 g = mt fun i j => f i * g j := pk_outer W 20 19 (by norm_num) f g
/-- a function on `0, …, 18`, continued by zero -/
def cut (f : ℕ → ℕ) (j : ℕ) : ℕ := if j < 19 then f j else 0
theorem cut_lt {f : ℕ → ℕ} {j : ℕ} (h : j < 19) : cut f j = f j := if_pos h
theorem cut_ge {f : ℕ → ℕ} {j : ℕ} (h : ¬ j < 19) : cut f j = 0 := if_neg h
theorem pk_cut (b m : ℕ) (f : ℕ → ℕ) (h : 19 ≤ m) : pk b 19 f = pk b m (cut f) := by
  rw [pk_extend (n := 19) (fun i hi => cut_ge (by omega)) h]
  exact pk_congr fun i hi => (cut_lt hi).symm

/-- what the constants are -/
structure McP (c : Mc) : Prop where
  M5 : c.M5 = pk W 5 fun _ => 65535
  M4 : c.M4 = pk W 4 fun _ => 65535
  Sp : c.Sp = pk (W ^ 19) 21 fun _ => 1
  Mk : c.Mk = 18446744073709551615 * pk (W ^ 20) 19 fun _ => 1
  O1 : c.O1 = pk W 19 fun _ => 1
  Oc : c.Oc = pk (W ^ 20) 19 fun _ => 1
  OO : c.OO = c.Oc * c.O1
  HH : c.HH = 9223372036854775808 * c.OO
  Mh : c.Mh = mt fun i j => if i ≠ j ∧ j < 19 then 2 ^ 64 - 2 ^ 28 else 0

/-- the entry `i` of a column -/
def colE (C i : ℕ) : ℕ := (C >>> (64 * (i % 5) + 16 * (i / 5))) % 65536
theorem colE_lt (C i : ℕ) : colE C i < 65536 := Nat.mod_lt _ (by norm_num)

section
variable {c : Mc} (P : McP c)
include P
theorem ex_part {C j n : ℕ} : (C >>> (16 * j)) &&& pk W n (fun _ => 65535) = pk W n fun w => (C >>> (64 * w + 16 * j)) % 65536 := by
  have := land_low (w := 64) (k := 16) (by norm_num) (n := n) (x := C >>> (16 * j))
  norm_num at this
  rw [this]
  refine pk_congr fun i _ => ?_
  unfold dg
  rw [Nat.mod_mod_of_dvd _ (by norm_num), Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, show W = 2 ^ 64 by norm_num, ← pow_mul, ← pow_add, add_comm]
theorem ex_eq (C : ℕ) : ex c C = pk W 19 (colE C) := by
  have s : pk W 19 (colE C) = pk W 5 (colE C) + W ^ 5 * (pk W 5 (fun i => colE C (5 + i)) + W ^ 5 * (pk W 5 (fun i => colE C (5 + (5 + i))) + W ^ 5 * pk W 4 fun i => colE C (5 + (5 + (5 + i))))) := by
    rw [show 19 = 5 + (5 + (5 + 4)) by norm_num, pk_append, pk_append, pk_append]
  have a0 := ex_part P (C := C) (j := 0) (n := 5)
  have a1 := ex_part P (C := C) (j := 1) (n := 5)
  have a2 := ex_part P (C := C) (j := 2) (n := 5)
  have a3 := ex_part P (C := C) (j := 3) (n := 4)
  norm_num at a0 a1 a2 a3
  unfold ex
  show (C &&& c.M5) + (((C >>> 16) &&& c.M5) <<< 320 + (((C >>> 32) &&& c.M5) <<< 640 + ((C >>> 48) &&& c.M4) <<< 960)) = _
  rw [P.M5, P.M4, a0, a1, a2, a3, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, s]
  have c0 : pk W 5 (fun w => (C >>> (64 * w)) % 65536) = pk W 5 (colE C) := pk_congr fun i hi => by
    unfold colE; rw [show i % 5 = i by omega, show i / 5 = 0 by omega, mul_zero, add_zero]
  have c1 : pk W 5 (fun w => (C >>> (64 * w + 16)) % 65536) = pk W 5 fun i => colE C (5 + i) := pk_congr fun i hi => by
    unfold colE; rw [show (5 + i) % 5 = i by omega, show (5 + i) / 5 = 1 by omega]
  have c2 : pk W 5 (fun w => (C >>> (64 * w + 32)) % 65536) = pk W 5 fun i => colE C (5 + (5 + i)) := pk_congr fun i hi => by
    unfold colE; rw [show (5 + (5 + i)) % 5 = i by omega, show (5 + (5 + i)) / 5 = 2 by omega]
  have c3 : pk W 4 (fun w => (C >>> (64 * w + 48)) % 65536) = pk W 4 fun i => colE C (5 + (5 + (5 + i))) := pk_congr fun i hi => by
    unfold colE; rw [show (5 + (5 + (5 + i))) % 5 = i by omega, show (5 + (5 + (5 + i))) / 5 = 3 by omega]
  rw [c0, c1, c2, c3]
  generalize pk W 5 (colE C) = x0
  generalize pk W 5 (fun i => colE C (5 + i)) = x1
  generalize pk W 5 (fun i => colE C (5 + (5 + i))) = x2
  generalize pk W 4 (fun i => colE C (5 + (5 + (5 + i)))) = x3
  have w : (2 : ℕ) ^ 320 = W ^ 5 := by rw [show W = 2 ^ 64 by norm_num, ← pow_mul]
  rw [show (2 : ℕ) ^ 640 = 2 ^ 320 * 2 ^ 320 from (pow_add 2 320 320), show (2 : ℕ) ^ 960 = 2 ^ 320 * (2 ^ 320 * 2 ^ 320) by rw [← pow_add, ← pow_add], w]
  generalize W ^ 5 = Z
  ring
theorem spr_eq {f : ℕ → ℕ} (h : ∀ i < 19, f i < W) : spr c (pk W 19 f) = pk (W ^ 20) 19 f := by
  have w : (2 : ℕ) ^ 64 = W := by norm_num
  have key : (pk W 19 (cut f) * pk (W ^ 19) 21 fun _ => 1) &&& pk W 399 (fun t => if t % 20 = 0 ∧ t / 20 < 19 then 18446744073709551615 else 0) = pk (W ^ 20) 19 (cut f) := by
    have := pk_spread (w := 64) (N := 20) (m := 19) (f := cut f) (by norm_num) (by norm_num) (by norm_num) (fun i hi => by rw [cut_lt hi, w]; exact h i hi)
      (fun i hi => cut_ge (by omega))
    rw [w] at this
    exact this
  unfold spr
  show (pk W 19 f * c.Sp) &&& c.Mk = _
  have m : c.Mk = pk W 399 fun t => if t % 20 = 0 ∧ t / 20 < 19 then 18446744073709551615 else 0 := by
    rw [P.Mk, pk_mul, pk_extend (n := 380) (fun i hi => if_neg fun h => by omega) (by norm_num)]
    have := pk_rows W 20 19 (by norm_num) fun _ k => if k = 0 then 18446744073709551615 else 0
    rw [show 20 * 19 = 380 by norm_num] at this
    refine Eq.trans ?_ (this.trans (pk_congr fun t ht => ?_))
    · refine pk_congr fun j _ => ?_
      rw [pk_extend (n := 1) (fun i hi => if_neg (by omega)) (by norm_num)]; simp [pk]
    · have : t / 20 < 19 := by omega
      simp [this]
  rw [m, P.Sp, pk_congr (f := f) (g := cut f) fun i hi => (cut_lt hi).symm, key]
  exact pk_congr fun i hi => cut_lt hi
theorem spr_mul {f g : ℕ → ℕ} (h : ∀ i < 19, f i < W) : spr c (pk W 19 f) * pk W 19 g = mt fun i j => f i * cut g j := by
  rw [spr_eq P h, pk_cut W 20 g (by norm_num), mt_outer]
theorem O1_eq : c.O1 = pk W 20 (cut fun _ => 1) := by rw [P.O1, pk_cut W 20 _ (by norm_num)]
theorem OO_eq : c.OO = mt fun _ j => cut (fun _ => 1) j := by
  rw [P.OO, P.Oc, O1_eq P, mt_outer]; exact mt_congr fun i _ j _ => one_mul _
theorem HH_eq : c.HH = mt fun _ j => cut (fun _ => 9223372036854775808) j := by
  rw [P.HH, OO_eq P, mt_mul]; exact mt_congr fun i _ j _ => by unfold cut; split_ifs <;> rfl
end
end CAP.Face
