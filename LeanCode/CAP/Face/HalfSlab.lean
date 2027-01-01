module

public import CAP.Face.HalfKernel
public import CAP.Face.FastFace

/-! # The conditions of the second order from the test of the slabs -/

@[expose] public noncomputable section
namespace CAP.Face
open Real K

local notation "B" => (4294967296 : ℕ)
attribute [local irreducible] pk

/-! ### Shifts, windows and masks of the lanes -/
theorem pow32 (k : ℕ) : (2 : ℕ) ^ (32 * k) = B ^ k := by rw [pow_mul]; norm_num
theorem shr_lanes {n s : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < B) : pk B n f >>> (32 * s) = pk B n fun t => if t + s < n then f (t + s) else 0 := by
  rw [Nat.shiftRight_eq_div_pow, pow32]
  have lt : pk B n f / B ^ s < B ^ n := lt_of_le_of_lt (Nat.div_le_self _ _) (pk_lt h)
  rw [← pk_dg lt]
  refine pk_congr fun t ht => ?_
  rw [show dg B (pk B n f / B ^ s) t = dg B (pk B n f) (s + t) from dg_div ..]
  split_ifs with c
  · rw [add_comm s t]; exact dg_pk h c
  · unfold dg; rw [Nat.div_eq_of_lt (lt_of_lt_of_le (pk_lt h) (Nat.pow_le_pow_right (by norm_num) (by omega)))]
/-- a window of `m` lanes after the first `s` lanes -/
theorem win_lanes {n s m : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < B) (hs : s + m ≤ n) : (pk B n f >>> (32 * s)) % B ^ m = pk B m fun t => f (s + t) := by
  rw [Nat.shiftRight_eq_div_pow, pow32, ← pk_dg (Nat.mod_lt (pk B n f / B ^ s) (show 0 < B ^ m by positivity))]
  refine pk_congr fun t ht => ?_
  rw [dg_mod ht, dg_div]; exact dg_pk h (by omega)

theorem land_exc (x : ℕ) : x &&& 2147483640 = 8 * (x % 2147483648 / 8) := by
  have e : 2147483640 = 2 ^ 3 * (2 ^ 28 - 1) := by norm_num
  rw [← Nat.mod_add_div (x &&& 2147483640) (2 ^ 3), Nat.and_mod_two_pow, Nat.and_div_two_pow, e, Nat.mul_mod_right, Nat.and_zero, Nat.mul_div_cancel_left _ (by norm_num), Nat.and_two_pow_sub_one_eq_mod, zero_add]
  norm_num
  omega

/-- the excess of a lane over `2^31`, divided by 8 -/
def exc (n : ℕ → ℕ) (t : ℕ) : ℕ := n t % 2147483648 / 8
theorem exc_lt (n : ℕ → ℕ) (t : ℕ) : exc n t < 268435456 := by unfold exc; omega
theorem exc_le {n : ℕ → ℕ} {t : ℕ} (h : 2147483648 ≤ n t) (h' : n t < B) : 2147483648 + 8 * exc n t ≤ n t := by unfold exc; omega

/-- the mask of the rows `b0 ≤ b < b1` outside of `u0 ≤ b < u1` and the columns `c0 ≤ c < c1` -/
def msk (b0 b1 u0 u1 c0 c1 : ℕ) : ℕ := pk B NL fun t => if (b0 ≤ t / 52 ∧ t / 52 < b1 ∧ (t / 52 < u0 ∨ u1 ≤ t / 52)) ∧ c0 ≤ t % 52 ∧ t % 52 < c1 then 2147483648 else 0
theorem msk_test {f : ℕ → ℕ} {b0 b1 u0 u1 c0 c1 : ℕ} (h : ∀ i < NL, f i < B) (t : allB (pk B NL f) (msk b0 b1 u0 u1 c0 c1) = true) (h1 : b1 ≤ 50) (h2 : c1 ≤ 50) :
    ∀ b c, b0 ≤ b → b < b1 → (b < u0 ∨ u1 ≤ b) → c0 ≤ c → c < c1 → 2147483648 ≤ f (52 * b + c) := fun b c a1 a2 a5 a3 a4 => by
  rw [allB_iff] at t
  refine mask_test (p := fun t => (b0 ≤ t / 52 ∧ t / 52 < b1 ∧ (t / 52 < u0 ∨ u1 ≤ t / 52)) ∧ c0 ≤ t % 52 ∧ t % 52 < c1) h t (52 * b + c) (by show _ < 2600; omega) ?_
  rw [show (52 * b + c) / 52 = b by omega, show (52 * b + c) % 52 = c by omega]; exact ⟨⟨a1, a2, a5⟩, a3, a4⟩
/-- the mask of the first `w` rows of a window with `m` rows and the columns `c0 ≤ c < c1` -/
def mskW (m w c0 c1 : ℕ) : ℕ := pk B (52 * m) fun t => if t / 52 < w ∧ c0 ≤ t % 52 ∧ t % 52 < c1 then 2147483648 else 0
theorem mskW_test {f : ℕ → ℕ} {m w c0 c1 : ℕ} (h : ∀ i < 52 * m, f i < B) (t : allB (pk B (52 * m) f) (mskW m w c0 c1) = true) (h1 : w ≤ m) (h2 : c1 ≤ 50) :
    ∀ b c, b < w → c0 ≤ c → c < c1 → 2147483648 ≤ f (52 * b + c) := fun b c a1 a2 a3 => by
  rw [allB_iff] at t
  refine mask_test (p := fun t => t / 52 < w ∧ c0 ≤ t % 52 ∧ t % 52 < c1) h t (52 * b + c) (by omega) ?_
  rw [show (52 * b + c) / 52 = b by omega, show (52 * b + c) % 52 = c by omega]; exact ⟨a1, a2, a3⟩

/-! ### The conditions -/
/-- the losses at both sides of a node -/
def two (lam : ℕ → ℕ) (a : ℕ) : ℕ := lam a + if a = 0 then 0 else lam (a - 1)
theorem two_le {lam : ℕ → ℕ} (h : ∀ a, lam a ≤ 131072) (a : ℕ) : two lam a ≤ 262144 := by unfold two; have := h a; have := h (a - 1); split_ifs <;> omega
theorem le_two (lam : ℕ → ℕ) (a : ℕ) : lam a ≤ two lam a ∧ lam a ≤ two lam (a + 1) := by
  unfold two; exact ⟨Nat.le_add_right _ _, by rw [if_neg (Nat.succ_ne_zero a), Nat.add_sub_cancel]; exact Nat.le_add_left _ _⟩

section
variable (lam : ℕ → ℕ) (b0 b1 c0 c1 : ℕ)
/-- inside a slab -/
structure PlnP (r : ℕ → ℕ) : Prop where
  c : ∀ b c, b0 ≤ b → b < b1 → c0 ≤ c → c + 1 < c1 → lam c ≤ 4 * (r (52 * b + c) + r (52 * b + c + 1))
  b : ∀ b c, b0 ≤ b → b + 1 < b1 → c0 ≤ c → c < c1 → lam b ≤ 4 * (r (52 * b + c) + r (52 * (b + 1) + c))
  q : ∀ b c, b0 ≤ b → b + 1 < b1 → c0 ≤ c → c + 1 < c1 →
    lam b + lam c ≤ 2 * ((r (52 * b + c) + r (52 * b + c + 1)) + (r (52 * (b + 1) + c) + r (52 * (b + 1) + c + 1)))
/-- between two slabs with the loss `a` -/
structure CrsP (r r' : ℕ → ℕ) (a : ℕ) : Prop where
  n : ∀ b c, b0 ≤ b → b < b1 → c0 ≤ c → c < c1 → a ≤ 4 * (r (52 * b + c) + r' (52 * b + c))
  c : ∀ b c, b0 ≤ b → b < b1 → c0 ≤ c → c + 1 < c1 → a + lam c ≤ 2 * ((r (52 * b + c) + r (52 * b + c + 1)) + (r' (52 * b + c) + r' (52 * b + c + 1)))
  b : ∀ b c, b0 ≤ b → b + 1 < b1 → c0 ≤ c → c < c1 → a + lam b ≤ 2 * ((r (52 * b + c) + r (52 * (b + 1) + c)) + (r' (52 * b + c) + r' (52 * (b + 1) + c)))
  q : ∀ b c, b0 ≤ b → b + 1 < b1 → c0 ≤ c → c + 1 < c1 →
    a + lam b + lam c ≤ ((r (52 * b + c) + r (52 * b + c + 1)) + (r (52 * (b + 1) + c) + r (52 * (b + 1) + c + 1))) +
      ((r' (52 * b + c) + r' (52 * b + c + 1)) + (r' (52 * (b + 1) + c) + r' (52 * (b + 1) + c + 1)))
theorem PlnP.sub {r : ℕ → ℕ} (h : PlnP lam b0 b1 c0 c1 r) {b0' b1' c0' c1' : ℕ} (h1 : b0 ≤ b0') (h2 : b1' ≤ b1) (h3 : c0 ≤ c0') (h4 : c1' ≤ c1) : PlnP lam b0' b1' c0' c1' r :=
  ⟨fun b c a1 a2 a3 a4 => h.c b c (h1.trans a1) (a2.trans_le h2) (h3.trans a3) (a4.trans_le h4), fun b c a1 a2 a3 a4 => h.b b c (h1.trans a1) (a2.trans_le h2) (h3.trans a3) (a4.trans_le h4),
    fun b c a1 a2 a3 a4 => h.q b c (h1.trans a1) (a2.trans_le h2) (h3.trans a3) (a4.trans_le h4)⟩
theorem CrsP.sub {r r' : ℕ → ℕ} {a : ℕ} (h : CrsP lam b0 b1 c0 c1 r r' a) {b0' b1' c0' c1' : ℕ} (h1 : b0 ≤ b0') (h2 : b1' ≤ b1) (h3 : c0 ≤ c0') (h4 : c1' ≤ c1) : CrsP lam b0' b1' c0' c1' r r' a :=
  ⟨fun b c a1 a2 a3 a4 => h.n b c (h1.trans a1) (a2.trans_le h2) (h3.trans a3) (a4.trans_le h4), fun b c a1 a2 a3 a4 => h.c b c (h1.trans a1) (a2.trans_le h2) (h3.trans a3) (a4.trans_le h4),
    fun b c a1 a2 a3 a4 => h.b b c (h1.trans a1) (a2.trans_le h2) (h3.trans a3) (a4.trans_le h4), fun b c a1 a2 a3 a4 => h.q b c (h1.trans a1) (a2.trans_le h2) (h3.trans a3) (a4.trans_le h4)⟩
/-- all nodes of the rows with the property `S` are far above the bound -/
def BigP (S : ℕ → Prop) (r : ℕ → ℕ) (a : ℕ) : Prop := ∀ b c, b0 ≤ b → b < b1 → S b → c0 ≤ c → c < c1 → two lam b + two lam c + 2 * a ≤ 8 * r (52 * b + c)

variable {lam b0 b1 c0 c1} {S : ℕ → Prop} {r r' : ℕ → ℕ} {a : ℕ}
theorem BigP.mono {a' : ℕ} (h : BigP lam b0 b1 c0 c1 S r a) (l : a' ≤ a) : BigP lam b0 b1 c0 c1 S r a' := fun b c h1 h2 s h3 h4 => by have := h b c h1 h2 s h3 h4; omega
/-- the conditions for a cell whose rows are far above the bound -/
theorem BigP.pc (h : BigP lam b0 b1 c0 c1 S r a) {b c : ℕ} (h1 : b0 ≤ b) (h2 : b < b1) (s : S b) (h3 : c0 ≤ c) (h4 : c + 1 < c1) : lam c + 2 * a ≤ 4 * (r (52 * b + c) + r (52 * b + c + 1)) := by
  have x := h b c h1 h2 s h3 (by omega)
  have y := h b (c + 1) h1 h2 s (by omega) h4
  have := le_two lam c
  rw [← add_assoc] at y; omega
theorem BigP.pb (h : BigP lam b0 b1 c0 c1 S r a) {b c : ℕ} (h1 : b0 ≤ b) (h2 : b + 1 < b1) (s : S b) (s' : S (b + 1)) (h3 : c0 ≤ c) (h4 : c < c1) : lam b + 2 * a ≤ 4 * (r (52 * b + c) + r (52 * (b + 1) + c)) := by
  have x := h b c h1 (by omega) s h3 h4
  have y := h (b + 1) c (by omega) h2 s' h3 h4
  have := le_two lam b
  omega
theorem BigP.pq (h : BigP lam b0 b1 c0 c1 S r a) {b c : ℕ} (h1 : b0 ≤ b) (h2 : b + 1 < b1) (s : S b) (s' : S (b + 1)) (h3 : c0 ≤ c) (h4 : c + 1 < c1) :
    lam b + lam c + 2 * a ≤ 2 * ((r (52 * b + c) + r (52 * b + c + 1)) + (r (52 * (b + 1) + c) + r (52 * (b + 1) + c + 1))) := by
  have x := h b c h1 (by omega) s h3 (by omega)
  have y := h b (c + 1) h1 (by omega) s (by omega) h4
  have z := h (b + 1) c (by omega) h2 s' h3 (by omega)
  have w := h (b + 1) (c + 1) (by omega) h2 s' (by omega) h4
  have := le_two lam b
  have := le_two lam c
  rw [← add_assoc] at y w; omega
theorem BigP.pln (h : BigP lam b0 b1 c0 c1 (fun _ => True) r a) : PlnP lam b0 b1 c0 c1 r :=
  ⟨fun b c h1 h2 h3 h4 => by have := h.pc h1 h2 trivial h3 h4; omega, fun b c h1 h2 h3 h4 => by have := h.pb h1 h2 trivial trivial h3 h4; omega,
    fun b c h1 h2 h3 h4 => by have := h.pq h1 h2 trivial trivial h3 h4; omega⟩
theorem CrsP.symm (h : CrsP lam b0 b1 c0 c1 r r' a) : CrsP lam b0 b1 c0 c1 r' r a :=
  ⟨fun b c h1 h2 h3 h4 => by have := h.n b c h1 h2 h3 h4; omega, fun b c h1 h2 h3 h4 => by have := h.c b c h1 h2 h3 h4; omega,
    fun b c h1 h2 h3 h4 => by have := h.b b c h1 h2 h3 h4; omega, fun b c h1 h2 h3 h4 => by have := h.q b c h1 h2 h3 h4; omega⟩
theorem BigP.crs (h : BigP lam b0 b1 c0 c1 (fun _ => True) r a) (k : PlnP lam b0 b1 c0 c1 r') : CrsP lam b0 b1 c0 c1 r r' a :=
  ⟨fun b c h1 h2 h3 h4 => by have := h b c h1 h2 trivial h3 h4; omega,
    fun b c h1 h2 h3 h4 => by have := h.pc h1 h2 trivial h3 h4; have := k.c b c h1 h2 h3 h4; omega,
    fun b c h1 h2 h3 h4 => by have := h.pb h1 h2 trivial trivial h3 h4; have := k.b b c h1 h2 h3 h4; omega,
    fun b c h1 h2 h3 h4 => by have := h.pq h1 h2 trivial trivial h3 h4; have := k.q b c h1 h2 h3 h4; omega⟩
end

/-! ### The numbers that the faces share -/
structure HsP (h : Hs) (lam : ℕ → ℕ) : Prop where
  O : h.O = pk B NL fun _ => 1
  Mx : h.Mx = pk B NL fun _ => 2147483640
  H1 : h.H1 = pk B NL fun _ => 2147483648
  HC : h.HC = pk B NL fun t => 2147483648 - lam (t % 52)
  HB : h.HB = pk B NL fun t => 2147483648 - lam (t / 52)
  HQ : h.HQ = pk B NL fun t => 2147483648 - (lam (t / 52) + lam (t % 52))
  G : h.G = pk B NL fun t => two lam (t / 52) + (two lam (t % 52) + 8)
  V0 : h.V = pk B 50 (two lam)
  LV : ∀ a, b32 h.LV (32 * a) = lam a
  V : ∀ a, b32 h.V (32 * a) = two lam a
  lt : ∀ a, lam a ≤ 131072

/-- the window with the rows `w0 ≤ b < w0 + m`; the rows outside of `u0 ≤ b < u1` are far above the bound in every slab -/
structure WfP (w : Wf) (lam : ℕ → ℕ) (b0 b1 u0 u1 c0 c1 w0 m : ℕ) : Prop where
  Mo : w.Mo = msk b0 b1 u0 u1 c0 c1
  s : w.s = 32 * (52 * w0)
  P : w.P = B ^ (52 * m)
  Mw : w.Mw = mskW m m c0 c1
  Mc : w.Mc = mskW m m c0 (c1 - 1)
  Mb : w.Mb = mskW m (m - 1) c0 c1
  Mq : w.Mq = mskW m (m - 1) c0 (c1 - 1)
  O : w.O = pk B (52 * m) fun _ => 1
  Mx : w.Mx = pk B (52 * m) fun _ => 2147483640
  H1 : w.H1 = pk B (52 * m) fun _ => 2147483648
  G : w.G = pk B (52 * m) fun t => two lam (w0 + t / 52) + (two lam (t % 52) + 8)
  HC : w.HC = pk B (52 * m) fun t => 2147483648 - lam (t % 52)
  HB : w.HB = pk B (52 * m) fun t => 2147483648 - lam (w0 + t / 52)
  HQ : w.HQ = pk B (52 * m) fun t => 2147483648 - (lam (w0 + t / 52) + lam (t % 52))
  b50 : b1 ≤ 50
  c50 : c1 ≤ 50
  l0 : b0 ≤ w0
  l1 : w0 + m ≤ b1
  /-- pairs of rows that do not lie in the window -/
  g2 : ∀ b, b0 ≤ b → b + 1 < b1 → (w0 ≤ b ∧ b + 1 < w0 + m) ∨ (b < u0 ∨ u1 ≤ b) ∧ (b + 1 < u0 ∨ u1 ≤ b + 1)
  g1 : ∀ b, b0 ≤ b → b < b1 → (w0 ≤ b ∧ b < w0 + m) ∨ (b < u0 ∨ u1 ≤ b)

section
variable {w : Wf} {lam : ℕ → ℕ} {b0 b1 u0 u1 c0 c1 w0 m : ℕ} (W : WfP w lam b0 b1 u0 u1 c0 c1 w0 m) (lt : ∀ a, lam a ≤ 131072)
/-- the numbers of a slab close to the bound in the window -/
structure SmlP (w0 m : ℕ) (r : ℕ → ℕ) (E C Bb Q : ℕ) : Prop where
  fE : E = pk B (52 * m) fun t => r (52 * w0 + t)
  fC : C = pk B (52 * m) fun t => r (52 * w0 + t) + if t + 1 < 52 * m then r (52 * w0 + (t + 1)) else 0
  fB : Bb = pk B (52 * m) fun t => r (52 * w0 + t) + if t + 52 < 52 * m then r (52 * w0 + (t + 52)) else 0
  fQ : Q = pk B (52 * m) fun t => (r (52 * w0 + t) + if t + 1 < 52 * m then r (52 * w0 + (t + 1)) else 0) +
    if t + 52 < 52 * m then (r (52 * w0 + (t + 52)) + if t + 52 + 1 < 52 * m then r (52 * w0 + (t + 52 + 1)) else 0) else 0
  lt : ∀ t, r t < 268435456

theorem ifs1 {r : ℕ → ℕ} (h : ∀ t, r t < 268435456) (p : Prop) [Decidable p] (t : ℕ) : (if p then r t else 0) < 268435456 := by split_ifs <;> [exact h _; norm_num]
theorem ifs2 {r : ℕ → ℕ} (h : ∀ t, r t < 268435456) (p q : Prop) [Decidable p] [Decidable q] (s t : ℕ) : (if p then (r s + if q then r t else 0) else 0) < 536870912 := by
  have := h s; have := h t; split_ifs <;> omega

include W lt
theorem crsW_sound {r r' : ℕ → ℕ} {E0 C0 B0 Q0 E C Bb Q a : ℕ} (S : SmlP w0 m r E0 C0 B0 Q0) (S' : SmlP w0 m r' E C Bb Q) (ha : a ≤ 131072)
    (g : BigP lam b0 b1 c0 c1 (fun b => b < u0 ∨ u1 ≤ b) r a) (g' : BigP lam b0 b1 c0 c1 (fun b => b < u0 ∨ u1 ≤ b) r' a)
    (t : crsW w E0 C0 B0 Q0 E C Bb Q a = true) : CrsP lam b0 b1 c0 c1 r r' a := by
  unfold crsW at t
  simp only [Bool.and_eq_true] at t
  obtain ⟨t1, t2, t3, t4⟩ := t
  have R := S.lt
  have R' := S'.lt
  have h1 := W.b50
  have h2 := W.c50
  have h3 := W.l1
  have t1 : allB (4 * (E0 + E) + (w.H1 - a * w.O)) _ = true := t1
  have t2 : allB (2 * (C0 + C) + (w.HC - a * w.O)) _ = true := t2
  have t3 : allB (2 * (B0 + Bb) + (w.HB - a * w.O)) _ = true := t3
  have t4 : allB ((Q0 + Q) + (w.HQ - a * w.O)) _ = true := t4
  rw [S.fE, S'.fE, W.H1, W.O, W.Mw, pk_mul, pk_sub (fun i _ => by omega), pk_add, pk_mul, pk_add] at t1
  rw [S.fC, S'.fC, W.HC, W.O, W.Mc, pk_mul, pk_sub (fun i _ => by have := lt (i % 52); omega), pk_add, pk_mul, pk_add] at t2
  rw [S.fB, S'.fB, W.HB, W.O, W.Mb, pk_mul, pk_sub (fun i _ => by have := lt (w0 + i / 52); omega), pk_add, pk_mul, pk_add] at t3
  rw [S.fQ, S'.fQ, W.HQ, W.O, W.Mq, pk_mul, pk_sub (fun i _ => by have := lt (w0 + i / 52); have := lt (i % 52); omega), pk_add, pk_add] at t4
  refine ⟨fun b c a1 a2 a3 a4 => ?_, fun b c a1 a2 a3 a4 => ?_, fun b c a1 a2 a3 a4 => ?_, fun b c a1 a2 a3 a4 => ?_⟩
  · rcases W.g1 b a1 a2 with ⟨i0, i1⟩ | o
    · have := mskW_test (fun i _ => by have := R (52 * w0 + i); have := R' (52 * w0 + i); omega) t1 le_rfl h2 (b - w0) c (by omega) a3 a4
      rw [show 52 * w0 + (52 * (b - w0) + c) = 52 * b + c by omega] at this; omega
    · have := g b c a1 a2 o a3 a4; omega
  · rcases W.g1 b a1 a2 with ⟨i0, i1⟩ | o
    · have := mskW_test (fun i _ => by have := R (52 * w0 + i); have := R' (52 * w0 + i); have := ifs1 R (i + 1 < 52 * m) (52 * w0 + (i + 1)); have := ifs1 R' (i + 1 < 52 * m) (52 * w0 + (i + 1)); omega) t2 le_rfl
        (by omega) (b - w0) c (by omega) a3 (by omega)
      simp only [show (52 * (b - w0) + c) % 52 = c by omega, show 52 * (b - w0) + c + 1 < 52 * m by omega, if_true, show 52 * w0 + (52 * (b - w0) + c) = 52 * b + c by omega,
        show 52 * w0 + (52 * (b - w0) + c + 1) = 52 * b + c + 1 by omega] at this
      have := lt c; omega
    · have := g.pc a1 a2 o a3 a4; have := g'.pc a1 a2 o a3 a4; omega
  · rcases W.g2 b a1 a2 with ⟨i0, i1⟩ | ⟨o, o'⟩
    · have := mskW_test (fun i _ => by have := R (52 * w0 + i); have := R' (52 * w0 + i); have := ifs1 R (i + 52 < 52 * m) (52 * w0 + (i + 52)); have := ifs1 R' (i + 52 < 52 * m) (52 * w0 + (i + 52)); omega) t3 (by omega)
        h2 (b - w0) c (by omega) a3 a4
      simp only [show (52 * (b - w0) + c) / 52 = b - w0 by omega, show 52 * (b - w0) + c + 52 < 52 * m by omega, if_true, show 52 * w0 + (52 * (b - w0) + c) = 52 * b + c by omega,
        show 52 * w0 + (52 * (b - w0) + c + 52) = 52 * (b + 1) + c by omega, show w0 + (b - w0) = b by omega] at this
      have := lt b; omega
    · have := g.pb a1 a2 o o' a3 a4; have := g'.pb a1 a2 o o' a3 a4; omega
  · rcases W.g2 b a1 a2 with ⟨i0, i1⟩ | ⟨o, o'⟩
    · have := mskW_test (fun i _ => by
        have := R (52 * w0 + i); have := R' (52 * w0 + i); have := ifs1 R (i + 1 < 52 * m) (52 * w0 + (i + 1)); have := ifs1 R' (i + 1 < 52 * m) (52 * w0 + (i + 1))
        have := ifs2 R (i + 52 < 52 * m) (i + 52 + 1 < 52 * m) (52 * w0 + (i + 52)) (52 * w0 + (i + 52 + 1)); have := ifs2 R' (i + 52 < 52 * m) (i + 52 + 1 < 52 * m) (52 * w0 + (i + 52)) (52 * w0 + (i + 52 + 1))
        omega) t4 (by omega) (by omega) (b - w0) c (by omega) a3 (by omega)
      simp only [show (52 * (b - w0) + c) / 52 = b - w0 by omega, show (52 * (b - w0) + c) % 52 = c by omega, show 52 * (b - w0) + c + 1 < 52 * m by omega, show 52 * (b - w0) + c + 52 < 52 * m by omega,
        show 52 * (b - w0) + c + 52 + 1 < 52 * m by omega, if_true, show 52 * w0 + (52 * (b - w0) + c) = 52 * b + c by omega, show 52 * w0 + (52 * (b - w0) + c + 1) = 52 * b + c + 1 by omega,
        show 52 * w0 + (52 * (b - w0) + c + 52) = 52 * (b + 1) + c by omega, show 52 * w0 + (52 * (b - w0) + c + 52 + 1) = 52 * (b + 1) + c + 1 by omega, show w0 + (b - w0) = b by omega] at this
      have := lt b; have := lt c; omega
    · have := g.pq a1 a2 o o' a3 a4; have := g'.pq a1 a2 o o' a3 a4; omega

end

/-! ### Runs of slabs -/
/-- The slabs of a face. `T i`: lanes of the number of the slab `i`, `n i`: the values at its nodes, `mu i`: loss of the interval after it, `nu i`: losses at both sides of it. -/
structure SlD (lam : ℕ → ℕ) (O C d1 d2 d3 X V LV : ℕ) (l0 : List Sm) (n T : ℕ → ℕ → ℕ) (mu nu : ℕ → ℕ) : Prop where
  v : ∀ i < l0.length, slK O C d1 d2 d3 X (l0.getD i sm0) = pk B NL (T i)
  e : ∀ i < l0.length, ∀ t < NL, T i t + (two lam (t / 52) + (two lam (t % 52) + 8) + 2 * nu i) = n i t
  m : ∀ i < l0.length, b32 LV (l0.getD i sm0).c = mu i
  u : ∀ i < l0.length, b32 V (l0.getD i sm0).c = nu i
  bd : ∀ i t, n i t < B
  m0 : ∀ i, mu i ≤ 131072
  m1 : ∀ i, mu i ≤ nu i
  m2 : ∀ i, mu i ≤ nu (i + 1)

theorem drop_cons {l : List Sm} {j : ℕ} (h : j < l.length) : l.drop j = l.getD j sm0 :: l.drop (j + 1) := by
  rw [List.drop_eq_getElem_cons h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

section
variable {lam : ℕ → ℕ} {O C d1 d2 d3 X V LV : ℕ} {l0 : List Sm} {n T : ℕ → ℕ → ℕ} {mu nu : ℕ → ℕ} (D : SlD lam O C d1 d2 d3 X V LV l0 n T mu nu)
include D
theorem SlD.lt {i : ℕ} (hi : i < l0.length) : ∀ t < NL, T i t < B := fun t ht => by have := D.e i hi t ht; have := D.bd i t; omega
/-- a node far above the bound -/
theorem SlD.far {i : ℕ} (hi : i < l0.length) {b c : ℕ} (hb : b < 50) (hc : c < 50) (h : 2147483648 ≤ T i (52 * b + c)) :
    2147483648 ≤ n i (52 * b + c) ∧ two lam b + two lam c + 2 * nu i ≤ 8 * exc (n i) (52 * b + c) := by
  have := D.e i hi (52 * b + c) (by show _ < 2600; omega)
  rw [show (52 * b + c) / 52 = b by omega, show (52 * b + c) % 52 = c by omega] at this
  have := D.bd i (52 * b + c)
  unfold exc; omega

/-- a slab that satisfies the conditions, and a slab far above the bound -/
def CloP (lam : ℕ → ℕ) (n : ℕ → ℕ → ℕ) (b0 b1 c0 c1 i : ℕ) : Prop := (∀ b c, b0 ≤ b → b < b1 → c0 ≤ c → c < c1 → 2147483648 ≤ n i (52 * b + c)) ∧ PlnP lam b0 b1 c0 c1 (exc (n i))
def FarP (lam : ℕ → ℕ) (n : ℕ → ℕ → ℕ) (nu : ℕ → ℕ) (b0 b1 c0 c1 i : ℕ) : Prop :=
  (∀ b c, b0 ≤ b → b < b1 → c0 ≤ c → c < c1 → 2147483648 ≤ n i (52 * b + c)) ∧ BigP lam b0 b1 c0 c1 (fun _ => True) (exc (n i)) (nu i)
omit D in
theorem FarP.clo {b0 b1 c0 c1 i : ℕ} (h : FarP lam n nu b0 b1 c0 c1 i) : CloP lam n b0 b1 c0 c1 i := ⟨h.1, h.2.pln⟩

theorem farF_sound {b0 b1 c0 c1 : ℕ} (h1 : b1 ≤ 50) (h2 : c1 ≤ 50) {f : List Sm → Bool} : ∀ {m j : ℕ}, j ≤ l0.length → farF (msk b0 b1 0 0 c0 c1) O C d1 d2 d3 X f m (l0.drop j) = true →
    j + m ≤ l0.length ∧ (∀ i, j ≤ i → i < j + m → FarP lam n nu b0 b1 c0 c1 i) ∧ f (l0.drop (j + m)) = true := by
  intro m
  induction m with
  | zero => intro j hj t; exact ⟨hj, fun i _ _ => by omega, t⟩
  | succ m ih =>
    intro j hj t
    rcases hj.eq_or_lt with rfl | hj
    · rw [List.drop_length] at t; exact absurd t Bool.false_ne_true
    · rw [drop_cons hj] at t
      have t : (allB (slK O C d1 d2 d3 X (l0.getD j sm0)) (msk b0 b1 0 0 c0 c1) && farF (msk b0 b1 0 0 c0 c1) O C d1 d2 d3 X f m (l0.drop (j + 1))) = true := t
      rw [Bool.and_eq_true, D.v j hj] at t
      obtain ⟨i1, i2, i3⟩ := ih (j := j + 1) hj t.2
      have q := msk_test (D.lt hj) t.1 h1 h2
      refine ⟨by omega, fun i h3 h4 => ?_, by rw [show j + (m + 1) = j + 1 + m by ring]; exact i3⟩
      rcases h3.eq_or_lt with rfl | h3
      · exact ⟨fun b c a1 a2 a3 a4 => (D.far hj (by omega) (by omega) (q b c a1 a2 (.inr (Nat.zero_le _)) a3 a4)).1,
          fun b c a1 a2 _ a3 a4 => (D.far hj (by omega) (by omega) (q b c a1 a2 (.inr (Nat.zero_le _)) a3 a4)).2⟩
      · exact i2 i h3 (by omega)

variable {w : Wf} {b0 b1 u0 u1 c0 c1 w0 m : ℕ} (W : WfP w lam b0 b1 u0 u1 c0 c1 w0 m) (lt : ∀ a, lam a ≤ 131072)
include W lt
/-- one slab close to the bound -/
theorem cloT_sound {j : ℕ} (hj : j < l0.length) {N E Ec Eb Eq : ℕ} (eN : N = (pk B NL (T j) >>> w.s) % w.P + (w.G + 2 * nu j * w.O)) (eE : E = (N &&& w.Mx) >>> 3) (eC : Ec = E + E >>> 32)
    (eB : Eb = E + E >>> 1664) (eQ : Eq = Ec + Ec >>> 1664) (t : cloT w (pk B NL (T j)) N E Ec Eb Eq = true) :
    CloP lam n b0 b1 c0 c1 j ∧ SmlP w0 m (exc (n j)) E Ec Eb Eq ∧ BigP lam b0 b1 c0 c1 (fun b => b < u0 ∨ u1 ≤ b) (exc (n j)) (nu j) := by
  have h1 := W.b50
  have h2 := W.c50
  have h3 := W.l1
  have t : (allB (pk B NL (T j)) w.Mo && (allB N w.Mw && (allB (4 * Ec + w.HC) w.Mc && (allB (4 * Eb + w.HB) w.Mb && allB (2 * Eq + w.HQ) w.Mq)))) = true := t
  simp only [Bool.and_eq_true] at t
  obtain ⟨out, nw, c1', c2, c3⟩ := t
  have xl := exc_lt (n j)
  rw [W.Mo] at out
  have q := msk_test (D.lt hj) out h1 h2
  have g : BigP lam b0 b1 c0 c1 (fun b => b < u0 ∨ u1 ≤ b) (exc (n j)) (nu j) := fun b c a1 a2 o a3 a4 => (D.far hj (by omega) (by omega) (q b c a1 a2 o a3 a4)).2
  -- the window of the slab
  have m50 : 52 * w0 + 52 * m ≤ NL := by show _ ≤ 2600; omega
  have eN : N = pk B (52 * m) fun t => n j (52 * w0 + t) := by
    rw [eN, W.s, W.P, win_lanes (D.lt hj) m50, W.G, W.O, pk_mul, pk_add, pk_add]
    refine pk_congr fun t ht => ?_
    have := D.e j hj (52 * w0 + t) (by omega)
    rw [show (52 * w0 + t) / 52 = w0 + t / 52 by omega, show (52 * w0 + t) % 52 = t % 52 by omega] at this
    rw [← this]; ring
  have eE : E = pk B (52 * m) fun t => exc (n j) (52 * w0 + t) := by
    rw [eE, eN, W.Mx, show B = 2 ^ 32 by norm_num, pk_land (fun i _ => D.bd j _) (fun _ _ => by norm_num), pk_congr (g := fun t => 8 * exc (n j) (52 * w0 + t)) (fun i _ => land_exc _), ← pk_mul,
      Nat.shiftRight_eq_div_pow]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have eC : Ec = pk B (52 * m) fun t => exc (n j) (52 * w0 + t) + if t + 1 < 52 * m then exc (n j) (52 * w0 + (t + 1)) else 0 := by
    rw [eC, eE, show 32 = 32 * 1 by norm_num, shr_lanes (fun i _ => (xl _).trans (by norm_num)), pk_add]
  have eB : Eb = pk B (52 * m) fun t => exc (n j) (52 * w0 + t) + if t + 52 < 52 * m then exc (n j) (52 * w0 + (t + 52)) else 0 := by
    rw [eB, eE, show 1664 = 32 * 52 by norm_num, shr_lanes (fun i _ => (xl _).trans (by norm_num)), pk_add]
  have eQ : Eq = pk B (52 * m) fun t => (exc (n j) (52 * w0 + t) + if t + 1 < 52 * m then exc (n j) (52 * w0 + (t + 1)) else 0) +
        if t + 52 < 52 * m then (exc (n j) (52 * w0 + (t + 52)) + if t + 52 + 1 < 52 * m then exc (n j) (52 * w0 + (t + 52 + 1)) else 0) else 0 := by
    rw [eQ, eC, show 1664 = 32 * 52 by norm_num, shr_lanes (fun i _ => by have := xl (52 * w0 + i); have := ifs1 xl (i + 1 < 52 * m) (52 * w0 + (i + 1)); omega), pk_add]
  refine ⟨⟨fun b c a1 a2 a3 a4 => ?_, ?_⟩, ⟨eE, eC, eB, eQ, xl⟩, g⟩
  · rcases W.g1 b a1 a2 with ⟨i0, i1⟩ | o
    · rw [eN, W.Mw] at nw
      have := mskW_test (fun i _ => D.bd j _) nw le_rfl h2 (b - w0) c (by omega) a3 a4
      rwa [show 52 * w0 + (52 * (b - w0) + c) = 52 * b + c by omega] at this
    · exact (D.far hj (by omega) (by omega) (q b c a1 a2 o a3 a4)).1
  rw [eC, W.Mc, W.HC, pk_mul, pk_add] at c1'
  rw [eB, W.Mb, W.HB, pk_mul, pk_add] at c2
  rw [eQ, W.Mq, W.HQ, pk_mul, pk_add] at c3
  refine ⟨fun b c a1 a2 a3 a4 => ?_, fun b c a1 a2 a3 a4 => ?_, fun b c a1 a2 a3 a4 => ?_⟩
  · rcases W.g1 b a1 a2 with ⟨i0, i1⟩ | o
    · have := mskW_test (fun i _ => by have := xl (52 * w0 + i); have := ifs1 xl (i + 1 < 52 * m) (52 * w0 + (i + 1)); omega) c1' le_rfl (by omega) (b - w0) c (by omega) a3 (by omega)
      simp only [show (52 * (b - w0) + c) % 52 = c by omega, show 52 * (b - w0) + c + 1 < 52 * m by omega, if_true, show 52 * w0 + (52 * (b - w0) + c) = 52 * b + c by omega,
        show 52 * w0 + (52 * (b - w0) + c + 1) = 52 * b + c + 1 by omega] at this
      have := lt c; omega
    · have := g.pc a1 a2 o a3 a4; omega
  · rcases W.g2 b a1 a2 with ⟨i0, i1⟩ | ⟨o, o'⟩
    · have := mskW_test (fun i _ => by have := xl (52 * w0 + i); have := ifs1 xl (i + 52 < 52 * m) (52 * w0 + (i + 52)); omega) c2 (by omega) h2 (b - w0) c (by omega) a3 a4
      simp only [show (52 * (b - w0) + c) / 52 = b - w0 by omega, show 52 * (b - w0) + c + 52 < 52 * m by omega, if_true, show 52 * w0 + (52 * (b - w0) + c) = 52 * b + c by omega,
        show 52 * w0 + (52 * (b - w0) + c + 52) = 52 * (b + 1) + c by omega, show w0 + (b - w0) = b by omega] at this
      have := lt b; omega
    · have := g.pb a1 a2 o o' a3 a4; omega
  · rcases W.g2 b a1 a2 with ⟨i0, i1⟩ | ⟨o, o'⟩
    · have := mskW_test (fun i _ => by
        have := xl (52 * w0 + i); have := ifs1 xl (i + 1 < 52 * m) (52 * w0 + (i + 1))
        have := ifs2 xl (i + 52 < 52 * m) (i + 52 + 1 < 52 * m) (52 * w0 + (i + 52)) (52 * w0 + (i + 52 + 1)); omega) c3 (by omega) (by omega) (b - w0) c (by omega) a3 (by omega)
      simp only [show (52 * (b - w0) + c) / 52 = b - w0 by omega, show (52 * (b - w0) + c) % 52 = c by omega, show 52 * (b - w0) + c + 1 < 52 * m by omega, show 52 * (b - w0) + c + 52 < 52 * m by omega,
        show 52 * (b - w0) + c + 52 + 1 < 52 * m by omega, if_true, show 52 * w0 + (52 * (b - w0) + c) = 52 * b + c by omega, show 52 * w0 + (52 * (b - w0) + c + 1) = 52 * b + c + 1 by omega,
        show 52 * w0 + (52 * (b - w0) + c + 52) = 52 * (b + 1) + c by omega, show 52 * w0 + (52 * (b - w0) + c + 52 + 1) = 52 * (b + 1) + c + 1 by omega, show w0 + (b - w0) = b by omega] at this
      have := lt b; have := lt c; omega
    · have := g.pq a1 a2 o o' a3 a4; omega

theorem cloF_sound {f : List Sm → Bool} : ∀ {k j : ℕ} {sm : Bool} {E0 C0 B0 Q0 la : ℕ}, j ≤ l0.length → cloF O C d1 d2 d3 X V LV w f k (l0.drop j) sm E0 C0 B0 Q0 la = true →
    (sm = true → ∃ i, j = i + 1 ∧ la = mu i ∧ SmlP w0 m (exc (n i)) E0 C0 B0 Q0 ∧ BigP lam b0 b1 c0 c1 (fun b => b < u0 ∨ u1 ≤ b) (exc (n i)) (nu i)) →
    j + k ≤ l0.length ∧ (∀ i, j ≤ i → i < j + k → CloP lam n b0 b1 c0 c1 i) ∧ (∀ i, j = i + 1 → sm = true → 0 < k → CrsP lam b0 b1 c0 c1 (exc (n i)) (exc (n (i + 1))) (mu i)) ∧
      (∀ i, j ≤ i → i + 1 < j + k → CrsP lam b0 b1 c0 c1 (exc (n i)) (exc (n (i + 1))) (mu i)) ∧ f (l0.drop (j + k)) = true := by
  intro k
  induction k with
  | zero => intro j sm E0 C0 B0 Q0 la hj t _; exact ⟨hj, fun i _ _ => by omega, fun i _ _ h => by omega, fun i _ _ => by omega, t⟩
  | succ k ih =>
    intro j sm E0 C0 B0 Q0 la hj t s0
    rcases hj.eq_or_lt with rfl | hj
    · rw [List.drop_length] at t; exact absurd t Bool.false_ne_true
    · rw [drop_cons hj] at t
      obtain ⟨N, eN⟩ : ∃ N, N = (slK O C d1 d2 d3 X (l0.getD j sm0) >>> w.s) % w.P + (w.G + 2 * b32 V (l0.getD j sm0).c * w.O) := ⟨_, rfl⟩
      obtain ⟨E, eE⟩ : ∃ E, E = (N &&& w.Mx) >>> 3 := ⟨_, rfl⟩
      obtain ⟨Ec, eC⟩ : ∃ Ec, Ec = E + E >>> 32 := ⟨_, rfl⟩
      obtain ⟨Eb, eB⟩ : ∃ Eb, Eb = E + E >>> 1664 := ⟨_, rfl⟩
      obtain ⟨Eq, eQ⟩ : ∃ Eq, Eq = Ec + Ec >>> 1664 := ⟨_, rfl⟩
      have t : (cloT w (slK O C d1 d2 d3 X (l0.getD j sm0)) N E Ec Eb Eq && (cond sm (crsW w E0 C0 B0 Q0 E Ec Eb Eq la) true &&
          cloF O C d1 d2 d3 X V LV w f k (l0.drop (j + 1)) true E Ec Eb Eq (b32 LV (l0.getD j sm0).c))) = true := by
        rw [eQ, eB, eC, eE, eN]; exact t
      rw [Bool.and_eq_true, Bool.and_eq_true, D.v j hj, D.m j hj] at t
      rw [D.v j hj, D.u j hj] at eN
      obtain ⟨t1, t2, t3⟩ := t
      obtain ⟨c, S, g⟩ := cloT_sound D W lt hj eN eE eC eB eQ t1
      obtain ⟨i1, i2, i3, i4, i5⟩ := ih (j := j + 1) hj t3 (fun _ => ⟨j, rfl, rfl, S, g⟩)
      refine ⟨by omega, fun i h3 h4 => ?_, fun i h3 h4 _ => ?_, fun i h3 h4 => ?_, by rw [show j + (k + 1) = j + 1 + k by ring]; exact i5⟩
      · rcases h3.eq_or_lt with rfl | h3
        · exact c
        · exact i2 i h3 (by omega)
      · obtain ⟨i', h5, h6, S0, g0⟩ := s0 h4
        obtain rfl : i' = i := by omega
        subst h3
        rw [h4, cond_true, h6] at t2
        exact crsW_sound W lt S0 S (D.m0 i') (g0.mono (D.m1 i')) (g.mono (D.m2 i')) t2
      · rcases h3.eq_or_lt with rfl | h3
        · exact i3 j rfl rfl (by omega)
        · exact i4 i h3 (by omega)

/-- **All slabs of a face.** -/
theorem runF_sound : ∀ {q j k R p : ℕ}, j ≤ l0.length → runF (farF (msk b0 b1 0 0 c0 c1) O C d1 d2 d3 X) (fun f n l => cloF O C d1 d2 d3 X V LV w f n l false 0 0 0 0 0) q k R p (l0.drop j) = true →
    j + k ≤ l0.length ∧ (∀ i, j ≤ i → i < j + k → CloP lam n b0 b1 c0 c1 i) ∧ (∀ i, j ≤ i → i + 1 < j + k → CrsP lam b0 b1 c0 c1 (exc (n i)) (exc (n (i + 1))) (mu i)) ∧
      (1 ≤ p → 0 < k → FarP lam n nu b0 b1 c0 c1 j) := by
  intro q
  induction q with
  | zero =>
    intro j k R p hj t
    have : k = 0 := Nat.eq_of_beq_eq_true t
    subst this
    exact ⟨hj, fun i _ _ => by omega, fun i _ _ => by omega, fun _ h => by omega⟩
  | succ q ih =>
    intro j k R p hj t
    obtain ⟨n1, e1⟩ : ∃ n1, n1 = R % 64 := ⟨_, rfl⟩
    obtain ⟨n2, e2⟩ : ∃ n2, n2 = (R >>> 6) % 64 := ⟨_, rfl⟩
    have t : frc (R % 64) (fun n1 => frc ((R >>> 6) % 64) fun n2 => (Nat.ble p n1 && Nat.ble (n1 + n2) k) && frc (k - (n1 + n2)) fun k' => frc (R >>> 12) fun R' =>
      farF (msk b0 b1 0 0 c0 c1) O C d1 d2 d3 X (fun l => cloF O C d1 d2 d3 X V LV w (runF (farF (msk b0 b1 0 0 c0 c1) O C d1 d2 d3 X) (fun f n l => cloF O C d1 d2 d3 X V LV w f n l false 0 0 0 0 0) q k' R' 1) n2 l
        false 0 0 0 0 0) n1 (l0.drop j)) = true := t
    simp only [frc_eq, Bool.and_eq_true] at t
    rw [← e1, ← e2] at t
    obtain ⟨⟨t1, t2⟩, t⟩ := t
    have t1 := and_ble.mp t1
    have t2 := and_ble.mp t2
    obtain ⟨f1, f2, t⟩ := farF_sound D W.b50 W.c50 hj t
    obtain ⟨c1', c2, -, c4, t⟩ := cloF_sound D W lt f1 t (fun h => absurd h (by simp))
    obtain ⟨r1, r2, r3, r4⟩ := ih c1' t
    have all : ∀ i, j ≤ i → i < j + k → CloP lam n b0 b1 c0 c1 i := fun i h1 h2 => by
      rcases lt_or_ge i (j + n1) with h | h
      · exact (f2 i h1 h).clo
      · rcases lt_or_ge i (j + n1 + n2) with h' | h'
        · exact c2 i h h'
        · exact r2 i h' (by omega)
    refine ⟨by omega, all, fun i h1 h2 => ?_, fun h1 h2 => f2 j le_rfl (by omega)⟩
    rcases lt_or_ge i (j + n1) with h | h
    · exact ((f2 i h1 h).2.mono (D.m1 i)).crs (all (i + 1) (by omega) h2).2
    · rcases lt_trichotomy (i + 1) (j + n1 + n2) with h' | h' | h'
      · exact c4 i h h'
      · have fr := r4 le_rfl (by omega)
        rw [← h'] at fr
        exact ((fr.2.mono (D.m2 i)).crs (all i h1 (by omega)).2).symm
      · exact r3 i (by omega) (by omega)
end
end CAP.Face
