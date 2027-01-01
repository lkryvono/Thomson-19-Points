module

public import CAP.Face.Cell3
public import CAP.Face.CubeKernel
public import CAP.Face.Pack

/-! # Meaning of the tables on the cube -/

@[expose] public noncomputable section
namespace CAP.Face
open Real K

/-- Not a proof by `rfl`: then `simp` rewrites with it and the kernel does not evaluate `e`. -/
theorem frc_eq (e : ℕ) (f : ℕ → Bool) : frc e f = f e := by cases e <;> rfl
theorem frcB_eq (b : Bool) (f : Bool → Bool) : frcB b f = f b := by cases b <;> rfl
theorem allN_iff {n : ℕ} {p : ℕ → Bool} : allN n p = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [allN]
  | succ n ih =>
    have : allN (n + 1) p = (p n && allN n p) := rfl
    rw [this, Bool.and_eq_true, ih]
    exact ⟨fun h i hi => by rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl; exacts [h.2 i h', h.1],
      fun h => ⟨h n (by omega), fun i hi => h i (by omega)⟩⟩
theorem ln_eq (T i : ℕ) : ln T i = dg (2 ^ 32) T i := by
  show (T >>> (32 * i)) % 4294967296 = _
  unfold dg; rw [Nat.shiftRight_eq_div_pow, pow_mul]; norm_num

/-! ### Live cells -/
section live
variable {S T : ℕ}
theorem lv_iff {i j k : ℕ} : lv S T i j k = true ↔ ln T k < ln S i + ln S j ∧ ln T i < ln S j + ln S k ∧ ln T j < ln S i + ln S k := by
  unfold lv; rw [Bool.and_eq_true, Bool.and_eq_true]
  simp only [Nat.blt_eq, Nat.add_eq]
theorem lv_swap23 (i j k : ℕ) : lv S T i k j = lv S T i j k := by
  rw [Bool.eq_iff_iff, lv_iff, lv_iff]; constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h3, by omega, h1⟩
theorem lv_swap12 (i j k : ℕ) : lv S T j i k = lv S T i j k := by
  rw [Bool.eq_iff_iff, lv_iff, lv_iff]; constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by omega, h3, h2⟩
theorem lowF_iff {a b c : ℕ} : lowF S T a b c = true ↔ ∃ j k, (j = b ∨ j = b + 1) ∧ (k = c ∨ k = c + 1) ∧ lv S T a j k = true := by
  unfold lowF
  simp only [Bool.or_eq_true, Nat.succ_eq_add_one]
  constructor
  · rintro ((h | h) | (h | h)); exacts [⟨_, _, .inl rfl, .inl rfl, h⟩, ⟨_, _, .inl rfl, .inr rfl, h⟩, ⟨_, _, .inr rfl, .inl rfl, h⟩, ⟨_, _, .inr rfl, .inr rfl, h⟩]
  · rintro ⟨j, k, rfl | rfl, rfl | rfl, h⟩; exacts [.inl (.inl h), .inl (.inr h), .inr (.inl h), .inr (.inr h)]
theorem lowF_swap (a b c : ℕ) : lowF S T a c b = lowF S T a b c := by
  rw [Bool.eq_iff_iff, lowF_iff, lowF_iff]
  constructor <;> rintro ⟨j, k, h1, h2, h3⟩ <;> exact ⟨k, j, h2, h1, by rwa [lv_swap23]⟩
theorem used_iff {a b c : ℕ} : used S T a b c = true ↔ ∃ i j k, (i = a ∨ i = a + 1) ∧ (j = b ∨ j = b + 1) ∧ (k = c ∨ k = c + 1) ∧ lv S T i j k = true := by
  unfold used
  rw [Bool.or_eq_true, lowF_iff, lowF_iff]
  constructor
  · rintro (⟨j, k, h⟩ | ⟨j, k, h⟩); exacts [⟨a, j, k, .inl rfl, h⟩, ⟨a + 1, j, k, .inr rfl, h⟩]
  · rintro ⟨i, j, k, rfl | rfl, h⟩; exacts [.inl ⟨j, k, h⟩, .inr ⟨j, k, h⟩]
theorem used_swap23 (a b c : ℕ) : used S T a c b = used S T a b c := by
  unfold used; rw [lowF_swap a, lowF_swap a.succ]
theorem used_swap12 (a b c : ℕ) : used S T b a c = used S T a b c := by
  rw [Bool.eq_iff_iff, used_iff, used_iff]
  constructor <;> rintro ⟨i, j, k, h1, h2, h3, h4⟩ <;> exact ⟨j, i, k, h2, h1, h3, by rwa [lv_swap12]⟩
end live

/-! ### Records -/
/-- the record that the kernel uses -/
def rc (X E a : ℕ) (lo hi : Bool) : Nd :=
  ⟨ln X a, cond lo (ln X (a - 1)) (ln X a), cond hi (ln X (a + 1)) (ln X a),
    mx (ln X a - cond lo (ln X (a - 1)) (ln X a)) (cond hi (ln X (a + 1)) (ln X a) - ln X a), ln E a⟩
theorem recF_eq (X E a : ℕ) (lo hi : Bool) (f : Nd → Bool) : recF X E a lo hi f = f (rc X E a lo hi) := rfl
/-- the record of the node `a` when the two other nodes are `b, c` -/
def rr (X E S T a b c : ℕ) : Nd := rc X E a (lowF S T a b c) (lowF S T (a + 1) b c)
theorem rr_swap (X E S T a b c : ℕ) : rr X E S T a c b = rr X E S T a b c := by
  unfold rr; rw [lowF_swap a, lowF_swap (a + 1)]

/-- What the test of the axis says. -/
structure AxP (K n X E S T : ℕ) (L : List Nd) : Prop where
  ax : Axis L
  len : L.length = n
  x : ∀ a < n, (nd L a).x = ln X a
  e : ∀ a < n, (nd L a).e = ln E a
  sq : ∀ a < n, ln S (a + 1) = 16384 - ln X a ∧ ln X a < 16384
  thr : ∀ a, a + 1 < n → thrOK K (16384 - ln X (a + 1)) (ln T (a + 1)) = true ∨ ln T (a + 1) = 0
  t0 : 32768 ≤ ln T 0
  tn : 32768 ≤ ln T n
  s0 : ln S 0 ≤ 16384

theorem axT_sound {K n X E S T : ℕ} {L : List Nd} (h : axT K n X E S T L = true) : AxP K n X E S T L := by
  unfold axT at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have h3 := allN_iff.mp h3
  have h4 := allN_iff.mp h4
  simp only [Bool.and_eq_true] at h3
  refine ⟨axis_of h1, Nat.eq_of_beq_eq_true h2, fun a ha => Nat.eq_of_beq_eq_true (h3 a ha).1, fun a ha => Nat.eq_of_beq_eq_true (h3 a ha).2.1,
    fun a ha => ⟨Nat.eq_of_beq_eq_true (h3 a ha).2.2.1, Nat.lt_succ_of_le (Nat.le_of_ble_eq_true (h3 a ha).2.2.2)⟩, fun a ha => ?_,
    Nat.le_of_ble_eq_true h5, Nat.le_of_ble_eq_true h6, Nat.le_of_ble_eq_true h7⟩
  have := h4 a (by show a < n - 1; omega)
  rw [Bool.or_eq_true] at this
  exact this.imp id Nat.eq_of_beq_eq_true

section
variable {K n X E S T : ℕ} {L : List Nd} (P : AxP K n X E S T L)
include P
theorem AxP.lt {a : ℕ} (h : a + 1 < n) : ln X a < ln X (a + 1) := by
  have := (P.ax.step a (by rw [P.len]; exact h)).2.2.1
  rwa [P.x a (by omega), P.x _ h] at this
theorem AxP.sle {i : ℕ} (hi : i ≤ n) : ln S i ≤ 16384 := by
  rcases Nat.eq_zero_or_pos i with rfl | h
  · exact P.s0
  · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    rw [(P.sq m (by omega)).1]; omega
/-- A live cell lies on the axis. -/
theorem AxP.cell_lt {i j k : ℕ} (hi : i ≤ n) (hj : j ≤ n) (hk : k ≤ n) (h : lv S T i j k = true) :
    (1 ≤ i ∧ i < n) ∧ (1 ≤ j ∧ j < n) ∧ (1 ≤ k ∧ k < n) := by
  obtain ⟨h1, h2, h3⟩ := lv_iff.mp h
  have t0 := P.t0
  have tn := P.tn
  have bi := P.sle hi
  have bj := P.sle hj
  have bk := P.sle hk
  have ne : ∀ {m : ℕ}, m ≤ n → ln T m < 32768 → 1 ≤ m ∧ m < n := fun {m} hm ht => by
    constructor
    · by_contra c; obtain rfl : m = 0 := by omega
      omega
    · by_contra c; obtain rfl : m = n := by omega
      omega
  exact ⟨ne hi (by omega), ne hj (by omega), ne hk (by omega)⟩

/-- **The records cover all live cells**: `i` is an interval at the node `a`, and the cell `i, j, k` is live. -/
theorem AxP.cut {a b c i j k : ℕ} (ha : a = i ∨ a = i + 1) (hb : b = j ∨ b = j + 1) (hc : c = k ∨ c = k + 1) (hi : i + 1 < n) (hj : j + 1 < n) (hk : k + 1 < n)
    (h : lv S T (i + 1) (j + 1) (k + 1) = true) : Cut L i a (rr X E S T a b c) := by
  have lt := P.lt hi
  have an : a < n := by omega
  have q0 := P.sq i (by omega)
  have q1 := P.sq (i + 1) hi
  have fl : ∀ {a' : ℕ}, a' = i + 1 → lowF S T a' b c = true := fun e => lowF_iff.mpr ⟨j + 1, k + 1, by omega, by omega, by rw [e]; exact h⟩
  have x0 := P.x i (by omega)
  have x1 := P.x (i + 1) hi
  -- the two ends of the record
  have lo : cond (lowF S T a b c) (ln X (a - 1)) (ln X a) ≤ ln X a := by
    cases lowF S T a b c
    · exact le_rfl
    · rcases Nat.eq_zero_or_pos a with rfl | p
      · exact le_rfl
      · have := P.lt (a := a - 1) (by omega)
        rw [Nat.sub_add_cancel p] at this; exact this.le
  have hi2 : ln X a ≤ cond (lowF S T (a + 1) b c) (ln X (a + 1)) (ln X a) ∧ cond (lowF S T (a + 1) b c) (ln X (a + 1)) (ln X a) < 16384 := by
    cases e : lowF S T (a + 1) b c
    · exact ⟨le_rfl, (P.sq a an).2⟩
    · obtain ⟨j', k', hj', hk', l⟩ := lowF_iff.mp e
      have := (P.cell_lt (by omega) (by omega) (by omega) l).1.2
      exact ⟨(P.lt this).le, (P.sq (a + 1) this).2⟩
  refine ⟨(P.x a an).symm, (P.e a an).symm, ⟨lo, hi2.1, hi2.2⟩, ?_, ?_, ?_⟩
  · rw [x0]
    rcases ha with rfl | rfl
    · exact lo
    · show cond _ (ln X (i + 1 - 1)) _ ≤ _
      rw [fl rfl]; exact le_rfl
  · rw [x1]
    rcases ha with rfl | rfl
    · show _ ≤ cond _ _ _
      rw [fl rfl]; exact le_rfl
    · exact hi2.1
  · rw [x0, x1]
    show _ ≤ mx _ _
    rw [mx_eq]
    rcases ha with rfl | rfl
    · refine le_trans ?_ (le_max_right _ _)
      rw [fl rfl]; exact le_rfl
    · refine le_trans ?_ (le_max_left _ _)
      rw [fl rfl]; exact le_rfl

/-- the records are nice -/
theorem AxP.nice {a b c : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) :
    (rr X E S T a b c).l ≤ (rr X E S T a b c).x ∧ (rr X E S T a b c).x ≤ (rr X E S T a b c).h ∧ (rr X E S T a b c).h < 16384 := by
  refine ⟨?_, ?_⟩
  · show cond (lowF S T a b c) (ln X (a - 1)) (ln X a) ≤ ln X a
    cases lowF S T a b c
    · exact le_rfl
    · rcases Nat.eq_zero_or_pos a with rfl | p
      · exact le_rfl
      · have := P.lt (a := a - 1) (by omega)
        rw [Nat.sub_add_cancel p] at this; exact this.le
  · show ln X a ≤ cond (lowF S T (a + 1) b c) (ln X (a + 1)) (ln X a) ∧ cond (lowF S T (a + 1) b c) (ln X (a + 1)) (ln X a) < 16384
    cases e : lowF S T (a + 1) b c
    · exact ⟨le_rfl, (P.sq a ha).2⟩
    · obtain ⟨j', k', hj', hk', l⟩ := lowF_iff.mp e
      have := (P.cell_lt (by omega) (by omega) (by omega) l).1.2
      exact ⟨(P.lt this).le, (P.sq (a + 1) this).2⟩
end

/-! ### All nodes from the sorted ones -/
theorem sorted_all {n : ℕ} {Q : ℕ → ℕ → ℕ → Prop} (s12 : ∀ a b c, a < n → b < n → c < n → Q a b c → Q b a c)
    (s23 : ∀ a b c, a < n → b < n → c < n → Q a b c → Q a c b) (h : ∀ a b c, a < n → b ≤ a → c ≤ b → Q a b c) :
    ∀ a b c, a < n → b < n → c < n → Q a b c := by
  intro a b c ha hb hc
  rcases le_total b a with x | x <;> rcases le_total c b with y | y <;> rcases le_total c a with z | z
  · exact h _ _ _ ha x y
  · exact h _ _ _ ha x y
  · exact s23 _ _ _ ha hc hb (h _ _ _ ha z y)
  · exact s23 _ _ _ ha hc hb (s12 _ _ _ hc ha hb (h _ _ _ hc z x))
  · exact s12 _ _ _ hb ha hc (h _ _ _ hb x z)
  · exact s12 _ _ _ hb ha hc (s23 _ _ _ hb hc ha (h _ _ _ hb y z))
  · exact s12 _ _ _ hb ha hc (s23 _ _ _ hb hc ha (s12 _ _ _ hc hb ha (h _ _ _ hc y x)))
  · exact s12 _ _ _ hb ha hc (s23 _ _ _ hb hc ha (s12 _ _ _ hc hb ha (h _ _ _ hc y x)))

/-- The tests of the angle tables. -/
structure AngP (n X E S T : ℕ) (D V A : List ℕ) : Prop where
  node : ∀ a < n, nodesT X E S T D V A a = true
  vs : eqT n (fun a b c => en V a b c) (fun a b c => en V a c b) = true
  a12 : eqT n (fun a b c => en A a b c) (fun a b c => en A b a c) = true
  a23 : eqT n (fun a b c => en A a b c) (fun a b c => en A a c b) = true

theorem eqT_iff {n : ℕ} {f g : ℕ → ℕ → ℕ → ℕ} (h : eqT n f g = true) {a b c : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) : f a b c = g a b c :=
  Nat.eq_of_beq_eq_true (allN_iff.mp (allN_iff.mp (allN_iff.mp h a ha) b hb) c hc)

/-- the angle opposite the first side at a node and the sum, unit `2^-30` -/
def vv (V : List ℕ) (a b c : ℕ) : ℕ := en V a b c * 16384

section
variable {K n X E S T : ℕ} {L : List Nd} (P : AxP K n X E S T L) {D V A : List ℕ} (H : AngP n X E S T D V A)
include P H
/-- **All nodes that are used.** -/
theorem node_all {a b c : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) (u : used S T a b c = true) :
    NodeP (rr X E S T a b c) (rr X E S T b a c) (rr X E S T c a b) (vv V a b c) (vv V b a c) (vv V c a b) (vv A a b c) := by
  refine sorted_all (n := n) (Q := fun a b c => used S T a b c = true →
    NodeP (rr X E S T a b c) (rr X E S T b a c) (rr X E S T c a b) (vv V a b c) (vv V b a c) (vv V c a b) (vv A a b c)) ?_ ?_ ?_ a b c ha hb hc u
  · intro a b c ha hb hc h u
    have := (h (by rwa [← used_swap12])).swap12
    rw [rr_swap _ _ _ _ c a b, show vv V c b a = vv V c a b from congrArg (· * 16384) (eqT_iff H.vs hc hb ha),
      show vv A b a c = vv A a b c from congrArg (· * 16384) (eqT_iff H.a12 hb ha hc)]
    exact this
  · intro a b c ha hb hc h u
    have := (h (by rwa [← used_swap23])).swap23
    rw [rr_swap _ _ _ _ a b c, show vv V a c b = vv V a b c from congrArg (· * 16384) (eqT_iff H.vs ha hc hb),
      show vv A a c b = vv A a b c from congrArg (· * 16384) (eqT_iff H.a23 ha hc hb)]
    exact this
  · intro a b c ha hb hc u
    have t := allN_iff.mp (allN_iff.mp (H.node a ha) b (Nat.lt_succ_of_le hb)) c (Nat.lt_succ_of_le hc)
    unfold nodeT at t
    simp only [frcB_eq, recF_eq, frc_eq] at t
    have u' : (lowF S T a b c || lowF S T a.succ b c) = true := u
    rw [u', cond_true] at t
    have hb' : b < n := by omega
    have hc' : c < n := by omega
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at t
    obtain ⟨⟨t1, t2, t3⟩, t⟩ := t
    have le : ∀ {x y : ℕ}, Nat.ble x y = true → (x : ℝ) / 2 ^ 30 ≤ y / 2 ^ 30 := fun h => div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_ble_eq_true h)) (by positivity)
    have N : NodeP (rr X E S T c a b) (rr X E S T a b c) (rr X E S T b a c) (vv V c a b) (vv V a b c) (vv V b a c) (vv A a b c) := by
      obtain ⟨n0, n1, n2, n3, n4⟩ := node_sound (P.nice hc' ha hb') (P.nice ha hb' hc') (P.nice hb' ha hc') t
      exact ⟨n0, n1.mono (le t1), n2.mono (le t2), n3.mono (le t3), n4⟩
    exact N.swap12.swap23

/-- **The angle tables are correct on all live cells.** -/
theorem angGrid (cr : ∀ i j k, i + 1 < n → j + 1 < n → k + 1 < n → lv S T (i + 1) (j + 1) (k + 1) = true →
    ∃ e d, credOK (iv L i) (iv L j) (iv L k) e d = true) :
    AngGrid L (fun i j k => lv S T (i + 1) (j + 1) (k + 1) = true) (vv V) (vv A) where
  ax := P.ax
  node := fun i j k hi hj hk h a b c ha hb hc => by
    rw [P.len] at hi hj hk
    refine ⟨rr X E S T a b c, rr X E S T b a c, rr X E S T c a b, P.cut ha hb hc hi hj hk h, P.cut hb ha hc hj hi hk (by rwa [lv_swap12]),
      P.cut hc ha hb hk hi hj (by rwa [lv_swap12, lv_swap23]), node_all P H (by omega) (by omega) (by omega) ?_⟩
    exact used_iff.mpr ⟨i + 1, j + 1, k + 1, by omega, by omega, by omega, h⟩
  cred := fun i j k hi hj hk h => by rw [P.len] at hi hj hk; exact cr i j k hi hj hk h
  symm := fun i j k h => ⟨by rwa [lv_swap12], by rwa [lv_swap12, lv_swap23]⟩
end
end CAP.Face
