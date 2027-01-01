module

public import CAP.Slice.Trans
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Tactic.Linarith

/-! # The test of a batch is sound

`tabK_sound`: for every triangulation `p` that is not left out, every triangle has a value in the table, and the sum of these values and of the values of the labels is less than `2 ^ 20 - c`. -/

@[expose] public section
namespace CAP.Slice
open CAP CAP.Lanes Finset

variable {K N : ℕ}

/-! ### Numbers in planes -/
/-- the number with the bits of a list, the lowest one first -/
def bv : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * bv l
theorem toNat_le (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
theorem bv_lt (l : List Bool) : bv l < 2 ^ l.length := by
  induction l with
  | nil => exact Nat.one_pos
  | cons b l ih => have := toNat_le b; show b.toNat + 2 * bv l < 2 ^ (l.length + 1); rw [pow_succ]; omega
theorem bv_bit (l : List Bool) (i : ℕ) : (bv l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => exact Nat.zero_testBit i
  | cons b l ih =>
    show (b.toNat + 2 * bv l).testBit i = _
    cases i with
    | zero => rw [Nat.testBit_zero]; cases b <;> simp
    | succ i =>
      rw [Nat.testBit_succ, show (b.toNat + 2 * bv l) / 2 = bv l by have := toNat_le b; omega, ih]; rfl
theorem bv_eq {l : List Bool} {n q : ℕ} (hl : l.length = n) (hq : q < 2 ^ n) (h : ∀ i < n, l.getD i false = q.testBit i) : bv l = q := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [bv_bit]
  by_cases c : i < n
  · exact h i c
  · rw [lt_bit hq (not_lt.mp c), List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
/-- the number with the planes `l` for the triangulation `p` -/
def vp (l : List ℕ) (p : ℕ) : ℕ := bv (l.map fun a => a.testBit p)
theorem vp_cons (a : ℕ) (l : List ℕ) (p : ℕ) : vp (a :: l) p = (a.testBit p).toNat + 2 * vp l p := rfl
theorem mod_two {b X n : ℕ} (hb : b ≤ 1) : b + 2 * (X % 2 ^ n) = (b + 2 * X) % 2 ^ (n + 1) := by
  rw [pow_succ, mul_comm (2 ^ n) 2, Nat.mod_mul, show (b + 2 * X) % 2 = b by omega, show (b + 2 * X) / 2 = X by omega]
theorem adL_len (S T : List ℕ) (c : ℕ) : (adL S T c).length = S.length := by
  induction S generalizing T c with
  | nil => rfl
  | cons s S ih => cases T with
    | nil => exact congrArg (· + 1) (ih ..)
    | cons t T => exact congrArg (· + 1) (ih ..)
theorem adL_sum (S T : List ℕ) (c p : ℕ) : vp (adL S T c) p = (vp S p + vp T p + (c.testBit p).toNat) % 2 ^ S.length := by
  induction S generalizing T c with
  | nil => rw [List.length_nil, pow_zero, Nat.mod_one]; rfl
  | cons s S ih =>
    cases T with
    | nil =>
      show vp (Nat.xor s c :: adL S [] (Nat.land s c)) p = _
      rw [vp_cons, vp_cons, ih, mod_two (toNat_le _), List.length_cons, xor_bit, land_bit]
      congr 1
      have : vp [] p = 0 := rfl
      cases s.testBit p <;> cases c.testBit p <;> simp [this] <;> ring
    | cons t T =>
      show vp (Nat.xor (Nat.xor s t) c :: adL S T (Nat.lor (Nat.land s t) (Nat.land c (Nat.xor s t)))) p = _
      rw [vp_cons, vp_cons, vp_cons, ih, mod_two (toNat_le _), List.length_cons]
      simp only [xor_bit, land_bit, lor_bit]
      congr 1
      cases s.testBit p <;> cases t.testBit p <;> cases c.testBit p <;> simp <;> ring
theorem plL_vp (d : ℕ) (l : List ℕ) {p : ℕ} (hp : p < K) : vp (plL K d l) p = vp l (K * d + p) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show vp (pl K a d :: plL K d l) p = _
    rw [vp_cons, vp_cons, ih, pl_bit, decide_eq_true hp, Bool.and_true]
theorem smL_sum (l : List ℕ) (n : ℕ) (S : List ℕ) {p : ℕ} (hp : p < K) :
    (smL K l n S).length = S.length ∧ vp (smL K l n S) p = (vp S p + ∑ d ∈ range n, vp l (K * d + p)) % 2 ^ S.length := by
  induction n with
  | zero =>
    refine ⟨rfl, ?_⟩
    show vp S p = _
    rw [sum_range_zero, add_zero, Nat.mod_eq_of_lt]
    have := bv_lt (S.map fun a => a.testBit p); rwa [List.length_map] at this
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have e : smL K l (n + 1) S = adL (smL K l n S) (plL K n l) 0 := rfl
    refine ⟨by rw [e, adL_len, h1], ?_⟩
    rw [e, adL_sum, h1, h2, plL_vp n l hp, Nat.zero_testBit, sum_range_succ, ← add_assoc, show Bool.toNat false = 0 from rfl, add_zero, Nat.mod_add_mod]
theorem cnL_vp (c n : ℕ) {p : ℕ} (hp : p < K) : (cnL K c n).length = n ∧ vp (cnL K c n) p = c % 2 ^ n := by
  have key : ∀ n b, (Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => []) (fun _ ih b => Bool.rec 0 (full K) (tb c b) :: ih (Nat.succ b)) n b : List ℕ).length = n ∧
      vp (Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => []) (fun _ ih b => Bool.rec 0 (full K) (tb c b) :: ih (Nat.succ b)) n b) p = c / 2 ^ b % 2 ^ n := by
    intro n
    induction n with
    | zero => intro b; exact ⟨rfl, by rw [pow_zero, Nat.mod_one]; rfl⟩
    | succ n ih =>
      intro b
      obtain ⟨h1, h2⟩ := ih (b + 1)
      refine ⟨congrArg (· + 1) h1, ?_⟩
      refine (vp_cons _ _ _).trans ?_
      rw [show Nat.succ b = b + 1 from rfl, h2, mod_two (toNat_le _)]
      congr 1
      have e : ((Bool.rec 0 (full K) (tb c b) : ℕ).testBit p) = c.testBit b := by
        rw [tb_eq]; cases c.testBit b
        · exact Nat.zero_testBit p
        · exact (full_bit K p).trans (decide_eq_true hp)
      rw [e, Nat.testBit_eq_decide_div_mod_eq, pow_succ, ← Nat.div_div_eq_div_mul]
      by_cases h : c / 2 ^ b % 2 = 1
      · rw [decide_eq_true h]; show 1 + _ = _; omega
      · rw [decide_eq_false h]; show 0 + _ = _; omega
  have := key n 0
  rw [pow_zero, Nat.div_one] at this
  exact this
theorem zro_vp (n p : ℕ) : (zro n).length = n ∧ vp (zro n) p = 0 := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih => exact ⟨congrArg (· + 1) ih.1, by show vp (0 :: zro n) p = 0; rw [vp_cons, ih.2, Nat.zero_testBit]; rfl⟩
theorem lst_vp (p : ℕ) : ∀ (n : ℕ) (l : List ℕ), l.length = n + 1 → (lst l).testBit p = false → vp l p < 2 ^ n := by
  intro n
  induction n with
  | zero =>
    intro l hl h
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl
    have h : a.testBit p = false := h
    rw [vp_cons, h]; exact Nat.one_pos
  | succ n ih =>
    intro l hl h
    match l, hl with
    | a :: b :: l, hl =>
      have := ih (b :: l) (by simpa using hl) h
      rw [vp_cons, pow_succ]; have := toNat_le (a.testBit p); omega

/-! ### The decision tree -/
/-- the value for a list of bits -/
def look : Mx → List Bool → ℕ
  | .no, _ => 0
  | .lf b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13, _ => bv [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13]
  | .nd _ _, [] => 0
  | .nd l r, b :: bs => bif b then look r bs else look l bs
theorem look_lt : ∀ (t : Mx) (l : List Bool), look t l < 2 ^ 14
  | .no, _ => by unfold look; norm_num
  | .lf .., _ => by unfold look; exact bv_lt _
  | .nd _ _, [] => by unfold look; norm_num
  | .nd l r, b :: bs => by
    unfold look
    cases b
    · exact look_lt l bs
    · exact look_lt r bs
theorem ori_eq (b : Bool) (a m : ℕ) (f : ℕ → Bool) : ori b a m f = f (bif b then Nat.lor a m else a) := by
  cases b
  · rfl
  · exact frc_eq _ _
theorem ori_bit (b : Bool) (a m i : ℕ) : (bif b then Nat.lor a m else a).testBit i = (a.testBit i || (m.testBit i && b)) := by
  cases b
  · simp
  · simp only [cond_true, lor_bit, Bool.and_true]
theorem mux_sound : ∀ (t : Mx) (ps : List ℕ) (m : ℕ) (A : Vl) (f : Vl → Bool), mux t ps m A f = true →
    ∃ V, f V = true ∧ ∀ a, ∀ i < 14, ((lsV V).getD i 0).testBit a = (((lsV A).getD i 0).testBit a || (m.testBit a && (look t (ps.map fun q => q.testBit a)).testBit i))
  | .no, ps, m, A, f, h => ⟨A, h, fun a i _ => by unfold look; simp⟩
  | .lf b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13, ps, m, A, f, h => by
    have h : frc m (fun m => ori b0 A.v0 m fun v0 => ori b1 A.v1 m fun v1 => ori b2 A.v2 m fun v2 => ori b3 A.v3 m fun v3 => ori b4 A.v4 m fun v4 => ori b5 A.v5 m fun v5 => ori b6 A.v6 m fun v6 =>
      ori b7 A.v7 m fun v7 => ori b8 A.v8 m fun v8 => ori b9 A.v9 m fun v9 => ori b10 A.v10 m fun v10 => ori b11 A.v11 m fun v11 => ori b12 A.v12 m fun v12 => ori b13 A.v13 m fun v13 =>
        f ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13⟩) = true := h
    simp only [frc_eq, ori_eq] at h
    refine ⟨_, h, fun a i hi => ?_⟩
    unfold look
    rw [bv_bit]
    interval_cases i <;> exact ori_bit _ _ _ _
  | .nd l r, [], m, A, f, h => by have h : false = true := h; cases h
  | .nd l r, q :: ps, m, A, f, h => by
    have h : frc m (fun m => mux l ps (Nat.xor m (Nat.land m q)) A fun a => mux r ps (Nat.land m q) a f) = true := h
    rw [frc_eq] at h
    obtain ⟨V1, h1, e1⟩ := mux_sound l ps _ A _ h
    obtain ⟨V2, h2, e2⟩ := mux_sound r ps _ V1 f h1
    refine ⟨V2, h2, fun a i hi => ?_⟩
    rw [e2 a i hi, e1 a i hi, List.map_cons]
    show _ = (_ || (_ && (bif q.testBit a then look r _ else look l _).testBit i))
    rw [xor_bit, land_bit]
    cases m.testBit a <;> cases q.testBit a <;> simp
/-- the values of all places, if the tree starts with all places of `m` -/
theorem mux_val {t : Mx} {ps : List ℕ} {n : ℕ} {f : Vl → Bool} (h : mux t ps (full n) ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ f = true) :
    ∃ V, f V = true ∧ ∀ a < n, vp (lsV V) a = look t (ps.map fun q => q.testBit a) ∧ ((anV V).testBit a = true → vp (lsV V) a ≠ 0) := by
  obtain ⟨V, h1, h2⟩ := mux_sound t ps _ _ f h
  refine ⟨V, h1, fun a ha => ?_⟩
  have g : ∀ i < 14, ((lsV V).getD i 0).testBit a = (look t (ps.map fun q => q.testBit a)).testBit i := fun i hi => by
    rw [h2 a i hi, full_bit, decide_eq_true ha, Bool.true_and]
    have : ((lsV ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩).getD i 0).testBit a = false := by interval_cases i <;> exact Nat.zero_testBit a
    rw [this, Bool.false_or]
  have e : vp (lsV V) a = look t (ps.map fun q => q.testBit a) := by
    refine bv_eq (n := 14) rfl (look_lt _ _) fun i hi => ?_
    rw [← g i hi, List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
    have : i < (lsV V).length := hi
    rw [List.getElem?_eq_getElem this]; rfl
  refine ⟨e, fun t0 z => ?_⟩
  have zero : ∀ i < 14, ((lsV V).getD i 0).testBit a = false := fun i hi => by rw [g i hi, ← e, z, Nat.zero_testBit]
  have : (anV V).testBit a = false := by
    unfold anV
    simp only [lor_bit, Bool.or_eq_false_iff]
    exact ⟨zero 0 (by norm_num), zero 1 (by norm_num), zero 2 (by norm_num), zero 3 (by norm_num), zero 4 (by norm_num), zero 5 (by norm_num), zero 6 (by norm_num), zero 7 (by norm_num),
      zero 8 (by norm_num), zero 9 (by norm_num), zero 10 (by norm_num), zero 11 (by norm_num), zero 12 (by norm_num), zero 13 (by norm_num)⟩
  rw [this] at t0; cases t0

/-! ### Keys -/
theorem cat_bit {f : ℕ → ℕ} (hf : ∀ T, f T < 2 ^ K) {p : ℕ} (hp : p < K) : ∀ (Ts : List ℕ) (d : ℕ), d < Ts.length → (cat K f Ts).testBit (K * d + p) = (f (Ts.getD d 0)).testBit p := by
  intro Ts
  induction Ts with
  | nil => intro d h; exact absurd h (Nat.not_lt_zero _)
  | cons T Ts ih =>
    intro d h
    show (Nat.lor (Nat.shiftLeft (cat K f Ts) K) (f T)).testBit _ = _
    rw [lor_bit, shl_bit]
    cases d with
    | zero => rw [mul_zero, zero_add, decide_eq_false (by omega), Bool.false_and, Bool.false_or]; rfl
    | succ d =>
      rw [lt_bit (hf T) (by rw [Nat.mul_succ]; omega), Bool.or_false, decide_eq_true (by rw [Nat.mul_succ]; omega), Bool.true_and, show K * (d + 1) + p - K = K * d + p by rw [Nat.mul_succ]; omega,
        ih d (by simpa using h)]; rfl
/-- the bits of a key, the highest one first -/
def kb (a : Ky) (i : ℕ) : List Bool := [a.k5.testBit i, a.k4.testBit i, a.k3.testBit i, a.k2.testBit i, a.k1.testBit i, a.k0.testBit i]
theorem lsK_map (a : Ky) (l : List ℕ) (i : ℕ) : (lsK a l).map (fun q => q.testBit i) = kb a i ++ l.map fun q => q.testBit i := rfl
theorem swK_kb (g : ℕ) (a b : Ky) (i : ℕ) : kb (swK g a b) i = bif g.testBit i then kb b i else kb a i := by
  unfold kb swK
  simp only [xor_bit, land_bit]
  cases g.testBit i
  · simp
  · simp only [Bool.true_and, cond_true, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (generalize Nat.testBit _ i = x; generalize Nat.testBit _ i = y; cases x <;> cases y <;> rfl)
theorem srt_eq (a b : Ky) (f : Ky → Ky → Bool) : srt a b f = f (swK (gtK a b) a b) (swK (gtK a b) b a) := by
  unfold srt frK; simp only [frc_eq]
theorem srt_perm (g : ℕ) (a b : Ky) (i : ℕ) (l r : List (List Bool)) : (l ++ [kb (swK g a b) i, kb (swK g b a) i] ++ r).Perm (l ++ [kb a i, kb b i] ++ r) := by
  rw [swK_kb, swK_kb]
  refine List.Perm.append_right _ (List.Perm.append_left _ ?_)
  cases g.testBit i
  · exact List.Perm.refl _
  · exact List.Perm.swap _ _ _

open Classical in
/-- the key of the corner `o` of the triangle `T` for the triangulation `p`, the highest bit first; `o'`, `o''`: the ends of the opposite side -/
noncomputable def kyB (N K : ℕ) (L : Lb) (Ts : List ℕ) (p T o o' o'' : ℕ) : List Bool :=
  [decide (Lf N K L.l1 Ts p (fd K T o'' p) (fd K T o' p)), decide (Lf N K L.l0 Ts p (fd K T o'' p) (fd K T o' p)), L.l3.testBit (K * fd K T o p + p), L.l2.testBit (K * fd K T o p + p),
    L.l1.testBit (K * fd K T o p + p), L.l0.testBit (K * fd K T o p + p)]
/-- the bits of the label of the vertex `v` -/
def lbB (K : ℕ) (L : Lb) (p v : ℕ) : List Bool := [L.l3.testBit (K * v + p), L.l2.testBit (K * v + p), L.l1.testBit (K * v + p), L.l0.testBit (K * v + p)]
open Classical in
theorem ky_kb (hN : N ≤ 32) (L : Lb) (Ts : List ℕ) (o o' o'' : ℕ) {p : ℕ} (hp : p < K) {d : ℕ} (hd : d < Ts.length) (h1 : fd K (Ts.getD d 0) o p < N) (h2 : fd K (Ts.getD d 0) o' p < N)
    (h3 : fd K (Ts.getD d 0) o'' p < N) : kb ⟨cat K (fun T => lb N K L.l0 T o) Ts, cat K (fun T => lb N K L.l1 T o) Ts, cat K (fun T => lb N K L.l2 T o) Ts, cat K (fun T => lb N K L.l3 T o) Ts,
      cat K (fun T => bh N K (rws N K L.l0 Ts N 0) T o' o'') Ts, cat K (fun T => bh N K (rws N K L.l1 Ts N 0) T o' o'') Ts⟩ (K * d + p) = kyB N K L Ts p (Ts.getD d 0) o o' o'' := by
  have l : ∀ X, (lb N K X (Ts.getD d 0) o).testBit p = X.testBit (K * fd K (Ts.getD d 0) o p + p) := fun X => by
    rw [Bool.eq_iff_iff, lb_bit hN K X _ o p hp]; exact ⟨fun h => h.2, fun h => ⟨h1, h⟩⟩
  unfold kb kyB
  rw [cat_bit (fun T => bh_lt ..) hp Ts d hd, cat_bit (fun T => bh_lt ..) hp Ts d hd, cat_bit (fun T => lb_lt ..) hp Ts d hd, cat_bit (fun T => lb_lt ..) hp Ts d hd, cat_bit (fun T => lb_lt ..) hp Ts d hd,
    cat_bit (fun T => lb_lt ..) hp Ts d hd, l, l, l, l]
  congr 1
  · rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact bh_bit hN K _ Ts _ o' o'' hp h2 h3
  · congr 1
    rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact bh_bit hN K _ Ts _ o' o'' hp h2 h3

theorem ky_eq (N K : ℕ) (L : Lb) (E0 E1 Ts : List ℕ) (o o' o'' : ℕ) (f : Ky → Bool) : ky N K L E0 E1 Ts o o' o'' f =
    f ⟨cat K (fun T => lb N K L.l0 T o) Ts, cat K (fun T => lb N K L.l1 T o) Ts, cat K (fun T => lb N K L.l2 T o) Ts, cat K (fun T => lb N K L.l3 T o) Ts,
      cat K (fun T => bh N K E0 T o' o'') Ts, cat K (fun T => bh N K E1 T o' o'') Ts⟩ := by unfold ky; simp only [frc_eq]
theorem land_zero {a b i : ℕ} (h : Nat.beq (Nat.land a b) 0 = true) (hb : b.testBit i = true) : a.testBit i = false := by
  have := land_bit a b i
  rw [Nat.eq_of_beq_eq_true h, Nat.zero_testBit, hb, Bool.and_true] at this
  exact this.symm

/-- **The test of a batch is sound.** -/
theorem tabK_sound {F c U : ℕ} {t u : Mx} {L : Lb} {Ts : List ℕ} (hN : N ≤ 32) (hF : Ts.length = F) (hFN : F + N ≤ 64) (hc : c < 2 ^ 20) (h : tabK N F K t u c L Ts U = true) {p : ℕ} (hp : p < K)
    (hU : U.testBit p = false) (hT : ∀ T ∈ Ts, fd K T 0 p < N ∧ fd K T 5 p < N ∧ fd K T 10 p < N) :
    ∃ q : ℕ → ℕ, (∀ d < F, q d ≠ 0 ∧ ∃ k1 k2 k3, [k1, k2, k3].Perm [kyB N K L Ts p (Ts.getD d 0) 0 5 10, kyB N K L Ts p (Ts.getD d 0) 5 10 0, kyB N K L Ts p (Ts.getD d 0) 10 0 5] ∧
      q d = look t (k1 ++ (k2 ++ k3))) ∧ (∀ v < N, look u (lbB K L p v) ≠ 0) ∧ ∑ d ∈ range F, q d + ∑ v ∈ range N, look u (lbB K L p v) + c < 2 ^ 20 := by
  unfold tabK at h
  simp only [frL_eq, ky_eq, srt_eq] at h
  obtain ⟨V, h, hV⟩ := mux_val h
  obtain ⟨W, h, hW⟩ := mux_val h
  simp only [Bool.and_eq_true] at h
  obtain ⟨m1, m2, m3⟩ := h
  have cb : (cpl K U).testBit p = true := by unfold cpl; rw [xor_bit, land_bit, full_bit, decide_eq_true hp, hU]; rfl
  have cl : cpl K U < 2 ^ K := lt_of_bits fun i hi => by unfold cpl; rw [xor_bit, land_bit, full_bit, decide_eq_false (by omega), Bool.and_false]; rfl
  have rep : ∀ n d, d < n → (Nat.mul (cpl K U) (ones K n)).testBit (K * d + p) = true := fun n d hd => (bt_con (ω := K) hd cl hp).trans cb
  have pos : ∀ n d, d < n → K * d + p < Nat.mul K n := fun n d hd => by have := Nat.mul_le_mul_left K hd; rw [Nat.mul_succ] at this; show _ < K * n; omega
  have any : ∀ (n d : ℕ) (X : Vl), d < n → Nat.beq (Nat.land (Nat.xor (full (Nat.mul K n)) (anV X)) (Nat.mul (cpl K U) (ones K n))) 0 = true → (anV X).testBit (K * d + p) = true := fun n d X hd m => by
    have := land_zero m (rep n d hd)
    rw [xor_bit, full_bit, decide_eq_true (pos n d hd)] at this
    simpa using this
  -- the values
  have T14 : ∀ (X : Vl) (a : ℕ), vp (lsV X) a < 2 ^ 14 := fun X a => bv_lt _
  have s0 := land_zero m3 cb
  obtain ⟨l1, e1⟩ := smL_sum (lsV V) F (zro 21) hp
  obtain ⟨l2, e2⟩ := smL_sum (lsV W) N (smL K (lsV V) F (zro 21)) hp
  obtain ⟨l3, e3⟩ := cnL_vp (K := K) c 21 hp
  obtain ⟨l4, e4⟩ := zro_vp 21 p
  have l5 := adL_len (smL K (lsV W) N (smL K (lsV V) F (zro 21))) (cnL K c 21) 0
  have top := lst_vp p 20 _ (by rw [l5, l2, l1, l4]) s0
  rw [adL_sum, l2, l1, l4, e2, l1, l4, e1, l4, e4, e3, Nat.zero_testBit, zero_add] at top
  have bd : ∀ (X : Vl) (n : ℕ), ∑ d ∈ range n, vp (lsV X) (K * d + p) ≤ n * 16383 := fun X n => by
    induction n with
    | zero => simp
    | succ n ih => have := T14 X (K * n + p); rw [sum_range_succ]; omega
  have b1 := bd V F
  have b2 := bd W N
  have q21 : (2 : ℕ) ^ 21 = 2097152 := by norm_num
  have q20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
  have tot : ∑ d ∈ range F, vp (lsV V) (K * d + p) + ∑ d ∈ range N, vp (lsV W) (K * d + p) + c < 2 ^ 20 := by
    rw [q21] at top; rw [q20] at top hc ⊢
    have z : Bool.toNat false = 0 := rfl
    rw [z] at top
    generalize ∑ d ∈ range F, vp (lsV V) (K * d + p) = x at *
    generalize ∑ d ∈ range N, vp (lsV W) (K * d + p) = y at *
    omega
  have vW : ∀ v < N, vp (lsV W) (K * v + p) = look u (lbB K L p v) := fun v hv => (hW _ (pos N v hv)).1
  refine ⟨fun d => vp (lsV V) (K * d + p), fun d hd => ⟨(hV _ (pos F d hd)).2 (any F d V hd m1), ?_⟩, fun v hv => ?_, ?_⟩
  · have hd' : d < Ts.length := by rw [hF]; exact hd
    obtain ⟨t1, t2, t3⟩ := hT (Ts.getD d 0) (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd']; exact List.getElem_mem hd')
    have ka := ky_kb hN L Ts 0 5 10 hp hd' t1 t2 t3
    have kc := ky_kb hN L Ts 5 10 0 hp hd' t2 t3 t1
    have kd := ky_kb hN L Ts 10 0 5 hp hd' t3 t1 t2
    rw [← ka, ← kc, ← kd]
    have e := (hV _ (pos F d hd)).1
    rw [lsK_map, lsK_map, lsK_map, List.map_nil, List.append_nil] at e
    refine ⟨_, _, _, ?_, e⟩
    exact ((srt_perm _ _ _ _ [] [_]).trans (srt_perm _ _ _ _ [_] [])).trans (srt_perm _ _ _ _ [] [_])
  · rw [← vW v hv]; exact (hW _ (pos N v hv)).2 (any N v W hv m2)
  · rw [← sum_congr rfl fun v hv => vW v (mem_range.mp hv)]; exact tot
end CAP.Slice
