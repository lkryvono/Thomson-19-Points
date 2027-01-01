module

public import CAP.Face.FastEdge
public import CAP.Face.PieceSound

/-! # The faces of the fast test -/

@[expose] public noncomputable section
namespace CAP.Face
open Real K

local notation "W" => (18446744073709551616 : ℕ)
local notation "B" => (4294967296 : ℕ)
attribute [local irreducible] pk

section
variable {Kc n X E S T far : ℕ} {L : List Nd} {tb : List Tb} {D V A Q R hats : List ℕ} (C : CubeP Kc n X E S T far L tb D V A Q R hats)
include C
/-- `cube_face` from the inequality at the nodes -/
theorem cube_face2 {m : ℕ} {nu : List ℕ} (hnu : nu.length = hats.length)
    {d1 d2 d3 X1 X2 X3 K a0 a1 b0 b1 c0 c1 : ℕ} (h : ∀ a b' c, a0 ≤ a → a < a1 → b0 ≤ b' → b' < b1 → c0 ≤ c → c < c1 → 2147483648 ≤ bv m nu (tb.getD a tb0) (52 * b' + c) +
      (d1 * dg B (tb.getD a tb0).v1 (52 * b' + c) + (d2 * dg B (tb.getD a tb0).v2 (52 * b' + c) + (d3 * dg B (tb.getD a tb0).v3 (52 * b' + c) +
        (dg B X2 b' + (dg B X3 c + K) + dg B X1 a)))))
    {f1 f2 f3 : ℝ → ℝ} {o1 o2 o3 : ℝ} {i j k : ℕ} (ha : a0 ≤ i ∧ i + 1 < a1) (hb : b0 ≤ j ∧ j + 1 < b1) (hc : c0 ≤ k ∧ k + 1 < c1)
    (hn : a1 ≤ n ∧ b1 ≤ n ∧ c1 ≤ n) (hv : lv S T (i + 1) (j + 1) (k + 1) = true)
    (S1 : SideP L i f1 (fun a => (dg B X1 a : ℝ) / 2 ^ 26 - o1) (m / 2 ^ 10) (quoC L (uL n nu hats) far i))
    (S2 : SideP L j f2 (fun a => (dg B X2 a : ℝ) / 2 ^ 26 - o2) (m / 2 ^ 10) (quoC L (uL n nu hats) far j))
    (S3 : SideP L k f3 (fun a => (dg B X3 a : ℝ) / 2 ^ 26 - o3) (m / 2 ^ 10) (quoC L (uL n nu hats) far k))
    {x y z : ℝ} (hx : x ∈ Set.Icc (pt L i) (pt L (i+1))) (hy : y ∈ Set.Icc (pt L j) (pt L (j+1))) (hz : z ∈ Set.Icc (pt L k) (pt L (k+1))) :
    (2147483648 - K : ℝ) / 2 ^ 26 - (o1 + o2 + o3) ≤ f1 x + f2 y + f3 z +
      (qp L (uL n nu hats) x y z + qp L (uL n nu hats) y x z + qp L (uL n nu hats) z x y) +
      ((m / 2 ^ 10 + d1 / 2 ^ 10) * angle x y z + (m / 2 ^ 10 + d2 / 2 ^ 10) * angle y x z + (m / 2 ^ 10 + d3 / 2 ^ 10) * angle z x y) := by
  have len := C.ax.len
  have n60 := C.n60
  have G := angGrid C.ax C.ang C.cr
  have q1 := quo_part C (U := uL n nu hats) (i := i) (j := j) (k := k) (by omega) (by omega) (by omega) hv
  have q2 := (quo_part C (U := uL n nu hats) (i := j) (j := i) (k := k) (by omega) (by omega) (by omega) (by rwa [lv_swap12])).swap
  have q3 := (quo_part C (U := uL n nu hats) (i := k) (j := i) (k := j) (by omega) (by omega) (by omega) (by rwa [lv_swap12, lv_swap23])).rot
  have HP := (q1.add q2).add q3
  simp only [zero_add, add_zero] at HP
  refine face_cell G (by positivity) (by positivity) (by positivity) (by positivity) le_rfl (by omega) (by omega) (by omega) hv S1 S2 S3 HP
    (fun a b c ha' hb' hc' => ?_) hx hy hz
  have an : a < n := by omega
  have bn : b < n := by omega
  have cn : c < n := by omega
  have t := h a b c (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have u : used S T a b c = true := used_iff.mpr ⟨i + 1, j + 1, k + 1, by omega, by omega, by omega, hv⟩
  have hd := C.ed a b c an bn cn u
  have hh := hats_sum (ns := nu) (C.eq a b c an bn cn u)
  unfold bv at t
  rw [C.ea a b c an bn cn, C.e1 a b c an bn cn, C.e2 a b c an bn cn, C.e3 a b c an bn cn, hd] at t
  have t := (Nat.cast_le (α := ℝ)).mpr t
  have hh := (Nat.cast_le (α := ℝ)).mpr hh
  beta_reduce
  rw [uL_get an, uL_get bn, uL_get cn]
  unfold vv
  push_cast at t hh ⊢
  linarith
end

/-! ### Slabs -/
def tbOf (t : Tq) : Tb := ⟨t.a, t.d, [t.q0, t.q1, t.q2, t.q3, t.q4, t.q5], t.v1, t.v2, t.v3⟩
def sm0 : Sm := ⟨0, 0, 0, 0, 0⟩
def tq0 : Tq := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def slOf (s : Sm) : Sl := ⟨s.b, s.v1, s.v2, s.v3⟩
theorem basF_sound {H30 m n0 n1 n2 n3 n4 n5 : ℕ} (hH : H30 = pk B NL fun _ => 3221225472) (hm : m ≤ 1024) (hn : ht (six n0 n1 n2 n3 n4 n5) ≤ 1024) :
    ∀ {l : List Tq} {f : List Sm → Bool}, (∀ t ∈ l, TbP (tbOf t) 6) → basF H30 m n0 n1 n2 n3 n4 n5 f l = true →
    ∃ r : List Sm, f r = true ∧ r.length = l.length ∧ ∀ a < r.length, SlP (slOf (r.getD a sm0)) (bv m [n0, n1, n2, n3, n4, n5] (tbOf (l.getD a tq0)))
      (dg B (l.getD a tq0).v1) (dg B (l.getD a tq0).v2) (dg B (l.getD a tq0).v3) ∧ (r.getD a sm0).c = (l.getD a tq0).c := by
  have hs : [n0, n1, n2, n3, n4, n5].sum ≤ 1024 := by
    have : ht (six n0 n1 n2 n3 n4 n5) = n0 + (n1 + (n2 + (n3 + (n4 + n5)))) := rfl
    simp only [List.sum_cons, List.sum_nil]; omega
  intro l
  induction l with
  | nil => intro f _ h; exact ⟨[], h, rfl, fun a ha => by simp at ha⟩
  | cons t l ih =>
    intro f P h
    have h : frc (m * t.a + (t.d + (n0 * t.q0 + (n1 * t.q1 + (n2 * t.q2 + (n3 * t.q3 + (n4 * t.q4 + n5 * t.q5))))))) (fun b =>
      noB b H30 && basF H30 m n0 n1 n2 n3 n4 n5 (fun r => f (⟨b, t.v1, t.v2, t.v3, t.c⟩ :: r)) l) = true := h
    rw [frc_eq, Bool.and_eq_true] at h
    have e : dotN [n0, n1, n2, n3, n4, n5] (tbOf t).q (m * (tbOf t).a + (tbOf t).d) = m * t.a + (t.d + (n0 * t.q0 + (n1 * t.q1 + (n2 * t.q2 + (n3 * t.q3 + (n4 * t.q4 + n5 * t.q5)))))) := by
      rw [dotN_eq]; simp only [tbOf, dn]; ring
    have b := base_slab hH (nu := [n0, n1, n2, n3, n4, n5]) (T := tbOf t) (P t (by simp)) hm hs (by rw [e]; exact h.1)
    rw [e] at b
    obtain ⟨r, h1, h2, h3⟩ := ih (fun x hx => P x (by simp [hx])) h.2
    refine ⟨_, h1, by simp [h2], fun a ha => ?_⟩
    cases a with
    | zero => exact ⟨b, rfl⟩
    | succ a => simpa using h3 a (by simpa using ha)

/-! ### One face -/
/-- the number of a slab in the test -/
def slv (O C d1 d2 d3 X : ℕ) (s : Sm) : ℕ := s.b + (d1 * s.v1 + (d2 * s.v2 + (d3 * s.v3 + (C + b32 X s.c * O))))
theorem slbF_sound {M O C d1 d2 d3 X : ℕ} : ∀ {l : List Sm} {k : ℕ}, slbF M O C d1 d2 d3 X l k = true → k ≤ l.length ∧ ∀ i < k, allB (slv O C d1 d2 d3 X (l.getD i sm0)) M = true := by
  intro l
  induction l with
  | nil =>
    intro k h
    have : k = 0 := Nat.eq_of_beq_eq_true h
    subst this; exact ⟨le_rfl, fun i hi => by omega⟩
  | cons s l ih =>
    intro k h
    cases k with
    | zero => exact ⟨Nat.zero_le _, fun i hi => by omega⟩
    | succ k =>
      have h : (allB (slv O C d1 d2 d3 X s) M && slbF M O C d1 d2 d3 X l k) = true := h
      rw [Bool.and_eq_true] at h
      obtain ⟨i1, i2⟩ := ih h.2
      refine ⟨by simpa using i1, fun i hi => ?_⟩
      cases i with
      | zero => simpa using h.1
      | succ i => simpa using i2 i (by omega)
theorem drpF_sound {f : List Sm → Bool} : ∀ {k : ℕ} {l : List Sm}, drpF f k l = true → k ≤ l.length ∧ f (l.drop k) = true := by
  intro k
  induction k with
  | zero => intro l h; exact ⟨Nat.zero_le _, h⟩
  | succ k ih =>
    intro l h
    cases l with
    | nil => exact absurd h Bool.false_ne_true
    | cons s l => obtain ⟨i1, i2⟩ := ih (l := l) h; exact ⟨by simpa using i1, by simpa using i2⟩

theorem small_and {y : ℕ} (h : y < 268435456) : y &&& 4026531840 = 0 := by
  have e : 4026531840 = 2 ^ 28 * 15 := by norm_num
  rw [← Nat.mod_add_div (y &&& 4026531840) (2 ^ 28), Nat.and_mod_two_pow, Nat.and_div_two_pow, e, Nat.mul_mod_right, Nat.and_zero, Nat.div_eq_of_lt (show y < 2 ^ 28 by omega),
    Nat.zero_and, mul_zero, add_zero]
theorem vecOK_of {L : Lay} {H4 : ℕ} (P : LayP L H4) {X : ℕ} (h1 : X < B ^ 50) (h2 : ∀ i < 50, dg B X i < 268435456) : vecOK H4 X = true := by
  unfold vecOK
  rw [Bool.and_eq_true]
  constructor
  · have : X &&& H4 = 0 := by
      have w : (2 : ℕ) ^ 32 = B := by norm_num
      nth_rewrite 1 [← pk_dg h1]
      rw [P.H4, ← w, pk_land (fun i _ => dg_lt (by norm_num) _ _) (fun _ _ => by norm_num), pk_congr (g := fun _ => 0) fun i hi => by rw [w]; exact small_and (h2 i hi), pk_zero]
    show Nat.beq (X &&& H4) 0 = true
    rw [this]; rfl
  · have h : X + 1 ≤ 2 ^ 1600 := by rw [two1920']; exact h1
    exact Nat.ble_eq_true_of_le h

theorem l8_b8 (T e : ℕ) : b8 T (8 * e) = l8 T e := rfl
/-- **A face.** -/
theorem facF_sound {L : Lay} {H4 : ℕ} (P : LayP L H4) {l : List Sm} {b v1 v2 v3 : ℕ → ℕ → ℕ}
    (S : ∀ a < l.length, SlP (slOf (l.getD a sm0)) (b a) (v1 a) (v2 a) (v3 a) ∧ (l.getD a sm0).c = 32 * a) {d XX lo hi : ℕ} {f : Fa} {K : ℕ} (hK : K < 2147483648)
    {X1 X2 X3 : ℕ} (e1 : v32 XX (xb f.e1 f.s1) = X1) (e2 : v32 XX (xb f.e2 f.s2) = X2) (e3 : v32 XX (xb f.e3 f.s3) = X3)
    (l1 : ∀ j < 50, dg B X1 j < 268435456) (l2 : X2 < B ^ 50 ∧ ∀ j < 50, dg B X2 j < 268435456) (l3 : X3 < B ^ 50 ∧ ∀ j < 50, dg B X3 j < 268435456)
    (r1 : l8 hi f.e1 ≤ 50) (r2 : l8 hi f.e2 ≤ 50) (r3 : l8 hi f.e3 ≤ 50) (h : facF L l d XX lo hi (fqA f) K = true) :
    ∀ a b' c, l8 lo f.e1 ≤ a → a < l8 hi f.e1 → l8 lo f.e2 ≤ b' → b' < l8 hi f.e2 → l8 lo f.e3 ≤ c → c < l8 hi f.e3 →
      2147483648 ≤ b a (52 * b' + c) + (ln d f.x1 * v1 a (52 * b' + c) + (ln d f.x2 * v2 a (52 * b' + c) + (ln d f.x3 * v3 a (52 * b' + c) +
        (dg B X2 b' + (dg B X3 c + K) + dg B X1 a)))) := by
  intro a b' c h1 h2 h3 h4 h5 h6
  have h : frc (ln d f.x1) (fun d1 => frc (ln d f.x2) fun d2 => frc (ln d f.x3) fun d3 => Nat.ble (d1 + (d2 + d3)) 1024 &&
    frc (l8 lo f.e1) fun a0 => frc (l8 hi f.e1 - a0) fun k => frc (matK L (v32 XX (xb f.e2 f.s2)) (v32 XX (xb f.e3 f.s3)) K) fun C =>
      frc (maskK L (l8 lo f.e2) (l8 hi f.e2) (l8 lo f.e3) (l8 hi f.e3)) fun M => frc (v32 XX (xb f.e1 f.s1)) fun X => drpF (fun l => slbF M L.O C d1 d2 d3 X l k) a0 l) = true := h
  simp only [frc_eq, Bool.and_eq_true] at h
  obtain ⟨hd, h⟩ := h
  rw [e1, e2, e3] at h
  obtain ⟨g1, g2⟩ := drpF_sound h
  obtain ⟨g3, g4⟩ := slbF_sound g2
  rw [List.length_drop] at g3
  have al : a < l.length := by omega
  have t := g4 (a - l8 lo f.e1) (by omega)
  have ed : (l.drop (l8 lo f.e1)).getD (a - l8 lo f.e1) sm0 = l.getD a sm0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD, Nat.add_sub_cancel' h1]
  rw [ed, mask_eq P (h3.trans h4.le) r2 (h5.trans h6.le) r3] at t
  obtain ⟨Sa, ca⟩ := S a al
  have x : b32 X1 (l.getD a sm0).c = dg B X1 a := by
    rw [ca]
    show (X1 >>> (32 * a)) % B = _
    unfold dg; rw [Nat.shiftRight_eq_div_pow, pow_mul, show (2 : ℕ) ^ 32 = B by norm_num]
  have q2 : ∀ i, dg B X2 i < 268435456 := fun i => by
    rcases lt_or_ge i 50 with hi | hi
    · exact l2.2 i hi
    · unfold dg; rw [Nat.div_eq_of_lt (lt_of_lt_of_le l2.1 (Nat.pow_le_pow_right (by norm_num) hi))]; norm_num
  have q3 : ∀ i, dg B X3 i < 268435456 := fun i => by
    rcases lt_or_ge i 50 with hi | hi
    · exact l3.2 i hi
    · unfold dg; rw [Nat.div_eq_of_lt (lt_of_lt_of_le l3.1 (Nat.pow_le_pow_right (by norm_num) hi))]; norm_num
  have r := slab_sound (X := X1 >>> (32 * a)) Sa P.O (mat_eq P (vecOK_of P l2.1 l2.2) (vecOK_of P l3.1 l3.2) (K := K)) (fun t _ => ?_) (and_ble.mp hd) (by
      have : (X1 >>> (32 * a)) % B = dg B X1 a := by rw [← x, ca]; rfl
      rw [this]; exact l1 a (by omega)) (by
      have t : allB (slv L.O (matK L X2 X3 K) (ln d f.x1) (ln d f.x2) (ln d f.x3) X1 (l.getD a sm0)) _ = true := t
      unfold slv b32 at t
      rw [ca] at t
      exact t) (52 * b' + c) (by show 52 * b' + c < 2600; omega) (by rw [show (52 * b' + c) / 52 = b' by omega, show (52 * b' + c) % 52 = c by omega]; exact ⟨⟨h3, h4⟩, h5, h6⟩)
  · rw [show (52 * b' + c) / 52 = b' by omega, show (52 * b' + c) % 52 = c by omega, show (X1 >>> (32 * a)) % B = dg B X1 a by rw [← x, ca]; rfl] at r
    exact r
  · have := q2 (t / 52)
    have := q3 (t % 52)
    omega

/-! ### All faces -/
theorem trnF_eq (f : Fd) (k t : ℕ) (g : Fq → Bool) (s : ℕ) : trnF ⟨fqA (turn f 0 0), fqA (turn f 1 0), fqA (turn f 2 0), k, t⟩ g s = g (fqA (turn f s 0)) := by
  match s with
  | 0 => rfl
  | 1 => rfl
  | s + 2 => rfl
theorem facsF_sound {L : Lay} {l : List Sm} {d XX lo hi tu Ks : ℕ} {f : ℕ → Bool} : ∀ {F : List Fd} {i s : ℕ}, facsF L l d XX lo hi tu Ks f (qF F i) s = true →
    f (s + ∑ k ∈ Finset.range F.length, ln Ks (i + k)) = true ∧ ∀ k < F.length, ∃ t, facF L l d XX lo hi (fqA (turn (F.getD k ⟨0, 0, 0, 0, 0, 0, false, false, false⟩) t 0)) (ln Ks (i + k)) = true := by
  intro F
  induction F with
  | nil => intro i s h; have h : f s = true := h; exact ⟨by simpa using h, fun k hk => by simp at hk⟩
  | cons q F ih =>
    intro i s h
    have h : (trnF ⟨fqA (turn q 0 0), fqA (turn q 1 0), fqA (turn q 2 0), 32 * i, 2 * i⟩ (fun q' => facF L l d XX lo hi q' (ln Ks i)) (Nat.mod (tu >>> (2 * i)) 4) &&
      facsF L l d XX lo hi tu Ks f (qF F (i + 1)) (s + ln Ks i)) = true := h
    rw [Bool.and_eq_true, trnF_eq] at h
    obtain ⟨i1, i2⟩ := ih h.2
    refine ⟨?_, fun k hk => ?_⟩
    · rw [List.length_cons, Finset.sum_range_succ', add_zero, add_comm (∑ k ∈ _, _), ← add_assoc]
      refine Eq.trans (congrArg f (congrArg (s + ln Ks i + ·) (Finset.sum_congr rfl fun k _ => ?_))) i1
      rw [show i + (k + 1) = i + 1 + k by ring]
    · cases k with
      | zero => exact ⟨_, by simpa using h.1⟩
      | succ k =>
        obtain ⟨t, ht⟩ := i2 k (by simpa using hk)
        exact ⟨t, by rw [show i + (k + 1) = i + 1 + k by ring]; simpa using ht⟩
end CAP.Face
