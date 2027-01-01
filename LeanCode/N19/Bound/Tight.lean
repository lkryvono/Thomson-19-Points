import N19.Bound.Shut
import CAP.Face.TightKernel

/-! # Tightened boxes

A certificate with a bound below the target shortens the ranges of all edges at the same time (`CAP/Face/TightKernel.lean`). For a configuration with an edge outside of its new range the certificate is a
leaf: the bounds of the two faces of this edge are larger by `δ`. -/
noncomputable section
namespace N19.Hull
open Finset CAP.Face CAP.Face.K CaseGeometry
attribute [local irreducible] CAP.Face.pk
local notation "B" => (4294967296 : ℕ)

/-! ### The faces -/
/-- the number of a slab in the test -/
def slvT (O C0 C1 a1 a2 d1 d2 d3 X : ℕ) (s : Sm) : ℕ := s.b + (d1 * s.v1 + (d2 * s.v2 + (d3 * s.v3 + (cond (Nat.ble a1 s.c && Nat.blt s.c a2) C1 C0 + b32 X s.c * O))))
theorem slbT_sound {M O C0 C1 a1 a2 d1 d2 d3 X : ℕ} : ∀ {l : List Sm} {k : ℕ}, slbT M O C0 C1 a1 a2 d1 d2 d3 X l k = true →
    k ≤ l.length ∧ ∀ i < k, allB (slvT O C0 C1 a1 a2 d1 d2 d3 X (l.getD i sm0)) M = true := by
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
      have h : (allB (slvT O C0 C1 a1 a2 d1 d2 d3 X s) M && slbT M O C0 C1 a1 a2 d1 d2 d3 X l k) = true := h
      rw [Bool.and_eq_true] at h
      obtain ⟨i1, i2⟩ := ih h.2
      refine ⟨by simpa using i1, fun i hi => ?_⟩
      cases i with
      | zero => simpa using h.1
      | succ i => simpa using i2 i (by omega)

/-- the free nodes of a face -/
def Free (fl fh : ℕ) (f : Fa) (a b c : ℕ) : Prop := (l8 fl f.e1 ≤ a ∧ a < l8 fh f.e1) ∧ (l8 fl f.e2 ≤ b ∧ b < l8 fh f.e2) ∧ l8 fl f.e3 ≤ c ∧ c < l8 fh f.e3
instance (fl fh : ℕ) (f : Fa) (a b c : ℕ) : Decidable (Free fl fh f a b c) := by unfold Free; infer_instance
set_option maxHeartbeats 1000000 in
/-- **A face of a tightened box.** -/
theorem facT_sound {L : Lay} {H4 : ℕ} (P : LayP L H4) {l : List Sm} {b v1 v2 v3 : ℕ → ℕ → ℕ}
    (S : ∀ a < l.length, SlP (slOf (l.getD a sm0)) (b a) (v1 a) (v2 a) (v3 a) ∧ (l.getD a sm0).c = 32 * a) {d XX lo hi fl fh δ : ℕ} {f : Fa} {K : ℕ} (hK : K < 2147483648)
    {X1 X2 X3 : ℕ} (e1 : v32 XX (xb f.e1 f.s1) = X1) (e2 : v32 XX (xb f.e2 f.s2) = X2) (e3 : v32 XX (xb f.e3 f.s3) = X3)
    (l1 : ∀ j < 50, dg B X1 j < 268435456) (l2 : X2 < B ^ 50 ∧ ∀ j < 50, dg B X2 j < 268435456) (l3 : X3 < B ^ 50 ∧ ∀ j < 50, dg B X3 j < 268435456)
    (r1 : l8 hi f.e1 ≤ 50) (r2 : l8 hi f.e2 ≤ 50) (r3 : l8 hi f.e3 ≤ 50) (m2 : l8 fl f.e2 ≤ l8 fh f.e2 ∧ l8 fh f.e2 ≤ 50) (m3 : l8 fl f.e3 ≤ l8 fh f.e3 ∧ l8 fh f.e3 ≤ 50)
    (h : facT L l d XX lo hi fl fh δ (fqA f) K = true) :
    δ ≤ K ∧ ∀ a b' c, l8 lo f.e1 ≤ a → a < l8 hi f.e1 → l8 lo f.e2 ≤ b' → b' < l8 hi f.e2 → l8 lo f.e3 ≤ c → c < l8 hi f.e3 →
      2147483648 ≤ b a (52 * b' + c) + (ln d f.x1 * v1 a (52 * b' + c) + (ln d f.x2 * v2 a (52 * b' + c) + (ln d f.x3 * v3 a (52 * b' + c) +
        (dg B X2 b' + (dg B X3 c + if Free fl fh f a b' c then K else K - δ) + dg B X1 a)))) := by
  have h : frc (ln d f.x1) (fun d1 => frc (ln d f.x2) fun d2 => frc (ln d f.x3) fun d3 => (Nat.ble δ K && Nat.ble (d1 + (d2 + d3)) 1024) &&
    frc (l8 lo f.e1) fun a0 => frc (l8 hi f.e1 - a0) fun k => frc (matK L (v32 XX (xb f.e2 f.s2)) (v32 XX (xb f.e3 f.s3)) (K - δ)) fun C0 =>
      frc (C0 + δ * (maskK L (l8 fl f.e2) (l8 fh f.e2) (l8 fl f.e3) (l8 fh f.e3) >>> 31)) fun C1 => frc (maskK L (l8 lo f.e2) (l8 hi f.e2) (l8 lo f.e3) (l8 hi f.e3)) fun M =>
        frc (v32 XX (xb f.e1 f.s1)) fun X => frc (32 * l8 fl f.e1) fun a1 => frc (32 * l8 fh f.e1) fun a2 => drpF (fun l => slbT M L.O C0 C1 a1 a2 d1 d2 d3 X l k) a0 l) = true := h
  simp only [frc_eq, Bool.and_eq_true] at h
  obtain ⟨⟨hδ, hd⟩, h⟩ := h
  have hδ := and_ble.mp hδ
  rw [e1, e2, e3] at h
  refine ⟨hδ, fun a b' c h1 h2 h3 h4 h5 h6 => ?_⟩
  obtain ⟨g1, g2⟩ := drpF_sound h
  obtain ⟨g3, g4⟩ := slbT_sound g2
  rw [List.length_drop] at g3
  have al : a < l.length := by omega
  have t := g4 (a - l8 lo f.e1) (by omega)
  have ed : (l.drop (l8 lo f.e1)).getD (a - l8 lo f.e1) sm0 = l.getD a sm0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD, Nat.add_sub_cancel' h1]
  rw [ed, mask_eq P (h3.trans h4.le) r2 (h5.trans h6.le) r3] at t
  obtain ⟨Sa, ca⟩ := S a al
  have xa : (X1 >>> (32 * a)) % B = dg B X1 a := by
    unfold dg; rw [Nat.shiftRight_eq_div_pow, pow_mul, show (2 : ℕ) ^ 32 = B by norm_num]
  have q2 : ∀ i, dg B X2 i < 268435456 := fun i => by
    rcases lt_or_ge i 50 with hi | hi
    · exact l2.2 i hi
    · unfold dg; rw [Nat.div_eq_of_lt (lt_of_lt_of_le l2.1 (Nat.pow_le_pow_right (by norm_num) hi))]; norm_num
  have q3 : ∀ i, dg B X3 i < 268435456 := fun i => by
    rcases lt_or_ge i 50 with hi | hi
    · exact l3.2 i hi
    · unfold dg; rw [Nat.div_eq_of_lt (lt_of_lt_of_le l3.1 (Nat.pow_le_pow_right (by norm_num) hi))]; norm_num
  -- the two matrices
  have c0 := mat_eq P (vecOK_of P l2.1 l2.2) (vecOK_of P l3.1 l3.2) (K := K - δ)
  have c1 : matK L X2 X3 (K - δ) + δ * (maskK L (l8 fl f.e2) (l8 fh f.e2) (l8 fl f.e3) (l8 fh f.e3) >>> 31) = pk B NL fun t => dg B X2 (t / 52) + (dg B X3 (t % 52) + (K - δ)) +
      δ * (if (l8 fl f.e2 ≤ t / 52 ∧ t / 52 < l8 fh f.e2) ∧ l8 fl f.e3 ≤ t % 52 ∧ t % 52 < l8 fh f.e3 then 1 else 0) := by
    have s : (pk B NL fun t => if (l8 fl f.e2 ≤ t / 52 ∧ t / 52 < l8 fh f.e2) ∧ l8 fl f.e3 ≤ t % 52 ∧ t % 52 < l8 fh f.e3 then 2147483648 else 0) >>> 31 =
        pk B NL fun t => if (l8 fl f.e2 ≤ t / 52 ∧ t / 52 < l8 fh f.e2) ∧ l8 fl f.e3 ≤ t % 52 ∧ t % 52 < l8 fh f.e3 then 1 else 0 := by
      have : (pk B NL fun t => if (l8 fl f.e2 ≤ t / 52 ∧ t / 52 < l8 fh f.e2) ∧ l8 fl f.e3 ≤ t % 52 ∧ t % 52 < l8 fh f.e3 then 2147483648 else 0) =
          2147483648 * pk B NL fun t => if (l8 fl f.e2 ≤ t / 52 ∧ t / 52 < l8 fh f.e2) ∧ l8 fl f.e3 ≤ t % 52 ∧ t % 52 < l8 fh f.e3 then 1 else 0 := by
        rw [pk_mul]; exact pk_congr fun i _ => by split_ifs <;> rfl
      rw [this, Nat.shiftRight_eq_div_pow]; exact Nat.mul_div_cancel_left _ (by norm_num)
    rw [c0, mask_eq P m2.1 m2.2 m3.1 m3.2, s, pk_mul, pk_add]
  have t : allB (slvT L.O (matK L X2 X3 (K - δ)) (matK L X2 X3 (K - δ) + δ * (maskK L (l8 fl f.e2) (l8 fh f.e2) (l8 fl f.e3) (l8 fh f.e3) >>> 31)) (32 * l8 fl f.e1) (32 * l8 fh f.e1)
    (ln d f.x1) (ln d f.x2) (ln d f.x3) X1 (l.getD a sm0)) _ = true := t
  unfold slvT b32 at t
  rw [ca] at t
  have p1 : (52 * b' + c) / 52 = b' := by omega
  have p2 : (52 * b' + c) % 52 = c := by omega
  have p3 : 52 * b' + c < NL := by show 52 * b' + c < 2600; omega
  by_cases fa : l8 fl f.e1 ≤ a ∧ a < l8 fh f.e1
  · have cc : (Nat.ble (32 * l8 fl f.e1) (32 * a) && Nat.blt (32 * a) (32 * l8 fh f.e1)) = true := by
      rw [Bool.and_eq_true]; exact ⟨Nat.ble_eq_true_of_le (by omega), Nat.ble_eq_true_of_le (by omega)⟩
    rw [cc, cond_true] at t
    have r := slab_sound (X := X1 >>> (32 * a)) Sa P.O c1 (fun t _ => by have := q2 (t / 52); have := q3 (t % 52); split_ifs <;> omega) (and_ble.mp hd) (by rw [xa]; exact l1 a (by omega)) t
      (52 * b' + c) p3 (by rw [p1, p2]; exact ⟨⟨h3, h4⟩, h5, h6⟩)
    rw [p1, p2, xa] at r
    by_cases fb : (l8 fl f.e2 ≤ b' ∧ b' < l8 fh f.e2) ∧ l8 fl f.e3 ≤ c ∧ c < l8 fh f.e3
    · rw [if_pos fb] at r; rw [if_pos (show Free fl fh f a b' c from ⟨fa, fb⟩)]; omega
    · rw [if_neg fb] at r; rw [if_neg fun q : Free fl fh f a b' c => fb q.2]; omega
  · have cc : (Nat.ble (32 * l8 fl f.e1) (32 * a) && Nat.blt (32 * a) (32 * l8 fh f.e1)) = false := by
      rw [Bool.eq_false_iff]; intro q; rw [Bool.and_eq_true] at q
      have q1 := Nat.le_of_ble_eq_true q.1
      have q2 : 32 * a < 32 * l8 fh f.e1 := Nat.le_of_ble_eq_true q.2
      exact fa ⟨by omega, by omega⟩
    rw [cc, cond_false] at t
    have r := slab_sound (X := X1 >>> (32 * a)) Sa P.O c0 (fun t _ => by have := q2 (t / 52); have := q3 (t % 52); omega) (and_ble.mp hd) (by rw [xa]; exact l1 a (by omega)) t
      (52 * b' + c) p3 (by rw [p1, p2]; exact ⟨⟨h3, h4⟩, h5, h6⟩)
    rw [p1, p2, xa] at r
    rw [if_neg fun q : Free fl fh f a b' c => fa q.1]; exact r
theorem facsT_sound {L : Lay} {l : List Sm} {d XX lo hi fl fh δ tu Ks : ℕ} {f : ℕ → Bool} : ∀ {F : List Fd} {i s : ℕ}, facsT L l d XX lo hi fl fh δ tu Ks f (qF F i) s = true →
    f (s + ∑ k ∈ Finset.range F.length, ln Ks (i + k)) = true ∧ ∀ k < F.length, ∃ t, facT L l d XX lo hi fl fh δ (fqA (turn (F.getD k fd0) t 0)) (ln Ks (i + k)) = true := by
  intro F
  induction F with
  | nil => intro i s h; have h : f s = true := h; exact ⟨by simpa using h, fun k hk => by simp at hk⟩
  | cons q F ih =>
    intro i s h
    have h : (trnF ⟨fqA (turn q 0 0), fqA (turn q 1 0), fqA (turn q 2 0), 32 * i, 2 * i⟩ (fun q' => facT L l d XX lo hi fl fh δ q' (ln Ks i)) (Nat.mod (tu >>> (2 * i)) 4) &&
      facsT L l d XX lo hi fl fh δ tu Ks f (qF F (i + 1)) (s + ln Ks i)) = true := h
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

/-! ### Every edge has two faces -/
/-- the face `f` has the edge `e` -/
def hasE (f : Fd) (e : ℕ) : Prop := f.e1 = e ∨ f.e2 = e ∨ f.e3 = e
instance (f : Fd) (e : ℕ) : Decidable (hasE f e) := by unfold hasE; infer_instance
theorem two_faces {h : Hd} (H : HdP h) {e : ℕ} (he : e < 51) : 2 ≤ ∑ k ∈ range 34, if hasE (h.F.getD k fd0) e then 1 else 0 := by
  -- the sides of all faces are the numbers below 102
  have len : (h.F.flatMap inc).length = 102 := by
    rw [List.length_flatMap, show (h.F.map fun a => (inc a).length) = h.F.map fun _ => 3 from List.map_congr_left fun f _ => rfl, List.map_const', List.sum_replicate, H.lF]; rfl
  have lt : ∀ c ∈ h.F.flatMap inc, c < 102 := fun c hc => by
    obtain ⟨f, hf, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨-, ⟨f1, f2, f3⟩, -⟩ := H.F f hf
    simp only [inc, List.mem_cons, List.not_mem_nil, or_false, Nat.add_eq, Nat.mul_eq] at hc
    rcases hc with rfl | rfl | rfl
    · cases f.s1 <;> simp only [cond_true, cond_false] <;> omega
    · cases f.s2 <;> simp only [cond_true, cond_false] <;> omega
    · cases f.s3 <;> simp only [cond_true, cond_false] <;> omega
  have all : (h.F.flatMap inc).toFinset = range 102 :=
    Finset.eq_of_subset_of_card_le (fun c hc => mem_range.mpr (lt c (List.mem_toFinset.mp hc))) (by rw [card_range, List.toFinset_card_of_nodup H.ci, len])
  have get : ∀ c < 102, ∃ k < 34, c ∈ inc (h.F.getD k fd0) := fun c hc => by
    have : c ∈ h.F.flatMap inc := List.mem_toFinset.mp (by rw [all]; exact mem_range.mpr hc)
    obtain ⟨f, hf, hc⟩ := List.mem_flatMap.mp this
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hf
    exact ⟨k, by rw [← H.lF]; exact hk, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact hc⟩
  have half : ∀ (f : Fd) (s : ℕ), s < 2 → 2 * e + s ∈ inc f → hasE f e := fun f s hs hc => by
    simp only [inc, List.mem_cons, List.not_mem_nil, or_false, Nat.add_eq, Nat.mul_eq] at hc
    unfold hasE
    rcases hc with q | q | q
    · left; revert q; cases f.s1 <;> simp only [cond_true, cond_false] <;> omega
    · right; left; revert q; cases f.s2 <;> simp only [cond_true, cond_false] <;> omega
    · right; right; revert q; cases f.s3 <;> simp only [cond_true, cond_false] <;> omega
  obtain ⟨k1, hk1, c1⟩ := get (2 * e + 0) (by omega)
  obtain ⟨k2, hk2, c2⟩ := get (2 * e + 1) (by omega)
  have ne : k1 ≠ k2 := by
    rintro rfl
    have mF : h.F.getD k1 fd0 ∈ h.F := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [H.lF]; exact hk1)]; exact List.getElem_mem _
    obtain ⟨⟨x1, x2, -⟩, -, g1, g2, g3⟩ := H.F _ mF
    generalize h.F.getD k1 fd0 = f at *
    have n12 : f.e1 ≠ f.e2 := fun q => by rw [q, g2] at g1; have := congrArg Prod.fst g1; simp only at this; omega
    have n13 : f.e1 ≠ f.e3 := fun q => by rw [q, g3] at g1; have := congrArg Prod.fst g1; simp only at this; omega
    have n23 : f.e2 ≠ f.e3 := fun q => by rw [q, g3] at g2; have := congrArg Prod.snd g2; simp only at this; omega
    simp only [inc, List.mem_cons, List.not_mem_nil, or_false, Nat.add_eq, Nat.mul_eq] at c1 c2
    revert c1 c2
    cases f.s1 <;> cases f.s2 <;> cases f.s3 <;> simp only [cond_true, cond_false] <;> omega
  calc 2 = ∑ k ∈ ({k1, k2} : Finset ℕ), 1 := by rw [sum_const, card_pair ne]; rfl
    _ = ∑ k ∈ ({k1, k2} : Finset ℕ), if hasE (h.F.getD k fd0) e then 1 else 0 := by
      refine sum_congr rfl fun k hk => ?_
      rw [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl
      · rw [if_pos (half _ 0 (by norm_num) c1)]
      · rw [if_pos (half _ 1 (by norm_num) c2)]
    _ ≤ _ := sum_le_sum_of_subset (fun k hk => by rw [mem_insert, mem_singleton] at hk; rcases hk with rfl | rfl <;> exact mem_range.mpr (by assumption))

/-! ### The box -/
variable {T : List Nd}
/-- a minimizer with the products in the box `lo, hi` has the property `N`, or its products lie in the box `lo', hi'` -/
def Red (T : List Nd) (h : Hd) (N : Config → Equiv.Perm Label → Prop) (lo hi lo' hi' : ℕ) : Prop :=
  ∀ Y, minimizes Y → ∀ (A : Faceted Y) (σ : Equiv.Perm Label), HasHull A h σ → InBox T h lo hi Y σ → N Y σ ∨ InBox T h lo' hi' Y σ
theorem Red.shut {h : Hd} {N : Config → Equiv.Perm Label → Prop} {lo hi lo' hi' : ℕ} (r : Red T h N lo hi lo' hi') (s : Shut T h N lo' hi') : Shut T h N lo hi :=
  fun Y hY A σ hσ b => (r Y hY A σ hσ b).elim id (s Y hY A σ hσ)

/-- what the comparison of the ranges says about one edge -/
theorem relT_sound {lo hi fl fh lo' hi' : ℕ} (t : relT lo hi fl fh lo' hi' = true) {e : ℕ} (he : e < 51) : l8 fl e ≤ l8 fh e ∧ l8 fh e ≤ l8 hi e ∧ (l8 lo' e ≤ l8 lo e ∨ l8 lo' e < l8 fl e) ∧
    (l8 hi e ≤ l8 hi' e ∨ l8 fh e < l8 hi' e) := by
  have t := allN_iff.mp t e he
  rw [band_iff, band_iff, band_iff] at t
  obtain ⟨⟨t1, t2⟩, t3, t4⟩ := t
  refine ⟨Nat.le_of_ble_eq_true t1, Nat.le_of_ble_eq_true t2, ((Bool.or_eq_true _ _).mp t3).imp Nat.le_of_ble_eq_true fun q => Nat.le_of_ble_eq_true q,
    ((Bool.or_eq_true _ _).mp t4).imp Nat.le_of_ble_eq_true fun q => Nat.le_of_ble_eq_true q⟩

theorem fin_tight {Z S S2 V X N O d : ℕ} (h : Z + S * 16777216 + V * 16777216 + X ≤ N * 524288 + O + d * 33554432) (s : S2 + 2 * d ≤ S) : Z + S2 * 16777216 + V * 16777216 + X ≤ N * 524288 + O := by
  have := Nat.mul_le_mul_right 16777216 s
  linarith
set_option maxHeartbeats 1000000 in
/-- **A certificate that passes the test tightens its box.** -/
theorem tight (K : Known) {far n' : ℕ} {R : List Row} {hats : List ℕ} {p : ℕ → ℝ} {s0 o1 o2 oc : ℕ} {q : Cq} (P : CqP leg 180960000 far n' T R hats p s0 o1 o2 oc q)
    (Q : CqF q s0 o1 o2 oc) (U2 : U * 2 ^ 51 ≤ q.U2) (p0 : p 0 ≤ -1) (p1 : conp% ≤ p n') {h : Hd} (H : HdP h) {lo hi : ℕ} {n : Tn} {l : Lq} {Bs : List Bq} {D E F : Bq → ℕ → ℕ → ℕ} {ρ : Bq → ℝ}
    (hb : ∀ b ∈ Bs, BallP b (D b) (E b) (F b) (ρ b)) {N : Config → Equiv.Perm Label → Prop}
    (hN : ∀ b ∈ Bs, ∀ Y σ, dst (D b) (E b) (F b) Y σ < ρ b → N Y σ) (t : leafT q (hqOf h) Bs lo hi n l = true) : Red T h N lo hi n.lo' n.hi' := by
  rw [leafT_G, Bool.and_eq_true] at t
  obtain ⟨rl, t⟩ := t
  obtain ⟨σ, tr, a1, a2, X, sl, G, f, t, fin⟩ := leafG_sound (D := D) (E := E) (F := F) P (ends_ok H).1 (ends_ok H).2 H.lE (fun x hx => (hb x.2 (List.of_mem_zip (a := x.1) (b := x.2) hx).2).P) t
  obtain ⟨H4, lay⟩ := P.lay
  obtain ⟨t, fa⟩ := facsT_sound t
  simp only [zero_add] at t fa
  choose! tu htu using fa
  have fin := fin _ t
  intro Y hY A τ hτ box
  by_cases all : InBox T h n.lo' n.hi' Y τ
  · exact .inr all
  left
  unfold InBox at all
  push Not at all
  obtain ⟨e0, he, out⟩ := all
  obtain ⟨i, i0, i1, ix⟩ := box e0 he
  obtain ⟨-, w2, w3, w4⟩ := relT_sound rl he
  have h50 := G.h60 e0 he
  -- the nodes of the cell are not free
  have nf : ∀ a, i ≤ a → a < i + 2 → ¬(l8 n.fl e0 ≤ a ∧ a < l8 n.fh e0) := fun a a0 a1 ⟨q1, q2⟩ => by
    refine out ⟨i, ?_, ?_, ix⟩
    · rcases w3 with w | w <;> omega
    · rcases w4 with w | w <;> omega
  -- the box of the cell
  have lo2 : ∀ e, l8 (set8 lo e0 i) e = if e = e0 then i else l8 lo e := fun e => l8_set (by omega) e
  have hi2 : ∀ e, l8 (set8 hi e0 (i + 2)) e = if e = e0 then i + 2 else l8 hi e := fun e => l8_set (by omega) e
  have sub : ∀ e < 51, l8 lo e ≤ l8 (set8 lo e0 i) e ∧ l8 (set8 hi e0 (i + 2)) e ≤ l8 hi e := fun e _ => by
    rw [lo2, hi2]; by_cases q : e = e0
    · subst q; rw [if_pos rfl, if_pos rfl]; omega
    · rw [if_neg q, if_neg q]; exact ⟨le_rfl, le_rfl⟩
  let Ks : ℕ → ℕ := fun k => if hasE (h.F.getD k fd0) e0 then ln l.Ks k - n.δ else ln l.Ks k
  have kv : ∀ k, Ks k = if hasE (h.F.getD k fd0) e0 then ln l.Ks k - n.δ else ln l.Ks k := fun _ => rfl
  have kl : ∀ k, Ks k ≤ ln l.Ks k := fun k => by rw [kv]; split_ifs <;> omega
  have face : ∀ k < 34, n.δ ≤ ln l.Ks k ∧ FaceP leg T (uL 50 (nuL l) hats) ((180960000 : ℕ) / 100000000) l.m l.d (oc / 2 ^ 50 + 65535 * s0 / 2 ^ 27)
      (fun e => hh o1 o2 fun j => σ j (edAt (edsK (set8 lo e0 i) (set8 hi e0 (i + 2)) h.E 0 [] []) e).y (edAt (edsK (set8 lo e0 i) (set8 hi e0 (i + 2)) h.E 0 [] []) e).z) tr
      (edsK (set8 lo e0 i) (set8 hi e0 (i + 2)) h.E 0 [] []) (turn (h.F.getD k fd0) (tu k) (2147483648 - Ks k)) := fun k hk => by
    have mF : h.F.getD k fd0 ∈ h.F := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [H.lF]; exact hk)]; exact List.getElem_mem _
    obtain ⟨f1, f2, f3⟩ := turn_lt (H.F _ mF).2.1 (tu k)
    have has : hasE (h.F.getD k fd0) e0 → (turn (h.F.getD k fd0) (tu k) 0).e1 = e0 ∨ (turn (h.F.getD k fd0) (tu k) 0).e2 = e0 ∨ (turn (h.F.getD k fd0) (tu k) 0).e3 = e0 := fun q => by
      unfold hasE at q
      match tu k with
      | 0 => exact q
      | 1 => exact q.elim (fun q => .inr (.inr q)) fun q => q.elim .inl fun q => .inr (.inl q)
      | _ + 2 => exact q.elim (fun q => .inr (.inl q)) fun q => q.elim (fun q => .inr (.inr q)) .inl
    have w := htu k (by rw [H.lF]; exact hk)
    rw [turn_k]
    have Kk := G.Kl k hk
    have fr : ∀ e < 51, l8 n.fl e ≤ l8 n.fh e ∧ l8 n.fh e ≤ 50 := fun e he => ⟨(relT_sound rl he).1, (relT_sound rl he).2.1.trans (G.h60 e he)⟩
    obtain ⟨d0, node⟩ := facT_sound lay G.SL Kk (G.vX _ f1 _) (G.vX _ f2 _) (G.vX _ f3 _) (G.dX _ f1 _).2 (G.dX _ f2 _) (G.dX _ f3 _) (G.h60 _ f1) (G.h60 _ f2) (G.h60 _ f3) (fr _ f2) (fr _ f3) w
    refine ⟨d0, G.face P H.lE f1 f2 f3 (fun e he => ((sub e he).2).trans (G.h60 e he)) ((kl k).trans_lt Kk) fun a b c h1 h2 h3 h4 h5 h6 => ?_⟩
    have r := node a b c ((sub _ f1).1.trans h1) (h2.trans_le (sub _ f1).2) ((sub _ f2).1.trans h3) (h4.trans_le (sub _ f2).2) ((sub _ f3).1.trans h5) (h6.trans_le (sub _ f3).2)
    refine r.trans ?_
    have key : (if Free n.fl n.fh (turn (h.F.getD k fd0) (tu k) 0) a b c then ln l.Ks k else ln l.Ks k - n.δ) ≤ Ks k := by
      rw [kv]
      by_cases q : hasE (h.F.getD k fd0) e0
      · rw [if_pos q, if_neg]
        rintro ⟨w1, w2, w3⟩
        rcases has q with q | q | q
        · rw [q, lo2, if_pos rfl] at h1; rw [q, hi2, if_pos rfl] at h2; rw [q] at w1; exact nf a h1 h2 w1
        · rw [q, lo2, if_pos rfl] at h3; rw [q, hi2, if_pos rfl] at h4; rw [q] at w2; exact nf b h3 h4 w2
        · rw [q, lo2, if_pos rfl] at h5; rw [q, hi2, if_pos rfl] at h6; rw [q] at w3; exact nf c h5 h6 w3
      · rw [if_neg q]; split_ifs <;> omega
    omega
  have sums : (∑ k ∈ range 34, Ks k) + 2 * n.δ ≤ ∑ k ∈ range 34, ln l.Ks k := by
    have e : ∀ k ∈ range 34, ln l.Ks k = Ks k + n.δ * if hasE (h.F.getD k fd0) e0 then 1 else 0 := fun k hk => by
      have := (face k (mem_range.mp hk)).1
      rw [kv]
      split_ifs <;> omega
    rw [sum_congr rfl e, sum_add_distrib, ← mul_sum]
    have := Nat.mul_le_mul_left n.δ (two_faces H he)
    omega
  have final := fin
  beta_reduce at final
  rw [H.lF] at final
  replace final : q.U2 + ((List.zip l.mu Bs).map fun p => p.1 * p.2.k).sum + (∑ k ∈ range 34, Ks k) * 16777216 + (∑ i ∈ range 19, ht fun k => σ k i i) * 16777216 +
      q.P2 * (19 * l.m + ∑ i ∈ range 19, ln l.d i) ≤ (∑ k ∈ range h.N.length, ln l.ks k) * 524288 + q.os := by
    exact fin_tight final sums
  have C : Cert leg 180960000 n' T hats p s0 o1 o2 oc q h (set8 lo e0 i) (set8 hi e0 (i + 2)) l Bs D E F σ tr tu Ks :=
    ⟨G.sv, G.out, fun k hk => by rw [H.lF] at hk; exact ⟨(kl k).trans_lt (G.Kl k hk), (face k hk).2⟩, final⟩
  refine cert_shut K P Q U2 p0 p1 H hb hN C Y hY A τ hτ fun e he' => ?_
  rw [lo2, hi2]
  by_cases q : e = e0
  · subst q; rw [if_pos rfl, if_pos rfl]; exact ⟨i, le_rfl, by omega, ix⟩
  · rw [if_neg q, if_neg q]; exact box e he'
end N19.Hull
