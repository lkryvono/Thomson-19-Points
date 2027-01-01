import N19.Bound.SideData
import N19.Bound.Shut
import CAP.Face.FastTabKernel

/-! # The facts about the constants of the fast test from the tests of the kernel -/
noncomputable section
namespace N19.Hull
open Finset CAP.Face CAP.Face.K CaseGeometry
local notation "B" => (4294967296 : ℕ)
local notation "W" => (18446744073709551616 : ℕ)
attribute [local irreducible] CAP.Face.pk

theorem pk_ones {b : ℕ} (hb : 1 < b) (n : ℕ) : pk b n (fun _ => 1) * (b - 1) + 1 = b ^ n := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    rw [pk_succ, pow_succ]
    obtain ⟨m, rfl⟩ : ∃ m, b = m + 2 := ⟨b - 2, by omega⟩
    rw [show m + 2 - 1 = m + 1 by omega] at ih ⊢
    rw [← ih]; ring
theorem onesB_iff {b n v x : ℕ} (hb : 1 < b) (h : onesB b n v x = true) : x = pk b n fun _ => v := by
  have h : x * (b - 1) + v = v * b ^ n := beq_iff.mp h
  have o := pk_ones hb n
  have e : pk b n (fun _ => v) = v * pk b n fun _ => 1 := by rw [pk_mul]; exact pk_congr fun _ _ => (mul_one v).symm
  rw [e]
  have : x * (b - 1) = (v * pk b n fun _ => 1) * (b - 1) := by
    have : v * b ^ n = (v * pk b n fun _ => 1) * (b - 1) + v := by rw [← o]; ring
    omega
  exact Nat.eq_of_mul_eq_mul_right (by omega) this
theorem tabN_eq (t : T6) : tabN t 0 = t.p1 ∧ tabN t 1 = t.p2 ∧ tabN t 2 = t.p3 ∧ tabN t 3 = t.p4 ∧ tabN t 4 = t.p5 ∧ tabN t 5 = t.p6 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem t6P_of {M : ℕ} {t : T6} (h : t6T M t = true) : T6P M t fun k => dg W (tabN t k) := by
  have h := allN_iff.mp h
  have l : ∀ k < 6, tabN t k < W ^ M ∧ ∀ j < M, dg W (tabN t k) j ≤ 33554432 := fun k hk => by
    have := h k hk
    rw [band_iff, blt_iff] at this
    refine ⟨this.1, fun j hj => ?_⟩
    have := ble_iff.mp (allN_iff.mp this.2 j hj)
    rwa [lw_eq] at this
  exact ⟨(pk_dg (l 0 (by norm_num)).1).symm, (pk_dg (l 1 (by norm_num)).1).symm, (pk_dg (l 2 (by norm_num)).1).symm, (pk_dg (l 3 (by norm_num)).1).symm, (pk_dg (l 4 (by norm_num)).1).symm,
    (pk_dg (l 5 (by norm_num)).1).symm, fun k hk j hj => (l k hk).2 j hj⟩
theorem lanT_sound {t : T6} {P : List ℕ} {j : ℕ} (h : lanT t P j = true) : ∀ k < 6, dg W (tabN t k) j = P.getD (2 * k) 0 := fun k hk => by
  have := beq_iff.mp (allN_iff.mp h k hk)
  rwa [lw_eq] at this
theorem two7680 : (2 : ℕ) ^ 6400 = W ^ 100 := by rw [show W = 2 ^ 64 by norm_num, ← pow_mul]

theorem mcP_of {c : Mc} (h : mcT c = true) (m : c.Mh = mt fun i j => if i ≠ j ∧ j < 19 then 2 ^ 64 - 2 ^ 28 else 0) : McP c := by
  unfold mcT at h
  simp only [band_iff] at h
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8⟩ := h
  have o5 := onesB_iff (Nat.one_lt_pow (by norm_num) (by norm_num)) h5
  exact ⟨onesB_iff (by norm_num) h1, onesB_iff (by norm_num) h2, onesB_iff (Nat.one_lt_pow (by norm_num) (by norm_num)) h3, by rw [beq_iff.mp h6, o5]; rfl, onesB_iff (by norm_num) h4, o5,
    beq_iff.mp h7, beq_iff.mp h8, m⟩

/-- the slopes of the multiplier -/
theorem slope_of {far dx : ℕ} (hf : 0 < far) {a b g nu : ℕ → ℕ} (h : ∀ k < 6, ∑ i ∈ range (k + 1), b i ≤ ∑ i ∈ range (k + 1), a i ∧
    1024 * (∑ i ∈ range (k + 1), a i - ∑ i ∈ range (k + 1), b i) * dx * 262144 ≤ g k * far) :
    (1024 * dt nu a - 1024 * dt nu b) * dx * 262144 / far ≤ gs nu g := by
  refine Nat.div_le_of_le_mul ?_
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℕ, ∀ k < 6, ∑ i ∈ range (k + 1), a i = ∑ i ∈ range (k + 1), b i + d k :=
    ⟨fun k => ∑ i ∈ range (k + 1), a i - ∑ i ∈ range (k + 1), b i, fun k hk => by have := (h k hk).1; beta_reduce; omega⟩
  have hg : ∀ k < 6, 1024 * d k * dx * 262144 ≤ g k * far := fun k hk => by have := (h k hk).2; rwa [hd k hk, Nat.add_sub_cancel_left] at this
  have key : dt nu a ≤ dt nu b + gs nu d := by
    have e0 := hd 0 (by norm_num); have e1 := hd 1 (by norm_num); have e2 := hd 2 (by norm_num); have e3 := hd 3 (by norm_num); have e4 := hd 4 (by norm_num); have e5 := hd 5 (by norm_num)
    simp only [sum_range_succ, range_zero, sum_empty, zero_add] at e0 e1 e2 e3 e4 e5
    have c : ∀ x y z : ℕ, ((x : ℤ) - y) * z ≤ ((x - y : ℕ) : ℤ) * z := fun x y z => by
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg z); omega
    have c0 := c (nu 0) (nu 1) (d 0); have c1 := c (nu 1) (nu 2) (d 1); have c2 := c (nu 2) (nu 3) (d 2); have c3 := c (nu 3) (nu 4) (d 3); have c4 := c (nu 4) (nu 5) (d 4)
    have q : ((dt nu a : ℕ) : ℤ) ≤ ((dt nu b + gs nu d : ℕ) : ℤ) := by
      unfold dt gs
      push_cast
      have f0 : (a 0 : ℤ) = b 0 + d 0 := by exact_mod_cast e0
      have f1 : (a 1 : ℤ) = b 1 + d 1 - d 0 := by have : (a 0 : ℤ) + a 1 = b 0 + b 1 + d 1 := by exact_mod_cast e1
                                                  linarith
      have f2 : (a 2 : ℤ) = b 2 + d 2 - d 1 := by have : (a 0 : ℤ) + a 1 + a 2 = b 0 + b 1 + b 2 + d 2 := by exact_mod_cast e2
                                                  linarith
      have f3 : (a 3 : ℤ) = b 3 + d 3 - d 2 := by have : (a 0 : ℤ) + a 1 + a 2 + a 3 = b 0 + b 1 + b 2 + b 3 + d 3 := by exact_mod_cast e3
                                                  linarith
      have f4 : (a 4 : ℤ) = b 4 + d 4 - d 3 := by have : (a 0 : ℤ) + a 1 + a 2 + a 3 + a 4 = b 0 + b 1 + b 2 + b 3 + b 4 + d 4 := by exact_mod_cast e4
                                                  linarith
      have f5 : (a 5 : ℤ) = b 5 + d 5 - d 4 := by have : (a 0 : ℤ) + a 1 + a 2 + a 3 + a 4 + a 5 = b 0 + b 1 + b 2 + b 3 + b 4 + b 5 + d 5 := by exact_mod_cast e5
                                                  linarith
      rw [f0, f1, f2, f3, f4, f5]
      linarith
    exact_mod_cast q
  have m : ∀ x k : ℕ, k < 6 → 1024 * (x * d k) * dx * 262144 ≤ x * g k * far := fun x k hk => by
    calc 1024 * (x * d k) * dx * 262144 = x * (1024 * d k * dx * 262144) := by ring
      _ ≤ x * (g k * far) := Nat.mul_le_mul_left _ (hg k hk)
      _ = _ := by ring
  have m0 := m (nu 0 - nu 1) 0 (by norm_num); have m1 := m (nu 1 - nu 2) 1 (by norm_num); have m2 := m (nu 2 - nu 3) 2 (by norm_num)
  have m3 := m (nu 3 - nu 4) 3 (by norm_num); have m4 := m (nu 4 - nu 5) 4 (by norm_num); have m5 := m (nu 5) 5 (by norm_num)
  calc (1024 * dt nu a - 1024 * dt nu b) * dx * 262144 ≤ 1024 * gs nu d * dx * 262144 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ ≤ far * gs nu g := by
      have e : far * gs nu g = (nu 0 - nu 1) * g 0 * far + ((nu 1 - nu 2) * g 1 * far + ((nu 2 - nu 3) * g 2 * far + ((nu 3 - nu 4) * g 3 * far + ((nu 4 - nu 5) * g 4 * far + nu 5 * g 5 * far)))) := by
        unfold gs; ring
      have e' : 1024 * gs nu d * dx * 262144 = 1024 * ((nu 0 - nu 1) * d 0) * dx * 262144 + (1024 * ((nu 1 - nu 2) * d 1) * dx * 262144 + (1024 * ((nu 2 - nu 3) * d 2) * dx * 262144 +
          (1024 * ((nu 3 - nu 4) * d 3) * dx * 262144 + (1024 * ((nu 4 - nu 5) * d 4) * dx * 262144 + 1024 * (nu 5 * d 5) * dx * 262144)))) := by
        unfold gs; ring
      rw [e, e']
      exact Nat.add_le_add m0 (Nat.add_le_add m1 (Nat.add_le_add m2 (Nat.add_le_add m3 (Nat.add_le_add m4 m5))))
theorem cumT_eq (hats : List ℕ) (a k : ℕ) : cumT hats a k = ∑ i ∈ range (k + 1), ln (hats.getD i 0) a := by
  induction k with
  | zero => rw [sum_range_one]; rfl
  | succ k ih => rw [sum_range_succ, ← ih]; rfl
theorem odd_eq (o1 o2 : ℕ) (P : List ℕ) : odd o1 o2 P = o1 * P.getD 1 0 + o2 * (P.getD 3 0 + P.getD 5 0 + P.getD 7 0 + P.getD 9 0 + P.getD 11 0) := by
  simp only [odd, gt, Nat.add_eq, Nat.mul_eq]

theorem scP_of {far o1 o2 oc : ℕ} (hf : 0 < far) {R : List Row} {hats : List ℕ} {c : Sc} (h : scT c = true) (hn : allN 50 (scN o1 o2 oc hats R c) = true)
    (hi : allN 49 (scI far o1 o2 hats R c) = true) :
    ScP 50 far o1 o2 oc R hats c (dg W c.BB) (fun k => dg W (hatN c k)) (fun k => dg W (gapN c k)) (dg B c.E) := by
  unfold scT at h
  simp only [band_iff] at h
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7⟩ := h
  have a5 := allN_iff.mp h5
  have a6 := allN_iff.mp h6
  have a7 := allN_iff.mp h7
  simp only [band_iff, ble_iff, lw_eq] at a5
  have S : ∀ k < 6, (hatN c k < W ^ 100 ∧ gapN c k < W ^ 100) ∧ (∀ j < 100, dg W (hatN c k) j ≤ 4398046511104 ∧ dg W (gapN c k) j ≤ 4398046511104) ∧
      ∀ j < 50, dg W (hatN c k) (50 + j) = 0 ∧ dg W (gapN c k) j = 0 := fun k hk => by
    have := a7 k hk
    simp only [band_iff, blt_iff] at this
    refine ⟨by have := this.1; rw [← two7680]; exact this, fun j hj => ?_, fun j hj => ?_⟩
    · have := allN_iff.mp this.2.1 j hj
      simpa only [band_iff, ble_iff, lw_eq] using this
    · have := allN_iff.mp this.2.2 j hj
      simpa only [band_iff, beq_iff, lw_eq, Nat.add_eq] using this
  have N := allN_iff.mp hn
  have I := allN_iff.mp hi
  have d : ∀ {x : ℕ}, x < W ^ 100 → x = pk W 100 (dg W x) := fun h => (pk_dg h).symm
  refine ⟨d (by rw [← two7680]; exact blt_iff.mp h1), d (S 0 (by norm_num)).1.1, d (S 1 (by norm_num)).1.1, d (S 2 (by norm_num)).1.1, d (S 3 (by norm_num)).1.1, d (S 4 (by norm_num)).1.1,
    d (S 5 (by norm_num)).1.1, d (S 0 (by norm_num)).1.2, d (S 1 (by norm_num)).1.2, d (S 2 (by norm_num)).1.2, d (S 3 (by norm_num)).1.2, d (S 4 (by norm_num)).1.2, d (S 5 (by norm_num)).1.2,
    onesB_iff (by norm_num) h2, onesB_iff (by norm_num) h3, ?_, fun a ha => ?_, fun i hi => ?_, fun j hj => (a5 j hj).1, fun j hj => (a5 j hj).2, fun k hk j hj => ((S k hk).2.1 j hj).1,
    fun k hk j hj => ((S k hk).2.1 j hj).2, fun k hk j hj => ((S k hk).2.2 j hj).1, fun k hk j hj => ((S k hk).2.2 j hj).2, fun k hk a ha => ?_, fun nu i hi => ?_, fun a ha => ?_, fun i hi => ?_⟩
  · have := blt_iff.mp h4
    have e : B ^ 50 = 2 ^ 1600 := by rw [show B = 2 ^ 32 by norm_num, ← pow_mul]
    exact (pk_dg (by rw [e]; exact this)).symm
  · have := ble_iff.mp (a6 a ha); rwa [ln_dg'] at this
  · have := I i (by omega)
    unfold scI at this
    simp only [band_iff, ble_iff] at this
    have := this.1; rwa [ln_dg'] at this
  · have := N a ha
    unfold scN at this
    rw [band_iff] at this
    have := beq_iff.mp (allN_iff.mp this.1 k hk)
    rwa [lw_eq] at this
  · have := I i (by omega)
    unfold scI at this
    simp only [band_iff] at this
    have s := allN_iff.mp this.2.2
    have := slope_of hf (dx := (rwD R (i + 1)).x - (rwD R i).x) (a := fun k => ln (hats.getD k 0) i) (b := fun k => ln (hats.getD k 0) (i + 1))
      (g := fun k => dg W (gapN c k) (50 + nl i)) (nu := nu) fun k hk => by
        have := s k hk
        rw [band_iff, ble_iff, ble_iff, cumT_eq, cumT_eq, lw_eq] at this
        exact this
    exact this
  · have := N a ha
    unfold scN at this
    rw [band_iff] at this
    have := ble_iff.mp this.2
    rw [odd_eq, lw_eq] at this
    exact this
  · have := I i (by omega)
    unfold scI at this
    simp only [band_iff, ble_iff] at this
    have := this.2.1
    rw [odd_eq, lw_eq] at this
    exact this

theorem egP_of {s : ℕ} {R : List Row} {g : Eg} (h : egT s g = true) (L : LoP g.lo) (v : allN 50 (fun a => lanT g.t (rwD R a).P (nlK a)) = true)
    (c : allN 49 (fun i => lanT g.t (rwD R i).Q (50 + nlK i)) = true) : EgP s R g := by
  unfold egT at h
  simp only [band_iff] at h
  exact ⟨⟨_, t6P_of h.1, fun a ha => lanT_sound (allN_iff.mp v a ha), fun i hi => lanT_sound (allN_iff.mp c i hi)⟩, onesB_iff (by norm_num) h.2.1, onesB_iff (by norm_num) h.2.2.1,
    onesB_iff (by norm_num) h.2.2.2.1, L, ble_iff.mp h.2.2.2.2⟩

theorem og_ofD {D n o1 o2 : ℕ} {G : List Gn} {g : Og} (n0 : 0 < n) (h : ogT n g = true) (hv : allN (n + 1) (ogN D o1 o2 G g) = true) (hi : allN n (ogI D n o1 o2 G g) = true) :
    ∃ V Q iv ic l l', OuR leg n (2 * D) (pn G) V Q iv ic l l' ∧ OgP n o1 o2 g V Q iv ic l l' := by
  unfold ogT at h
  simp only [band_iff] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have h6 := allN_iff.mp h6
  simp only [band_iff, ble_iff, blt_iff, lw_eq] at h6
  have H : ∀ a ≤ n, (gnD G a).r ≤ 32768 ∧ invR (gnD G a).r (gnD G a).I = true ∧ (gnD G a).P.length = 2 * D ∧
      cond (Nat.ble 16384 (gnD G a).r) (valsN ((gnD G a).r - 16384) D (gnD G a).P) (valsT (16384 - (gnD G a).r) D (gnD G a).P) = true ∧ lanT g.t (gnD G a).P a = true ∧
      lw g.B a + (gnD G a).l + odd o1 o2 (gnD G a).P ≤ 9223372036854775808 + (gnD G a).I + (o1 + 5 * o2) * 16777216 := fun a ha => by
    have := allN_iff.mp hv a (by omega)
    unfold ogN at this
    simp only [band_iff, beq_iff, ble_iff, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at this
    exact this
  have I : ∀ i < n, (gnD G (i + 1)).r < (gnD G i).r ∧ 1 ≤ (gnD G (i + 1)).r ∧ invS (gnD G i).r (gnD G (i + 1)).r (gnD G i).C = true ∧ (gnD G i).Q.length = 2 * D ∧
      cond (Nat.ble 16384 (gnD G (i + 1)).r) (cursN ((gnD G (i + 1)).r - 16384) ((gnD G i).r - 16384) D (gnD G i).Q)
        (Bool.and (Nat.ble (gnD G i).r 16384) (cursT (16384 - (gnD G i).r) (16384 - (gnD G (i + 1)).r) D (gnD G i).Q)) = true ∧ lanT g.t (gnD G i).Q (n + 1 + i) = true ∧
      lw g.B (n + 1 + i) + (gnD G i).C + odd o1 o2 (gnD G i).Q ≤ 9223372036854775808 + (gnD G i).l' + (o1 + 5 * o2) * 16777216 ∧ (gnD G i).l' ≤ (gnD G i).l ∧ (gnD G i).l' ≤ (gnD G (i + 1)).l := fun i hi' => by
    have := allN_iff.mp hi i hi'
    unfold ogI at this
    simp only [band_iff, beq_iff, ble_iff, blt_iff, Nat.add_eq, Nat.mul_eq, Nat.sub_eq, Nat.succ_eq_add_one] at this
    exact this
  have r1 : ∀ a ≤ n, 1 ≤ (gnD G a).r := fun a ha => by
    rcases ha.lt_or_eq with l | rfl
    · have := I a l; omega
    · have := I (a - 1) (by omega); rw [show a - 1 + 1 = a by omega] at this; exact this.2.1
  refine ⟨fun a => (gnD G a).P, fun a => (gnD G a).Q, fun a => (gnD G a).I, fun a => (gnD G a).C, fun a => (gnD G a).l, fun a => (gnD G a).l',
    ⟨fun i hi => ?_, fun a ha => (H a ha).2.2.1.ge, fun i hi => (I i hi).2.2.2.1.ge, fun a ha l hl => ?_, fun i hi l hl => ?_, fun a ha => ?_, fun i hi => ?_, fun i hi => (I i hi).2.2.2.2.2.2.2⟩,
    ⟨⟨_, t6P_of h1, fun a ha => lanT_sound (H a ha).2.2.2.2.1, fun i hi => lanT_sound (I i hi).2.2.2.2.2.1⟩,
      ⟨dg W g.B, (pk_dg (blt_iff.mp h5)).symm, h6, fun a ha => ?_, fun i hi => ?_⟩, onesB_iff (by norm_num) h2, onesB_iff (by norm_num) h4, onesB_iff (by norm_num) h3⟩⟩
  · have : ((gnD G (i + 1)).r : ℝ) < (gnD G i).r := by exact_mod_cast (I i hi).1
    unfold pn
    have := div_lt_div_of_pos_right this (by norm_num : (0 : ℝ) < 16384); linarith
  · obtain ⟨h1, -, -, h2, -⟩ := H a ha
    unfold pn
    rcases Nat.lt_or_ge (gnD G a).r 16384 with c | c
    · rw [show Nat.ble 16384 (gnD G a).r = false from Bool.eq_false_iff.mpr fun h => absurd (ble_iff.mp h) (by omega)] at h2
      rw [pn_pos c.le]; exact valsT_sound (by omega) h2 l hl
    · rw [show Nat.ble 16384 (gnD G a).r = true from ble_iff.mpr c] at h2
      rw [pn_neg c]; exact valsN_sound (by omega) h2 l hl
  · obtain ⟨h1, h0, -, -, h2, -⟩ := I i hi
    have h3 := (H i (by omega)).1
    unfold pn
    rcases Nat.lt_or_ge (gnD G (i + 1)).r 16384 with c | c
    · rw [show Nat.ble 16384 (gnD G (i + 1)).r = false from Bool.eq_false_iff.mpr fun h => absurd (ble_iff.mp h) (by omega)] at h2
      have h2 : (Bool.and _ _) = true := h2
      rw [band_iff, ble_iff] at h2
      rw [pn_pos c.le, pn_pos h2.1]
      exact cursT_sound (by omega) (by omega) h2.2 l hl
    · rw [show Nat.ble 16384 (gnD G (i + 1)).r = true from ble_iff.mpr c] at h2
      rw [pn_neg c, pn_neg (by omega : 16384 ≤ (gnD G i).r)]
      exact cursN_sound (by omega) (by omega) h2 l hl
  · exact invR_sound (r1 a ha) (H a ha).2.1
  · obtain ⟨h1, h0, h2, -⟩ := I i hi
    exact invS_sound h0 h1 h2
  · have := (H a ha).2.2.2.2.2
    rwa [odd_eq, lw_eq] at this
  · have := (I i hi).2.2.2.2.2.2.1
    rwa [odd_eq, lw_eq] at this
theorem og_of {n o1 o2 : ℕ} {G : List Gn} {g : Og} (n0 : 0 < n) (h : ogT n g = true) (hv : allN (n + 1) (ogN 6 o1 o2 G g) = true) (hi : allN n (ogI 6 n o1 o2 G g) = true) :
    ∃ V Q iv ic l l', OuR leg n 12 (pn G) V Q iv ic l l' ∧ OgP n o1 o2 g V Q iv ic l l' := og_ofD (D := 6) n0 h hv hi
end N19.Hull
