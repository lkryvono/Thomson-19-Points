import N19.Bound.FaceLeg
import CAP.Face.SideTabKernel
import CAP.Face.PieceAll

/-! # The facts about the tables of the sides from the tests of the kernel -/
noncomputable section
namespace N19.Hull
open Finset CAP.Face CAP.Face.K CaseGeometry
local notation "B" => (4294967296 : ℕ)
local notation "W" => (18446744073709551616 : ℕ)
attribute [local irreducible] CAP.Face.pk

theorem beq_iff {a b : ℕ} : Nat.beq a b = true ↔ a = b := ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩
theorem ble_iff {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b := ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩
theorem blt_iff {a b : ℕ} : Nat.blt a b = true ↔ a < b := ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

/-! ### The axis -/
theorem tabR_of {D far : ℕ} {L : List Nd} {R : List Row} (ax : Axis L) (n : L.length = 50) (lR : R.length = 50) (far0 : 0 < far)
    (h : ∀ i < 50, axrT D far L R i = true) (g : ∀ i < 49, gapT D L R i = true) : TabR leg (2 * D) far L R := by
  have H : ∀ i < 50, _ := fun i hi => by
    have := h i hi
    unfold axrT at this
    simp only [band_iff, beq_iff, ble_iff, blt_iff] at this
    exact this
  have G : ∀ i < 49, _ := fun i hi => by
    have := g i hi
    unfold gapT at this
    simp only [band_iff, ble_iff, blt_iff] at this
    exact this
  have xx : ∀ i < 50, pt L i = ((rwD R i).x : ℝ) / 16384 := fun i hi => by rw [(H i hi).1]; rfl
  refine ⟨ax, by rw [lR, n], fun i hi => (H i (by omega)).1, fun i hi => ?_, fun i hi => (H i (by omega)).2.2.2.1, fun i hi => (G i (by omega)).2.2.2.1, ?_, far0,
    fun i hi => ?_⟩
  · have := G i (by omega)
    show mx (nd L i).e (nd L (i + 1)).e ≤ _
    unfold mx
    cases Nat.ble (nd L i).e (nd L (i + 1)).e
    · exact this.2.1
    · exact this.2.2.1
  · refine ⟨fun i hi => ?_, fun i hi l hl => ?_, fun i hi l hl => ?_⟩
    · have := H i (by omega)
      exact ⟨this.2.2.2.2.1.ge, this.2.2.2.2.2.1.ge⟩
    · have := H i (by omega)
      rw [xx i (by omega)]; exact valsT_sound this.2.1.le this.2.2.2.2.2.2 l hl
    · have := G i (by omega)
      have b := H (i + 1) (by omega)
      obtain ⟨c, h1, h2⟩ := cursT_sound this.1 b.2.1.le this.2.2.2.2 l hl
      refine ⟨c, ?_, ?_⟩
      · unfold sq8; rw [xx i (by omega), xx (i + 1) (by omega)]; exact h1
      · rw [xx i (by omega), xx (i + 1) (by omega)]; exact h2
  · have := H i (by omega)
    rw [show (nd L i).x = (rwD R i).x from this.1.symm]; exact this.2.2.1

/-! ### Lanes -/
theorem valK_sound {j : ℕ} : ∀ {T : List Lg} {P : List ℕ}, valK j T P = true → ValAt j T P := by
  intro T
  induction T with
  | nil => intro P h; cases P with
    | nil => trivial
    | cons x P => exact absurd h Bool.false_ne_true
  | cons t T ih =>
    intro P h
    cases P with
    | nil => exact absurd h Bool.false_ne_true
    | cons x P => cases P with
      | nil => exact absurd h Bool.false_ne_true
      | cons y P =>
        have h : (Bool.and (Nat.beq (lw t.tp j + x) 33554432) (Bool.and (Nat.beq (lw t.tm j + y) 33554432) (valK j T P))) = true := h
        simp only [band_iff, beq_iff, lw_eq] at h
        exact ⟨h.1, h.2.1, ih h.2.2⟩
theorem curK_sound {j : ℕ} : ∀ {T : List Lg} {P : List ℕ}, curK j T P = true → CurAt j T P := by
  intro T
  induction T with
  | nil => intro P h; cases P with
    | nil => trivial
    | cons x P => exact absurd h Bool.false_ne_true
  | cons t T ih =>
    intro P h
    cases P with
    | nil => exact absurd h Bool.false_ne_true
    | cons x P => cases P with
      | nil => exact absurd h Bool.false_ne_true
      | cons y P =>
        have h : (Bool.and (Nat.beq (lw t.tp j) x) (Bool.and (Nat.beq (lw t.tm j) y) (Bool.and (Nat.ble x 33554432) (Bool.and (Nat.ble y 33554432) (curK j T P))))) = true := h
        simp only [band_iff, beq_iff, ble_iff, lw_eq] at h
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ih h.2.2.2.2⟩
theorem lgT_sound {M : ℕ} {T : List Lg} (h : lgT M T = true) : (∀ t ∈ T, t.tp < W ^ M ∧ t.tm < W ^ M) ∧
    ∀ j < M, ∀ t ∈ T, dg W t.tp j ≤ 33554432 ∧ dg W t.tm j ≤ 33554432 := by
  unfold lgT at h
  have h := List.all_eq_true.mp h
  refine ⟨fun t ht => ?_, fun j hj t ht => ?_⟩
  · have := h t ht
    simp only [band_iff, blt_iff] at this
    exact this.1
  · have := h t ht
    simp only [band_iff] at this
    have := allN_iff.mp this.2 j hj
    simp only [band_iff, ble_iff, lw_eq] at this
    exact this
theorem lgP_of {L : List Nd} {R : List Row} {T : List Lg} (n : L.length = 50) (h : lgT 100 T = true) (v : ∀ a < 50, valK (nlK a) T (rwD R a).P = true)
    (c : ∀ i < 49, curK (50 + nlK i) T (rwD R i).Q = true) : LgP L.length R T := by
  obtain ⟨h1, h2⟩ := lgT_sound h
  exact ⟨h1, fun a ha => valK_sound (v a (by omega)), fun i hi => curK_sound (c i (by omega)), h2⟩

theorem knT_sound {s : ℕ} {H : List ℕ} (h : knT s H = true) : KnotsP s H := by
  unfold knT at h
  rw [band_iff] at h
  refine ⟨fun x hx => ?_, fun a ha => ?_⟩
  · have := blt_iff.mp (List.all_eq_true.mp h.1 x hx)
    have e : B ^ 50 = 2 ^ 1600 := by rw [show B = 2 ^ 32 by norm_num, ← pow_mul]
    rw [e]; exact this
  · have := beq_iff.mp (allN_iff.mp h.2 a ha)
    rw [← this]
    clear this h
    induction H with
    | nil => rfl
    | cons x H ih => rw [List.map_cons, List.sum_cons, ih, ← ln_dg]; rfl

theorem rtP_of {R : List Row} {hats HU : List ℕ} {t : Rt} (h : rtT R t = true) (g : huT hats HU = true) : RtP 50 R hats t HU := by
  have h := allN_iff.mp h
  unfold huT at g
  rw [band_iff] at g
  have g1 := beq_iff.mp g.1
  have g2 := allN_iff.mp g.2
  have H : ∀ a < 50, _ := fun a ha => by
    have := h a ha
    simp only [band_iff, beq_iff] at this
    exact this
  have G : ∀ k < hats.length, sl HU k < 2 ^ 3200 ∧ ∀ a < 50, lw (sl HU k) a = 1024 * ln (sl hats k) a ∧ lw (sl HU k) a ≤ 1048576 := fun k hk => by
    have := g2 k hk
    simp only [band_iff] at this
    refine ⟨blt_iff.mp this.1, fun a ha => ?_⟩
    have := allN_iff.mp this.2 a ha
    simp only [band_iff, beq_iff, ble_iff] at this
    exact this
  refine ⟨fun a ha => (H a ha).1, fun a ha => (H a ha).2.1, fun a ha => (H a ha).2.2.1, fun a ha => (H a ha).2.2.2, g1, fun q hq => ?_, fun k hk a ha => ?_, fun k hk a ha => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
    have := (G k (by omega)).1
    unfold sl at this
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] at this
    have e : W ^ 50 = 2 ^ 3200 := by rw [show W = 2 ^ 64 by norm_num, ← pow_mul]
    rw [e]; exact this
  · rw [← lw_eq]; exact ((G k hk).2 a ha).1
  · rw [← lw_eq]; exact ((G k hk).2 a ha).2

/-! ### The grid for the pairs that are no edges -/
/-- the node `a` -/
def pn (G : List Gn) (a : ℕ) : ℝ := 1 - ((gnD G a).r : ℝ) / 16384

theorem pn_neg {r : ℕ} (h : 16384 ≤ r) : 1 - (r : ℝ) / 16384 = -(((r - 16384 : ℕ) : ℝ) / 16384) := by rw [Nat.cast_sub h]; push_cast; ring
theorem pn_pos {r : ℕ} (h : r ≤ 16384) : 1 - (r : ℝ) / 16384 = ((16384 - r : ℕ) : ℝ) / 16384 := by rw [Nat.cast_sub h]; push_cast; ring

theorem invR_sound {r I : ℕ} (h0 : 1 ≤ r) (h : invR r I = true) : (I : ℝ) / 2 ^ 50 ≤ (√(2 - 2 * (1 - (r : ℝ) / 16384)))⁻¹ := by
  have h := Nat.le_of_ble_eq_true h
  have p : (0 : ℝ) < r := by exact_mod_cast h0
  have e : 2 - 2 * (1 - (r : ℝ) / 16384) = 2 * r / 16384 := by ring
  rw [e]
  have h' : (I : ℝ) * I * (2 * r) ≤ 20769187434139310514121985316880384 := by exact_mod_cast h
  have s := Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * r / 16384)
  rw [← one_div, div_le_div_iff₀ (by positivity) s, one_mul]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have : (I : ℝ) ^ 2 * (2 * r / 16384) = I * I * (2 * r) / 16384 := by ring
  rw [this, div_le_iff₀ (by norm_num)]
  exact h'.trans (by norm_num)
theorem invS_sound {r r' C : ℕ} (h1 : 1 ≤ r') (hr : r' < r) (h : invS r r' C = true) :
    ∃ c : ℝ, c * (((1 - (r' : ℝ) / 16384) - (1 - (r : ℝ) / 16384)) ^ 2 / 8) ≤ C / 2 ^ 50 ∧
      Curved (fun t => (√(2 - 2 * t))⁻¹) (1 - (r : ℝ) / 16384) (1 - (r' : ℝ) / 16384) c := by
  simp only [invS, band_iff] at h
  obtain ⟨h0, h⟩ := h
  have h := Nat.le_of_ble_eq_true h
  have h0 : (0 : ℝ) < C := by exact_mod_cast Nat.le_of_ble_eq_true h0
  have p : (0 : ℝ) < r' := by exact_mod_cast h1
  have pr : (r' : ℝ) < r := by exact_mod_cast hr
  have d : ((Nat.sub r r' : ℕ) : ℝ) = r - r' := Nat.cast_sub hr.le
  have dp : (0 : ℝ) < (Nat.sub r r' : ℕ) := by rw [d]; linarith
  have w' : (1 - (r' : ℝ) / 16384) - (1 - (r : ℝ) / 16384) = (Nat.sub r r' : ℕ) / 16384 := by rw [d]; ring
  generalize Nat.sub r r' = w at *
  have h' : (3 * (w * w) * 140737488355328 : ℝ) * (3 * (w * w) * 140737488355328) * 16384 ≤ C * C * (2 * r' * (2 * r') * (2 * r' * (2 * r')) * (2 * r')) := by
    exact_mod_cast h
  have lt : 1 - (r : ℝ) / 16384 < 1 - (r' : ℝ) / 16384 := by have := div_lt_div_of_pos_right pr (by norm_num : (0 : ℝ) < 16384); linarith
  refine ⟨3 / (3 * ((w / 16384 : ℝ) ^ 2 / 8) * 2 ^ 50 / C), ?_, inv_curved lt (by have : 0 < (r' : ℝ) / 16384 := by positivity
                                                                                  linarith) (by positivity) ?_⟩
  · rw [w']; refine le_of_eq ?_; field_simp
  · rw [show 2 - 2 * (1 - (r' : ℝ) / 16384) = 2 * r' / 16384 by ring, div_pow, div_le_iff₀ (by positivity)]
    have : (3 * ((w / 16384 : ℝ) ^ 2 / 8) * 2 ^ 50) ^ 2 = (3 * (w * w) * 140737488355328) * (3 * (w * w) * 140737488355328) * 16384 / 16384 ^ 5 := by
      ring
    rw [this, div_le_iff₀ (by positivity)]
    refine h'.trans (le_of_eq ?_); field_simp

theorem ouP_of {D n : ℕ} {G : List Gn} {T : List Lg} {c : Ou} (n0 : 0 < n) (lT : T.length = D) (hO : c.O * 18446744073709551615 + 1 = W ^ (n + 1))
    (hH : c.H = 9223372036854775808 * c.O) (hP : c.P = W ^ (n + 1)) (hb : c.bas < W ^ (n + 1)) (hl : c.lc < W ^ (n + 1)) (lg : lgT (n + 1 + (n + 1)) T = true)
    (lc : lcT n c.lc = true) (h : ∀ a ≤ n, onT D G T c.bas a = true) (g : ∀ i < n, oiT D n G T c.lc i = true) :
    OuP leg n (2 * D) (pn G) T (fun a => (gnD G a).P) (fun a => (gnD G a).Q) (fun a => (gnD G a).I) (fun a => (gnD G a).C) (fun a => (gnD G a).l) (fun a => (gnD G a).l') c := by
  have O := ones_of (b := W) (n := n + 1) hO (by norm_num)
  obtain ⟨g1, g2⟩ := lgT_sound lg
  have H : ∀ a ≤ n, (gnD G a).r ≤ 32768 ∧ invR (gnD G a).r (gnD G a).I = true ∧ (gnD G a).P.length = 2 * D ∧
      cond (Nat.ble 16384 (gnD G a).r) (valsN ((gnD G a).r - 16384) D (gnD G a).P) (valsT (16384 - (gnD G a).r) D (gnD G a).P) = true ∧ valK a T (gnD G a).P = true ∧
      lw c.bas a + (gnD G a).l ≤ 9223372036854775808 + (gnD G a).I ∧ 9223372036854775808 ≤ lw c.bas a ∧ lw c.bas a < 13835058055282163712 := fun a ha => by
    have := h a ha
    unfold onT at this
    simp only [band_iff, beq_iff, ble_iff, blt_iff, frc_eq] at this
    exact this
  have I : ∀ i < n, (gnD G (i + 1)).r < (gnD G i).r ∧ 1 ≤ (gnD G (i + 1)).r ∧ invS (gnD G i).r (gnD G (i + 1)).r (gnD G i).C = true ∧ (gnD G i).Q.length = 2 * D ∧
      cond (Nat.ble 16384 (gnD G (i + 1)).r) (cursN ((gnD G (i + 1)).r - 16384) ((gnD G i).r - 16384) D (gnD G i).Q)
        (Bool.and (Nat.ble (gnD G i).r 16384) (cursT (16384 - (gnD G i).r) (16384 - (gnD G (i + 1)).r) D (gnD G i).Q)) = true ∧ curK (n + 1 + i) T (gnD G i).Q = true ∧
      lw c.lc i + (gnD G i).C ≤ 9223372036854775808 + (gnD G i).l' ∧ (gnD G i).l' ≤ (gnD G i).l ∧ (gnD G i).l' ≤ (gnD G (i + 1)).l := fun i hi => by
    have := g i hi
    unfold oiT at this
    simp only [band_iff, beq_iff, ble_iff, blt_iff] at this
    exact this
  have r1 : ∀ a ≤ n, 1 ≤ (gnD G a).r := fun a ha => by
    rcases ha.lt_or_eq with l | rfl
    · have := I a l; omega
    · have := I (a - 1) (by omega); rw [show a - 1 + 1 = a by omega] at this; exact this.2.1
  have L := allN_iff.mp lc
  refine ⟨fun i hi => ?_, by rw [lT], fun a ha => (H a ha).2.2.1.ge, fun i hi => (I i hi).2.2.2.1.ge, fun a ha l hl => ?_, fun i hi l hl => ?_, fun a ha => ?_, fun i hi => ?_, O,
    by rw [hH]; exact scaled O, hP, hb, hl, g1, g2, fun a ha => ?_, fun i hi => ?_, fun i hi => (I i hi).2.2.2.2.2.2.2, fun a ha => ?_, fun a ha => ?_, fun a ha => valK_sound (H a ha).2.2.2.2.1,
    fun i hi => curK_sound (I i hi).2.2.2.2.2.1⟩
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
  · have := (H a ha).2.2.2.2.2.1
    rw [← lw_eq]; omega
  · have := (I i hi).2.2.2.2.2.2.1
    rw [← lw_eq]; exact this
  · have := (H a (by omega)).2.2.2.2.2.2
    rw [← lw_eq]; exact this
  · have := L a ha
    rw [frc_eq, band_iff, ble_iff, blt_iff] at this
    rw [← lw_eq]; exact this
end N19.Hull
