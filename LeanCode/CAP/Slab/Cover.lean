module

public import CAP.Slab.CoverKernel
public import CAP.Slab.Sound
public import CAP.Slab.Align

/-!
# The covering of a ball by slabs

* `cover_sound`: a configuration in a part of a ball has inner products close to those of the centre of the slab,
* `near_disp`: after an orthogonal map its displacement from the centre is small,
* `range_sound`: the range of the soft coordinate,
* `inner_sound`: the energy of a critical configuration in this part is larger than the number of the slab.
-/

@[expose] public section

namespace CAP.Slab
open Finset
open scoped RealInnerProductSpace
variable {n : ℕ}

/-! ### Orthogonal maps -/
theorem en_map (Q : V ≃ₗᵢ[ℝ] V) (Y : Fin n → V) : en (fun i => Q (Y i)) = en Y := by unfold en; simp only [← map_sub, Q.norm_map]
theorem stat_map (Q : V ≃ₗᵢ[ℝ] V) {Y : Fin n → V} (h : Stat Y) : Stat fun i => Q (Y i) := fun i => by
  have := congrArg Q (h i)
  rw [map_sum, map_zero] at this
  rw [← this]
  exact sum_congr rfl fun j _ => by rw [← map_sub, Q.norm_map, Q.inner_map_map, map_smul, map_sub, map_smul]

/-! ### The inequality of a part -/
theorem cover_real {y v w : Fin n → Fin n → ℝ} {ρ κ m : ℝ} (hκ : 0 < κ) (h : ∑ i, ∑ j, y i j ^ 2 ≤ ρ) (hm : -∑ i, ∑ j, w i j * y i j ≤ m) :
    ∑ i, ∑ j, (y i j - v i j) ^ 2 ≤ (1 + κ) * ρ + m + (∑ i, ∑ j, (2 * v i j - w i j) ^ 2) / (4 * κ) + ∑ i, ∑ j, v i j ^ 2 := by
  have p : ∀ i j, (y i j - v i j) ^ 2 ≤ (1 + κ) * y i j ^ 2 - w i j * y i j + (2 * v i j - w i j) ^ 2 / (4 * κ) + v i j ^ 2 := fun i j => by
    have e : (1 + κ) * y i j ^ 2 - w i j * y i j + (2 * v i j - w i j) ^ 2 / (4 * κ) + v i j ^ 2 - (y i j - v i j) ^ 2 = (2 * κ * y i j + (2 * v i j - w i j)) ^ 2 / (4 * κ) := by
      field_simp; ring
    have : 0 ≤ (2 * κ * y i j + (2 * v i j - w i j)) ^ 2 / (4 * κ) := by positivity
    linarith
  have S := sum_le_sum fun i (_ : i ∈ univ) => sum_le_sum fun j (_ : j ∈ univ) => p i j
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_div] at S
  have : (1 + κ) * ∑ i, ∑ j, y i j ^ 2 ≤ (1 + κ) * ρ := mul_le_mul_of_nonneg_left h (by linarith)
  linarith

end CAP.Slab

namespace CAP.Slab.K
open Finset CAP
open scoped RealInnerProductSpace
variable {D : Dat}

theorem ps_iff {x : ℤ} : ps x = true ↔ 0 ≤ x := by cases x with
  | ofNat m => exact ⟨fun _ => Int.natCast_nonneg m, fun _ => rfl⟩
  | negSucc m => exact ⟨fun h => absurd (show false = true from h) Bool.false_ne_true, fun h => ((Int.negSucc_not_nonneg m).mp h).elim⟩
theorem cast_nn {x : ℤ} (h : 0 ≤ x) : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast h
theorem ss_eq (n : ℕ) (f : ℕ → ℕ → ℤ) : ss n f = ∑ i ∈ range n, ∑ j ∈ range n, f i j := by unfold ss; simp only [si_eq]
/-- a sum over the points as a sum over `Fin n` -/
theorem ss_real (n : ℕ) (f : ℕ → ℕ → ℤ) : (ss n f : ℝ) = ∑ i : Fin n, ∑ j : Fin n, (f i j : ℝ) := by
  rw [ss_eq]; push_cast; rw [sum_range]; exact sum_congr rfl fun i _ => sum_range _
theorem gr_real (i j : ℕ) : (gr D i j : ℝ) = 2 ^ 40 * ip (cR D i) (cR D j) := by
  unfold gr ip cR; rw [i3_eq, im_eq, im_eq, im_eq]; push_cast; ring

/-- the linear function of the products -/
noncomputable def lf (D : Dat) (Y : Fin D.n → V) : ℝ := ∑ i : Fin D.n, ∑ j : Fin D.n, (wt D i j : ℝ) / 2 ^ 12 * ⟪Y i, Y j⟫
/-- the ball of the table `T` -/
def Ball (D : Dat) (T RB : ℕ) (Y : Fin D.n → V) : Prop := ∑ i : Fin D.n, ∑ j : Fin D.n, (⟪Y i, Y j⟫ - (tb D.n T i j : ℝ) / 2 ^ 20) ^ 2 ≤ (RB : ℝ) / 2 ^ 40

theorem lf_map (Q : V ≃ₗᵢ[ℝ] V) (Y : Fin D.n → V) : lf D (fun i => Q (Y i)) = lf D Y := by unfold lf; simp only [Q.inner_map_map]

theorem lf_ball (T : ℕ) (Y : Fin D.n → V) : ∑ i : Fin D.n, ∑ j : Fin D.n, (wt D i j : ℝ) / 2 ^ 12 * (⟪Y i, Y j⟫ - (tb D.n T i j : ℝ) / 2 ^ 20) = lf D Y - (zT D T : ℝ) / 2 ^ 32 := by
  unfold lf zT
  rw [ss_real, sum_div, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_div, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [im_eq]; push_cast; ring

/-- **The products in a part of a ball.** -/
theorem cover_sound {F T RB : ℕ} {c : Cv} (h : cvK D F T RB c = true) {Y : Fin D.n → V} (hb : Ball D T RB Y) (hl : (c.lo : ℝ) / 2 ^ 32 ≤ lf D Y) (hh : lf D Y ≤ (c.hi : ℝ) / 2 ^ 32) :
    ∑ i, ∑ j, (⟪Y i, Y j⟫ - ip (cR D i) (cR D j)) ^ 2 ≤ (gm D F : ℝ) / 2 ^ 80 := by
  unfold cvK at h
  obtain ⟨h1, h2⟩ := and_iff.mp h
  have k1 : 1 ≤ c.k := ble_iff.mp h1
  have k0 : (0 : ℝ) < c.k := by exact_mod_cast k1
  have h2 := ps_iff.mp h2
  set X : ℤ := cond c.sg (is (zT D T) c.lo) (is c.hi (zT D T)) with hX
  set M : ℤ := cond c.sg (of c.M) (nn c.M) with hM
  simp only [is_eq, ia_eq, im_eq, of_eq, nmul, nadd, sh_eq] at h2
  set Zs : ℤ := ss D.n fun i j => (2 * vv D T i j - M * wt D i j) * (2 * vv D T i j - M * wt D i j) with hZs
  set Vs : ℤ := ss D.n fun i j => vv D T i j * vv D T i j with hVs
  have vr : ∀ i j, (vv D T i j : ℝ) / 2 ^ 40 = ip (cR D i) (cR D j) - (tb D.n T i j : ℝ) / 2 ^ 20 := fun i j => by
    unfold vv; rw [is_eq, im_eq]; push_cast; rw [gr_real, show ((of 1048576 : ℤ) : ℝ) = 1048576 by norm_num [of]]; ring
  -- the multiplier
  have m1 : -∑ i : Fin D.n, ∑ j : Fin D.n, ((M : ℝ) * wt D i j / 2 ^ 40) * (⟪Y i, Y j⟫ - (tb D.n T i j : ℝ) / 2 ^ 20) ≤ (c.M : ℝ) * X / 2 ^ 60 := by
    have e : ∑ i : Fin D.n, ∑ j : Fin D.n, ((M : ℝ) * wt D i j / 2 ^ 40) * (⟪Y i, Y j⟫ - (tb D.n T i j : ℝ) / 2 ^ 20) = M / 2 ^ 28 * (lf D Y - (zT D T : ℝ) / 2 ^ 32) := by
      rw [← lf_ball, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [e]
    have M0 : (0 : ℝ) ≤ c.M := Nat.cast_nonneg _
    rcases hs : c.sg with _ | _
    · have a : (M : ℝ) = -c.M := by rw [hM, hs]; show ((nn c.M : ℤ) : ℝ) = _; rw [nn_eq]; push_cast; ring
      have b : (X : ℝ) = c.hi - zT D T := by rw [hX, hs]; show ((is c.hi (zT D T) : ℤ) : ℝ) = _; rw [is_eq]; push_cast; ring
      rw [a, b]
      have := mul_le_mul_of_nonneg_left hh M0
      calc _ = (c.M * lf D Y - c.M * (zT D T : ℝ) / 2 ^ 32) / 2 ^ 28 := by ring
        _ ≤ (c.M * ((c.hi : ℝ) / 2 ^ 32) - c.M * (zT D T : ℝ) / 2 ^ 32) / 2 ^ 28 := div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring
    · have a : (M : ℝ) = c.M := by rw [hM, hs]; show ((of c.M : ℤ) : ℝ) = _; rw [of_eq]; push_cast; ring
      have b : (X : ℝ) = zT D T - c.lo := by rw [hX, hs]; show ((is (zT D T) c.lo : ℤ) : ℝ) = _; rw [is_eq]; push_cast; ring
      rw [a, b]
      have := mul_le_mul_of_nonneg_left hl M0
      calc _ = (c.M * (zT D T : ℝ) / 2 ^ 32 - c.M * lf D Y) / 2 ^ 28 := by ring
        _ ≤ (c.M * (zT D T : ℝ) / 2 ^ 32 - c.M * ((c.lo : ℝ) / 2 ^ 32)) / 2 ^ 28 := div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring
  have key := cover_real (κ := c.k / 2 ^ c.q) (v := fun i j : Fin D.n => (vv D T i j : ℝ) / 2 ^ 40) (by positivity) hb m1
  have e0 : ∀ i j : Fin D.n, ⟪Y i, Y j⟫ - (tb D.n T i j : ℝ) / 2 ^ 20 - (vv D T i j : ℝ) / 2 ^ 40 = ⟪Y i, Y j⟫ - ip (cR D i) (cR D j) := fun i j => by rw [vr]; ring
  simp only [e0] at key
  refine key.trans ?_
  have z1 : ∑ i : Fin D.n, ∑ j : Fin D.n, (2 * ((vv D T i j : ℝ) / 2 ^ 40) - (M : ℝ) * wt D i j / 2 ^ 40) ^ 2 = (Zs : ℝ) / 2 ^ 80 := by
    rw [hZs, ss_real, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_div]; exact sum_congr rfl fun j _ => by push_cast; ring
  have z2 : ∑ i : Fin D.n, ∑ j : Fin D.n, ((vv D T i j : ℝ) / 2 ^ 40) ^ 2 = (Vs : ℝ) / 2 ^ 80 := by
    rw [hVs, ss_real, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_div]; exact sum_congr rfl fun j _ => by push_cast; ring
  rw [z1, z2]
  have q0 : (0 : ℝ) < 2 ^ c.q := by positivity
  have h3 : (4 * c.k * (2 ^ c.q + c.k) * (RB * 2 ^ 40) + 4 * c.k * 2 ^ c.q * (c.M * 1048576) * X + (2 ^ (2 * c.q) * Zs + 4 * c.k * 2 ^ c.q * Vs) : ℝ) ≤ 4 * c.k * 2 ^ c.q * gm D F := by
    have := cast_nn h2
    push_cast at this
    have p : ∀ a b : ℕ, Nat.pow a b = a ^ b := fun _ _ => rfl
    simp only [p] at this
    push_cast at this
    linarith
  have p2 : (2 : ℝ) ^ (2 * c.q) = 2 ^ c.q * 2 ^ c.q := by rw [two_mul, pow_add]
  rw [p2] at h3
  have cc : 0 < 4 * (c.k : ℝ) * 2 ^ c.q * 2 ^ 80 := by positivity
  refine le_of_mul_le_mul_left ?_ cc
  have e1 : 4 * (c.k : ℝ) * 2 ^ c.q * 2 ^ 80 * ((1 + c.k / 2 ^ c.q) * (RB / 2 ^ 40) + c.M * X / 2 ^ 60 + Zs / 2 ^ 80 / (4 * (c.k / 2 ^ c.q)) + Vs / 2 ^ 80) =
      4 * c.k * (2 ^ c.q + c.k) * (RB * 2 ^ 40) + 4 * c.k * 2 ^ c.q * (c.M * 1048576) * X + (2 ^ c.q * 2 ^ c.q * Zs + 4 * c.k * 2 ^ c.q * Vs) := by
    field_simp; ring
  have e2 : 4 * (c.k : ℝ) * 2 ^ c.q * 2 ^ 80 * ((gm D F : ℝ) / 2 ^ 80) = 4 * c.k * 2 ^ c.q * gm D F := by field_simp
  rw [e1, e2]; exact h3

/-! ### The frame constant -/
theorem frame_sound {F : ℕ} (h : frK D F = true) (v : ℕ → ℝ) : (F : ℝ) / 2 ^ 40 * ip v v ≤ ∑ i ∈ range D.n, ip (cR D i) v ^ 2 := by
  have h : and (ps (is (is (sm D 0 0) (of F)) (of 1))) (and (ps (is (is (im (is (sm D 0 0) (of F)) (is (sm D 1 1) (of F))) (im (sm D 0 1) (sm D 0 1))) (of 1)))
      (ps (is (im (is (im (is (sm D 0 0) (of F)) (is (sm D 1 1) (of F))) (im (sm D 0 1) (sm D 0 1))) (is (im (is (sm D 0 0) (of F)) (is (sm D 2 2) (of F))) (im (sm D 0 2) (sm D 0 2))))
        (im (is (im (is (sm D 0 0) (of F)) (sm D 1 2)) (im (sm D 0 1) (sm D 0 2))) (is (im (is (sm D 0 0) (of F)) (sm D 1 2)) (im (sm D 0 1) (sm D 0 2))))))) = true := h
  simp only [and_iff, ps_iff, is_eq, im_eq, of_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have S : ∀ a b, (sm D a b : ℝ) = 2 ^ 40 * ∑ i ∈ range D.n, cR D i a * cR D i b := fun a b => by
    unfold sm; rw [si_eq]; push_cast; rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [im_eq]; unfold cR; push_cast; ring
  have e : 2 ^ 40 * ∑ i ∈ range D.n, ip (cR D i) v ^ 2 = (sm D 0 0 : ℝ) * v 0 ^ 2 + sm D 1 1 * v 1 ^ 2 + sm D 2 2 * v 2 ^ 2 + 2 * sm D 0 1 * (v 0 * v 1) + 2 * sm D 0 2 * (v 0 * v 2) + 2 * sm D 1 2 * (v 1 * v 2) := by
    simp only [S, mul_sum, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold ip; ring
  have r1 : (1 : ℝ) ≤ sm D 0 0 - F := by have := cast_nn h1
                                         push_cast at this; linarith
  have r2 : (1 : ℝ) ≤ (sm D 0 0 - F) * (sm D 1 1 - F) - sm D 0 1 * sm D 0 1 := by
    have := cast_nn h2
    push_cast at this; linarith
  have r3 : (0 : ℝ) ≤ ((sm D 0 0 - F) * (sm D 1 1 - F) - sm D 0 1 * sm D 0 1) * ((sm D 0 0 - F) * (sm D 2 2 - F) - sm D 0 2 * sm D 0 2) -
      ((sm D 0 0 - F) * sm D 1 2 - sm D 0 1 * sm D 0 2) * ((sm D 0 0 - F) * sm D 1 2 - sm D 0 1 * sm D 0 2) := by
    have := cast_nn h3
    push_cast at this; linarith
  suffices H : 0 ≤ 2 ^ 40 * ∑ i ∈ range D.n, ip (cR D i) v ^ 2 - F * ip v v by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
  rw [e]
  unfold ip
  generalize (sm D 0 0 : ℝ) = a at *
  generalize (sm D 1 1 : ℝ) = b at *
  generalize (sm D 2 2 : ℝ) = c at *
  generalize (sm D 0 1 : ℝ) = d at *
  generalize (sm D 0 2 : ℝ) = g at *
  generalize (sm D 1 2 : ℝ) = k at *
  have pos : 0 < (a - F) * ((a - F) * (b - F) - d * d) := mul_pos (by linarith) (by linarith)
  refine nonneg_of_mul_nonneg_right ?_ pos
  have id : (a - F) * ((a - F) * (b - F) - d * d) * (a * v 0 ^ 2 + b * v 1 ^ 2 + c * v 2 ^ 2 + 2 * d * (v 0 * v 1) + 2 * g * (v 0 * v 2) + 2 * k * (v 1 * v 2) - F * (v 0 * v 0 + v 1 * v 1 + v 2 * v 2)) =
      ((a - F) * (b - F) - d * d) * ((a - F) * v 0 + d * v 1 + g * v 2) ^ 2 + (((a - F) * (b - F) - d * d) * v 1 + ((a - F) * k - d * g) * v 2) ^ 2 +
        (((a - F) * (b - F) - d * d) * ((a - F) * (c - F) - g * g) - ((a - F) * k - d * g) * ((a - F) * k - d * g)) * v 2 ^ 2 := by ring
  rw [id]
  have q1 : 0 ≤ ((a - F) * (b - F) - d * d) * ((a - F) * v 0 + d * v 1 + g * v 2) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have q2 := mul_nonneg r3 (sq_nonneg (v 2))
  have q3 := sq_nonneg (((a - F) * (b - F) - d * d) * v 1 + ((a - F) * k - d * g) * v 2)
  linarith

/-- **The displacement in a part of a ball**, after an orthogonal map. -/
theorem near_disp {F T RB : ℕ} {c : Cv} (hf : frK D F = true) (hr : raK D F = true) (h : cvK D F T RB c = true) {Y : Fin D.n → V} (hb : Ball D T RB Y) (hl : (c.lo : ℝ) / 2 ^ 32 ≤ lf D Y)
    (hh : lf D Y ≤ (c.hi : ℝ) / 2 ^ 32) : ∃ (Q : V ≃ₗᵢ[ℝ] V) (d : ℕ → ℕ → ℝ), Disp (fun i => Q (Y i)) (cR D) d ∧ ga D.n (cR D) d 0 1 = 0 ∧ ga D.n (cR D) d 1 2 = 0 ∧ ga D.n (cR D) d 2 0 = 0 ∧
      dt D.n d d ≤ D.R2 / 2 ^ 40 := by
  have C := cover_sound h hb hl hh
  unfold raK at hr
  obtain ⟨r1, r2⟩ := and_iff.mp hr
  have r1 : D.R2 ≤ 2 * F := ble_iff.mp r1
  have r2 := ps_iff.mp r2
  simp only [is_eq, im_eq, of_eq] at r2
  have g : (gm D F : ℝ) = 2 * (F * D.R2) - D.R2 * D.R2 := by unfold gm; rw [is_eq, of_eq, of_eq]; simp only [nmul]; push_cast; ring
  have s : ((Nat.sub (Nat.mul 2 F) D.R2 : ℕ) : ℝ) = 2 * F - D.R2 := by show ((2 * F - D.R2 : ℕ) : ℝ) = _; rw [Nat.cast_sub r1]; push_cast; ring
  have r2' : (6 : ℝ) * gm D F + 1 ≤ (2 * F - D.R2) ^ 2 := by
    have := cast_nn r2
    push_cast at this
    rw [show ((Nat.pow (Nat.sub (Nat.mul 2 F) D.R2) 2 : ℕ) : ℝ) = ((Nat.sub (Nat.mul 2 F) D.R2 : ℕ) : ℝ) ^ 2 from Nat.cast_pow _ _, s] at this
    linarith
  have r1' : (D.R2 : ℝ) ≤ 2 * F := by exact_mod_cast r1
  refine Align.align (f := F / 2 ^ 40) (G := gm D F / 2 ^ 81) (R2 := D.R2 / 2 ^ 40) (frame_sound hf) (C.trans (le_of_eq (by ring))) ?_ ?_ ?_
  · rw [show (2 * ((F : ℝ) / 2 ^ 40) - D.R2 / 2 ^ 40) ^ 2 = (2 * F - D.R2) ^ 2 / 2 ^ 80 by ring, show 12 * ((gm D F : ℝ) / 2 ^ 81) = 6 * gm D F / 2 ^ 80 by ring]
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  · rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right r1' (by positivity)
  · rw [g]; exact le_of_eq (by ring)

/-! ### The soft coordinate -/
/-- the quadratic part of the linear function -/
theorem wn_sound {PV WN : ℕ} (h : wnK D PV WN = true) (d : ℕ → ℕ → ℝ) : |∑ i ∈ range D.n, ∑ j ∈ range D.n, (wt D i j : ℝ) / 2 ^ 12 * ip (d i) (d j)| ≤ WN / 2 ^ 12 * dt D.n d d := by
  let p : ℕ → ℝ := fun i => (slot 16 PV i : ℝ) + 1
  have p0 : ∀ i, 0 < p i := fun i => by show (0 : ℝ) < (slot 16 PV i : ℝ) + 1; positivity
  have row : ∀ i < D.n, ∑ j ∈ range D.n, |(wt D i j : ℝ)| * p j ≤ WN * p i := fun i hi => by
    have a := ble_iff.mp (al_iff.mp h i hi)
    rw [sn_eq] at a
    have a' := (Nat.cast_le (α := ℝ)).mpr a
    simp only [nmul] at a'
    push_cast at a'
    refine le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) a'
    rw [ab_eq, Nat.cast_natAbs, Int.cast_abs]
  have term : ∀ i j, |(wt D i j : ℝ) / 2 ^ 12 * ip (d i) (d j)| ≤ |(wt D i j : ℝ)| / 2 ^ 12 * ((p j / p i * ip (d i) (d i) + p i / p j * ip (d j) (d j)) / 2) := fun i j => by
    rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 12)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have ips : ∀ v : ℕ → ℝ, 0 ≤ ip v v := fun v => by unfold ip; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have cs : ip (d i) (d j) ^ 2 ≤ ip (d i) (d i) * ip (d j) (d j) := by
      unfold ip; nlinarith [sq_nonneg (d i 0 * d j 1 - d i 1 * d j 0), sq_nonneg (d i 0 * d j 2 - d i 2 * d j 0), sq_nonneg (d i 1 * d j 2 - d i 2 * d j 1)]
    have hx := p0 i; have hy := p0 j
    have u0 : 0 ≤ p j / p i * ip (d i) (d i) := mul_nonneg (by positivity) (ips _)
    have w0 : 0 ≤ p i / p j * ip (d j) (d j) := mul_nonneg (by positivity) (ips _)
    have uw : p j / p i * ip (d i) (d i) * (p i / p j * ip (d j) (d j)) = ip (d i) (d i) * ip (d j) (d j) := by field_simp
    refine abs_le_of_sq_le_sq ?_ (by linarith)
    rw [← uw] at cs
    nlinarith [sq_nonneg (p j / p i * ip (d i) (d i) - p i / p j * ip (d j) (d j))]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => abs_sum_le_sum_abs _ _).trans ?_)
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => term i j).trans ?_
  have A : ∑ i ∈ range D.n, ∑ j ∈ range D.n, |(wt D i j : ℝ)| / 2 ^ 12 * (p j / p i * ip (d i) (d i)) ≤ WN / 2 ^ 12 * dt D.n d d := by
    rw [dt_ip, mul_sum]
    refine sum_le_sum fun i hi => ?_
    have ips : 0 ≤ ip (d i) (d i) := by unfold ip; nlinarith [sq_nonneg (d i 0), sq_nonneg (d i 1), sq_nonneg (d i 2)]
    have hx := p0 i
    calc _ = (∑ j ∈ range D.n, |(wt D i j : ℝ)| * p j) / p i * (ip (d i) (d i) / 2 ^ 12) := by rw [sum_div, sum_mul]; exact sum_congr rfl fun j _ => by ring
      _ ≤ WN * (ip (d i) (d i) / 2 ^ 12) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_iff₀ hx]; exact row i (mem_range.mp hi)
      _ = _ := by ring
  have B : ∑ i ∈ range D.n, ∑ j ∈ range D.n, |(wt D i j : ℝ)| / 2 ^ 12 * (p i / p j * ip (d j) (d j)) ≤ WN / 2 ^ 12 * dt D.n d d := by
    rw [sum_comm]
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)) A
    rw [wt_comm]
  calc _ = (∑ i ∈ range D.n, ∑ j ∈ range D.n, |(wt D i j : ℝ)| / 2 ^ 12 * (p j / p i * ip (d i) (d i)) + ∑ i ∈ range D.n, ∑ j ∈ range D.n, |(wt D i j : ℝ)| / 2 ^ 12 * (p i / p j * ip (d j) (d j))) / 2 := by
        rw [← sum_add_distrib, sum_div]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_add_distrib, sum_div]
        exact sum_congr rfl fun j _ => by ring
    _ ≤ _ := by linarith

/-- the linear function at a displaced configuration -/
theorem lf_disp {Y : Fin D.n → V} {d : ℕ → ℕ → ℝ} (H : Disp Y (cR D) d) :
    lf D Y = (zC D : ℝ) / 2 ^ 52 + dt D.n (lR D) d / 2 ^ 31 + ∑ i ∈ range D.n, ∑ j ∈ range D.n, (wt D i j : ℝ) / 2 ^ 12 * ip (d i) (d j) := by
  have e : ∀ i j : Fin D.n, ⟪Y i, Y j⟫ = ip (cR D i) (cR D j) + ip (d i) (cR D j) + ip (d j) (cR D i) + ip (d i) (d j) := fun i j => by
    rw [in3, H.eq, H.eq, H.eq, H.eq, H.eq, H.eq]; unfold ip; simp only [Fin.val_zero, Fin.val_one, Fin.val_two]; ring
  have L : ∑ i ∈ range D.n, ∑ j ∈ range D.n, (wt D i j : ℝ) / 2 ^ 12 * ip (d i) (cR D j) = dt D.n (lR D) d / 2 ^ 32 := by
    unfold dt
    rw [sum_div]
    refine sum_congr rfl fun i _ => ?_
    have l : ∀ a, lR D i a = 2 ^ 20 * ∑ j ∈ range D.n, (wt D i j : ℝ) * cR D j a := fun a => by
      unfold lR lv'; rw [si_eq]; push_cast; rw [mul_sum]
      exact sum_congr rfl fun j _ => by rw [im_eq]; unfold cR; push_cast; ring
    simp only [sum_range_succ, sum_range_zero, zero_add, l]
    rw [mul_sum, mul_sum, mul_sum, sum_mul, sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib, sum_div]
    exact sum_congr rfl fun j _ => by unfold ip; ring
  have L' : ∑ i ∈ range D.n, ∑ j ∈ range D.n, (wt D i j : ℝ) / 2 ^ 12 * ip (d j) (cR D i) = dt D.n (lR D) d / 2 ^ 32 := by
    rw [sum_comm, ← L]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [wt_comm]
  have Z : ∑ i ∈ range D.n, ∑ j ∈ range D.n, (wt D i j : ℝ) / 2 ^ 12 * ip (cR D i) (cR D j) = (zC D : ℝ) / 2 ^ 52 := by
    unfold zC; rw [ss_eq]; push_cast; rw [sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_div]; exact sum_congr rfl fun j _ => by rw [im_eq]; push_cast; rw [gr_real]; ring
  have S : lf D Y = ∑ i ∈ range D.n, ∑ j ∈ range D.n, (wt D i j : ℝ) / 2 ^ 12 * (ip (cR D i) (cR D j) + ip (d i) (cR D j) + ip (d j) (cR D i) + ip (d i) (d j)) := by
    unfold lf; rw [sum_range]
    exact sum_congr rfl fun i _ => by rw [sum_range]; exact sum_congr rfl fun j _ => by rw [e]
  rw [S]
  simp only [mul_add, sum_add_distrib]
  rw [Z, L, L']; ring

/-- **The range of the soft coordinate.** -/
theorem range_sound {PV WN : ℕ} {lo hi : ℤ} (hw : wnK D PV WN = true) (h : rgK D WN lo hi = true) {Y : Fin D.n → V} {d : ℕ → ℕ → ℝ} (H : Disp Y (cR D) d) (hd : dt D.n d d ≤ D.R2 / 2 ^ 40)
    (hl : (lo : ℝ) / 2 ^ 32 ≤ lf D Y) (hh : lf D Y ≤ (hi : ℝ) / 2 ^ 32) : |dt D.n (lR D) d| ≤ D.LM / 2 ^ 40 * dt D.n (lR D) (eR D) := by
  obtain ⟨h1, h2⟩ := and_iff.mp h
  have h1 := ps_iff.mp h1
  have h2 := ps_iff.mp h2
  simp only [is_eq, im_eq, ia_eq, of_eq, nmul] at h1 h2
  have h1' := cast_nn h1
  have h2' := cast_nn h2
  push_cast at h1' h2'
  rw [le_eq] at h1' h2'
  have e := lf_disp H
  have w := abs_le.mp ((wn_sound hw d).trans (mul_le_mul_of_nonneg_left hd (by positivity)))
  rw [e] at hl hh
  generalize dt D.n (lR D) (eR D) = E at *
  generalize ∑ i ∈ range D.n, ∑ j ∈ range D.n, (wt D i j : ℝ) / 2 ^ 12 * ip (d i) (d j) = q at *
  obtain ⟨w1, w2⟩ := w
  rw [abs_le]
  constructor
  · have : dt D.n (lR D) d / 2 ^ 31 ≥ (lo : ℝ) / 2 ^ 32 - (zC D : ℝ) / 2 ^ 52 - WN / 2 ^ 12 * (D.R2 / 2 ^ 40) := by linarith
    have a : 2 ^ 31 * ((lo : ℝ) / 2 ^ 32 - (zC D : ℝ) / 2 ^ 52 - WN / 2 ^ 12 * (D.R2 / 2 ^ 40)) ≤ dt D.n (lR D) d := by
      have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 ^ 31)
      calc _ ≤ 2 ^ 31 * (dt D.n (lR D) d / 2 ^ 31) := this
        _ = _ := by ring
    refine le_trans ?_ a
    norm_num at h2' ⊢
    linarith
  · have : dt D.n (lR D) d / 2 ^ 31 ≤ (hi : ℝ) / 2 ^ 32 - (zC D : ℝ) / 2 ^ 52 + WN / 2 ^ 12 * (D.R2 / 2 ^ 40) := by linarith
    have a : dt D.n (lR D) d ≤ 2 ^ 31 * ((hi : ℝ) / 2 ^ 32 - (zC D : ℝ) / 2 ^ 52 + WN / 2 ^ 12 * (D.R2 / 2 ^ 40)) := by
      have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 ^ 31)
      calc _ = 2 ^ 31 * (dt D.n (lR D) d / 2 ^ 31) := by ring
        _ ≤ _ := this
    refine a.trans ?_
    norm_num at h1' ⊢
    linarith

/-- the linear function on the whole ball -/
theorem edge_sound {T RB : ℕ} {lo hi : ℤ} (h : edK D T RB lo hi = true) {Y : Fin D.n → V} (hb : Ball D T RB Y) : (lo : ℝ) / 2 ^ 32 ≤ lf D Y ∧ lf D Y ≤ (hi : ℝ) / 2 ^ 32 := by
  have h : and (and (ps (is (zT D T) lo)) (ps (is hi (zT D T)))) (and (ps (is (im (is (zT D T) lo) (is (zT D T) lo)) (im (ss D.n fun i j => im (wt D i j) (wt D i j)) (of RB))))
    (ps (is (im (is hi (zT D T)) (is hi (zT D T))) (im (ss D.n fun i j => im (wt D i j) (wt D i j)) (of RB))))) = true := h
  simp only [and_iff, ps_iff, is_eq, im_eq, of_eq] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have W : ((ss D.n fun i j => wt D i j * wt D i j : ℤ) : ℝ) = 2 ^ 24 * ∑ i : Fin D.n, ∑ j : Fin D.n, ((wt D i j : ℝ) / 2 ^ 12) ^ 2 := by
    rw [ss_real, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun j _ => by push_cast; ring
  have cs : (lf D Y - (zT D T : ℝ) / 2 ^ 32) ^ 2 ≤ (∑ i : Fin D.n, ∑ j : Fin D.n, ((wt D i j : ℝ) / 2 ^ 12) ^ 2) * (RB / 2 ^ 40) := by
    rw [← lf_ball]
    have a := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin D.n × Fin D.n)) (fun p => (wt D p.1 p.2 : ℝ) / 2 ^ 12) (fun p => ⟪Y p.1, Y p.2⟫ - (tb D.n T p.1 p.2 : ℝ) / 2 ^ 20)
    simp only [Fintype.sum_prod_type] at a
    refine a.trans (mul_le_mul_of_nonneg_left hb (sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _))
  have g : ∀ x : ℤ, 0 ≤ x → 0 ≤ x * x - (ss D.n fun i j => wt D i j * wt D i j) * (RB : ℤ) → |lf D Y - (zT D T : ℝ) / 2 ^ 32| ≤ (x : ℝ) / 2 ^ 32 := fun x x0 hx => by
    have x0' : (0 : ℝ) ≤ x := by exact_mod_cast x0
    refine abs_le_of_sq_le_sq (cs.trans ?_) (by positivity)
    have := cast_nn hx
    push_cast at this
    rw [show ((ss D.n fun i j => wt D i j * wt D i j : ℤ) : ℝ) = _ from W] at this
    rw [div_pow, le_div_iff₀ (by positivity)]
    norm_num at this ⊢; linarith
  have a := abs_le.mp (g _ h1 h3)
  have b := abs_le.mp (g _ h2 h4)
  push_cast at a b
  norm_num at a b ⊢
  constructor <;> linarith [a.1, b.2]

/-! ### The inner slabs -/
/-- **What the tests of a slab give.** -/
def Good (D : Dat) (r0 : ℝ) : Prop := ∀ Y : Fin D.n → V, (∀ i, ‖Y i‖ = 1) → Stat Y → (∀ i j, i ≠ j → r0 ≤ ‖Y i - Y j‖) → ∀ d : ℕ → ℕ → ℝ, Disp Y (cR D) d → dt D.n d d ≤ D.R2 / 2 ^ 40 →
  |dt D.n (lR D) d| ≤ D.LM / 2 ^ 40 * dt D.n (lR D) (eR D) → ga D.n (cR D) d 0 1 = 0 → ga D.n (cR D) d 1 2 = 0 → ga D.n (cR D) d 2 0 = 0 → kdR D * dt D.n d d + D.KC / 2 ^ 50 ≤ 0 → (D.ET : ℝ) / 2 ^ 60 < CAP.Slab.en Y

theorem good_of {T : List LRow} {k0 : ℕ} {r0 : ℝ} {P1 P2 : PSD.Direct.Par} (r1 : 0 < r0) (hT : ∀ q ∈ T, RowOk k0 r0 q) (h1 : prK D T = true) (h2 : ptK D = true) (h3 : ctK D k0 = true)
    (h4 : finP D P1 = true) (h5 : blkK D P2 = true) (h6 : ∀ r s, r ≤ s → s < 3 * D.n + 2 → (slot D.w1 D.M1 ((3 * D.n + 2) * r + s) : ℤ) - 2 ^ D.z1 = mf D r s)
    (h7 : ∀ i j, i < j → j < D.n + 1 → 2 * (rw D i j + rw D j i) ≤ D.Ga * pw D i j) : Good D r0 :=
  fun _ hY sy sep _ H hd hl g1 g2 g3 hk => slab_sound hT h1 h2 h3 h4 h5 h6 h7 hY sy r1 sep H hd hl g1 g2 g3 hk

/-- **The energy in a part of a ball.** -/
theorem inner_sound {r0 : ℝ} (G : Good D r0) {F T RB PV WN : ℕ} {c : Cv} (hi : inK D = true) (hf : frK D F = true) (hr : raK D F = true) (hw : wnK D PV WN = true) (hg : rgK D WN c.lo c.hi = true)
    (h : cvK D F T RB c = true) {Y : Fin D.n → V} (hY : ∀ i, ‖Y i‖ = 1) (sy : Stat Y) (sep : ∀ i j, i ≠ j → r0 ≤ ‖Y i - Y j‖) (hb : Ball D T RB Y) (hl : (c.lo : ℝ) / 2 ^ 32 ≤ lf D Y)
    (hh : lf D Y ≤ (c.hi : ℝ) / 2 ^ 32) : (D.ET : ℝ) / 2 ^ 60 < CAP.Slab.en Y := by
  obtain ⟨Q, d, H, g1, g2, g3, hd⟩ := near_disp hf hr h hb hl hh
  rw [← en_map Q]
  obtain ⟨i1, i2⟩ := and_iff.mp hi
  have i2 := ps_iff.mp i2
  simp only [is_eq, ng_eq, im_eq, of_eq, nmul] at i2
  refine G _ (fun i => (Q.norm_map _).trans (hY i)) (stat_map Q sy) (fun i j e => by rw [← map_sub, Q.norm_map]; exact sep i j e) d H hd
    (range_sound hw hg H hd (by rw [lf_map]; exact hl) (by rw [lf_map]; exact hh)) g1 g2 g3 ?_
  have a : kdR D = D.KD / 2 ^ 20 := by unfold kdR; rw [if_pos i1]
  have b := cast_nn i2
  push_cast at b
  rw [a]
  have := mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ D.KD / 2 ^ 20)
  norm_num at this b ⊢
  linarith

/-! ### Balls that are not divided -/
theorem lf_const (h : dgK D = true) {Y : Fin D.n → V} (hY : ∀ i, ‖Y i‖ = 1) : lf D Y = D.n := by
  have w : ∀ i j : Fin D.n, (wt D i j : ℝ) / 2 ^ 12 = if i = j then 1 else 0 := fun i j => by
    have a := beq_iff.mp (al_iff.mp (al_iff.mp h i i.isLt) j j.isLt)
    rw [cond_beq] at a
    unfold wt
    rw [rd_eq, a]
    by_cases e : i = j
    · rw [if_pos e, if_pos (congrArg _ e)]; norm_num
    · rw [if_neg e, if_neg fun q => e (Fin.ext q)]; norm_num
  unfold lf
  simp only [w, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true, real_inner_self_eq_norm_sq, hY, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- **The energy in a ball that is not divided.** -/
theorem whole_sound {r0 : ℝ} (G : Good D r0) {F T RB PV WN k q : ℕ} {m : ℤ} (hm : m = D.n * 4294967296) (hi : inK D = true) (hf : frK D F = true) (hr : raK D F = true) (hw : wnK D PV WN = true) (hd : dgK D = true)
    (hg : rgK D WN m m = true) (h : cvK D F T RB ⟨m, m, k, q, 0, true⟩ = true) {Y : Fin D.n → V} (hY : ∀ i, ‖Y i‖ = 1) (sy : Stat Y)
    (sep : ∀ i j, i ≠ j → r0 ≤ ‖Y i - Y j‖) (hb : Ball D T RB Y) : (D.ET : ℝ) / 2 ^ 60 < CAP.Slab.en Y := by
  have e : lf D Y = (m : ℝ) / 2 ^ 32 := by rw [lf_const hd hY, hm]; push_cast; ring
  exact inner_sound G hi hf hr hw hg h hY sy sep hb e.ge e.le
end CAP.Slab.K
