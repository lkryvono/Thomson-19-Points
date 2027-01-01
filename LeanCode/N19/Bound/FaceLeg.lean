import CAP.Face.Outer
import CAP.Face.LegKernel
import CAP.Face.TabSound
import N19.Two.Shift
import N19.Bound.PieceSer
import Mathlib.Analysis.Calculus.MeanValue

/-! # Tables of the Legendre polynomials and of their negatives

`leg` lists the functions of the coefficients: `P₁, -P₁, P₂, -P₂, …`. -/
noncomputable section
namespace N19.Hull
open Real CaseGeometry Finset CAP.Face CAP.Face.K

theorem frcL_eq (e : ℕ) (f : ℕ → Bool) : frcL e f = f e := rfl
theorem leg_curved (l : ℕ) {a b m : ℝ} (hab : a < b) (h : ∀ t ∈ Set.Icc a b, -m ≤ Zonal.D l 2 t) :
    Curved (fun t => -Zonal.P l t) a b m := by
  refine curved_of_deriv hab (fun t _ => (Two.D_deriv_all l 0 t).neg) (fun t _ => (Two.D_deriv_all l 1 t).neg) fun t ht => ?_
  have := h t ht; linarith
theorem SS_pos : (0 : ℝ) < (SS : ℕ) := by
  have : 0 < SS := Nat.pow_pos (by norm_num)
  exact_mod_cast this
attribute [local irreducible] CAP.Face.K.SS CAP.Face.K.OO
theorem band {a b : Bool} (h : (Bool.rec false a b : Bool) = true) : b = true ∧ a = true := by cases b <;> simp_all

theorem tpA_eq (n k : ℕ) (h : k ≤ n) : ((tpA n k : ℕ) : ℝ) = ∏ j ∈ range k, Zonal.μ n j := by
  induction k with
  | zero => simp [tpA]
  | succ k ih =>
    have e : tpA n (k+1) = tpA n k * ((n - k) * (n + k + 1)) := rfl
    rw [e, prod_range_succ, ← ih (by omega), Zonal.μ]; push_cast [Nat.cast_sub (by omega : k ≤ n)]; ring
theorem tpB_eq (k : ℕ) : ((tpB k : ℕ) : ℝ) = ∏ j ∈ range k, (2 * ((j : ℝ) + 1)) := by
  induction k with
  | zero => simp [tpB]
  | succ k ih =>
    have e : tpB (k+1) = tpB k * (2 * (k + 1)) := rfl
    rw [e, prod_range_succ, ← ih]; push_cast; ring
theorem tpK_eq (n : ℕ) (f : ℕ → Bool) : tpK n f =
    (Nat.beq (Nat.mul (Nat.div (Nat.mul SS (tpA n n)) (tpB n)) (tpB n)) (Nat.mul SS (tpA n n)) && f (Nat.add (Nat.div (Nat.mul SS (tpA n n)) (tpB n)) OO)) := by
  rw [tpK, frcL_eq, frcL_eq, frcL_eq, frcL_eq]
theorem tpK_sound {n : ℕ} {f : ℕ → Bool} (h : tpK n f = true) :
    ∃ a : ℕ, (a : ℝ) = (SS : ℕ) * Zonal.top n n + (OO : ℕ) ∧ f a = true := by
  rw [tpK_eq, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have e := congrArg (Nat.cast (R := ℝ)) (Nat.eq_of_beq_eq_true h1)
  generalize Nat.div _ _ = q at e h2
  refine ⟨_, ?_, h2⟩
  have p : (0 : ℝ) < (tpB n : ℕ) := by rw [tpB_eq]; exact prod_pos fun j _ => by positivity
  have t : Zonal.top n n = (tpA n n : ℕ) / (tpB n : ℕ) := by rw [Zonal.top, prod_div_distrib, tpA_eq n n le_rfl, tpB_eq]
  rw [Nat.mul_eq, Nat.mul_eq, Nat.cast_mul, Nat.cast_mul] at e
  rw [Nat.add_eq, Nat.cast_add, t, ← mul_div_assoc, add_left_inj, eq_div_iff p.ne']; exact e

theorem st_sound {α β m o a b : ℕ} {f : ℕ → Bool} (h : K.st α β m o a b f = true) :
    ∃ d : ℕ, ((d : ℝ) - o) * m = α * ((a : ℝ) - o) - β * ((b : ℝ) - o) ∧ f d = true := by
  have h : (Bool.rec false (f (Nat.div (Nat.sub (Nat.add (Nat.mul α a) (Nat.mul (Nat.add β m) o)) (Nat.add (Nat.mul α o) (Nat.mul β b))) m))
      (Nat.beq (Nat.add (Nat.mul (Nat.div (Nat.sub (Nat.add (Nat.mul α a) (Nat.mul (Nat.add β m) o)) (Nat.add (Nat.mul α o) (Nat.mul β b))) m) m)
        (Nat.add (Nat.mul α o) (Nat.mul β b))) (Nat.add (Nat.mul α a) (Nat.mul (Nat.add β m) o))) : Bool) = true := by rw [K.st, frcL_eq] at h; exact h
  have h := band h
  generalize Nat.div _ _ = d at h
  have e' := congrArg (Nat.cast (R := ℝ)) (Nat.eq_of_beq_eq_true h.1)
  simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul] at e'
  exact ⟨d, by linear_combination e', h.2⟩

/-- The derivatives at `Z / 2^15` and the bound on the interval. -/
theorem lg_sound {o n Z δ lo : ℕ} (hZ : Z ≤ 32768) {f : ℕ → ℕ → Bool} {S : ℝ} (S0 : 0 < S) : ∀ (j : ℕ) (a b : ℕ) (B : ℕ), lo + j ≤ n →
    (a : ℝ) = S * Zonal.D n (lo + j) (Z / 32768) + o → (b : ℝ) = S * Zonal.D n (lo + j + 1) (Z / 32768) + o →
    (∀ t ∈ Set.Icc ((Z : ℝ) / 32768 - δ / 32768) (Z / 32768 + δ / 32768), S * |Zonal.D n (lo + j + 1) t| ≤ B) →
    lg o n Z δ lo f j a b B = true →
    ∃ (a' : ℕ) (B' : ℕ), (a' : ℝ) = S * Zonal.D n lo (Z / 32768) + o ∧
      (∀ t ∈ Set.Icc ((Z : ℝ) / 32768 - δ / 32768) (Z / 32768 + δ / 32768), S * |Zonal.D n (lo + 1) t| ≤ B') ∧ f a' B' = true := by
  intro j
  induction j with
  | zero => intro a b B _ ha hb hB h; exact ⟨a, B, ha, hB, h⟩
  | succ j ih =>
    intro a b B hj ha hb hB h
    rw [lg_succ] at h
    obtain ⟨d, e, h⟩ := st_sound h
    simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at e
    have m := Zonal.μ_pos (n := n) (k := lo + j) (by omega)
    have r := Zonal.D_rec (n := n) (k := lo + j) (by omega) (Z / 32768)
    have ha' : (a : ℝ) - o = S * Zonal.D n (lo + j + 1) (Z / 32768) := by rw [ha]; ring_nf
    have hb' : (b : ℝ) - o = S * Zonal.D n (lo + j + 2) (Z / 32768) := by rw [hb]; ring_nf
    refine ih d a _ (by omega) ?_ ha ?_ h
    · have z2 : Z * Z ≤ 1073741824 := (Nat.mul_le_mul hZ hZ).trans (by norm_num)
      push_cast [Nat.cast_sub (show lo + j ≤ n by omega), Nat.cast_sub z2] at e
      rw [ha', hb'] at e
      have e2 : ((d : ℝ) - o) * Zonal.μ n (lo + j) = (S * Zonal.D n (lo + j) (Z / 32768)) * Zonal.μ n (lo + j) := by
        rw [mul_assoc, mul_comm (Zonal.D _ _ _), r]
        unfold Zonal.μ
        push_cast
        linear_combination e / 1073741824
      linear_combination mul_right_cancel₀ m.ne' e2
    · intro t ht
      have cv : Convex ℝ (Set.Icc ((Z : ℝ) / 32768 - δ / 32768) (Z / 32768 + δ / 32768)) := convex_Icc _ _
      have d0 : (0 : ℝ) ≤ δ / 32768 := by positivity
      have mt := cv.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Zonal.D n (lo + j + 1)) (f' := Zonal.D n (lo + j + 1 + 1)) (C := B / S)
        (fun x _ => (Two.D_deriv_all n (lo + j + 1) x).hasDerivWithinAt)
        (fun x hx => by rw [Real.norm_eq_abs, le_div_iff₀ S0, mul_comm]; exact hB x hx) (x := Z / 32768) (y := t) ⟨by linarith, by linarith⟩ ht
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at mt
      have w : |t - Z / 32768| ≤ δ / 32768 := abs_sub_le_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have mt := mt.trans (mul_le_mul_of_nonneg_left w (by positivity))
      have ab : |Zonal.D n (lo + j + 1) t| ≤ |Zonal.D n (lo + j + 1) (Z / 32768)| + B / S * (δ / 32768) := by
        have := abs_sub_abs_le_abs_sub (Zonal.D n (lo + j + 1) t) (Zonal.D n (lo + j + 1) (Z / 32768)); linarith
      have ab := mul_le_mul_of_nonneg_left ab S0.le
      have ea : S * |Zonal.D n (lo + j + 1) (Z / 32768)| ≤ ((a - o : ℕ) : ℝ) + ((o - a : ℕ) : ℝ) := by
        rw [show S * |Zonal.D n (lo + j + 1) (Z / 32768)| = |S * Zonal.D n (lo + j + 1) (Z / 32768)| by rw [abs_mul, abs_of_pos S0], ← ha']
        have h1 : (a : ℝ) - o ≤ ((a - o : ℕ) : ℝ) := sub_ge a o
        have h2 : (o : ℝ) - a ≤ ((o - a : ℕ) : ℝ) := sub_ge o a
        have h3 : (0 : ℝ) ≤ ((a - o : ℕ) : ℝ) := Nat.cast_nonneg _
        have h4 : (0 : ℝ) ≤ ((o - a : ℕ) : ℝ) := Nat.cast_nonneg _
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have dv := div_ge (Nat.mul δ B) 32768
      rw [mul_add] at ab
      have : S * ((B : ℝ) / S * (δ / 32768)) = δ * B / 32768 := by field_simp [S0.ne']
      rw [this] at ab
      refine ab.trans ?_
      have k1 : ((Nat.mul δ B : ℕ) : ℝ) = δ * B := by rw [Nat.mul_eq, Nat.cast_mul]
      rw [k1] at dv
      simp only [Nat.add_eq, Nat.sub_eq, Nat.cast_add, Nat.cast_one]
      have k3 : ((32768 : ℕ) : ℝ) = 32768 := by norm_num
      rw [k3] at dv
      linarith

/-- The whole computation. -/
theorem run_sound {n Z δ lo j : ℕ} (hZ : Z ≤ 32768) (hj : lo + j = n) {f : ℕ → ℕ → Bool}
    (h : tpK n (fun t => lg OO n Z δ lo f j t OO 0) = true) : ∃ (a B : ℕ), (a : ℝ) = (SS : ℕ) * Zonal.D n lo (Z / 32768) + (OO : ℕ) ∧
      (∀ t ∈ Set.Icc ((Z : ℝ) / 32768 - δ / 32768) (Z / 32768 + δ / 32768), (SS : ℕ) * |Zonal.D n (lo + 1) t| ≤ B) ∧ f a B = true := by
  obtain ⟨t, ht, h⟩ := tpK_sound h
  have S0 := SS_pos
  revert ht h S0
  generalize OO = o
  generalize SS = s
  intro ht h S0
  refine lg_sound hZ S0 j t o 0 hj.le ?_ ?_ ?_ h
  · rw [hj, ht, Zonal.D_eq_top]
  · rw [Zonal.D_hi (by omega), mul_zero, zero_add]
  · intro x _; rw [Zonal.D_hi (by omega), abs_zero, mul_zero, Nat.cast_zero]

theorem valOne_sound {x n p q : ℕ} (hx : x ≤ 16384) (h : valOne x n p q = true) :
    Zonal.P n (x / 16384) + 1 ≤ p / 2 ^ 24 ∧ -Zonal.P n (x / 16384) + 1 ≤ q / 2 ^ 24 := by
  have h' := run_sound (Z := Nat.mul 2 x) (Nat.mul_le_mul_left 2 hx) (Nat.zero_add n) h
  clear h
  have S0 := SS_pos
  revert h' S0
  generalize OO = o
  generalize SS = s
  intro h' S0
  obtain ⟨a, B, ha, -, h⟩ := h'
  simp only [Bool.and_eq_true] at h
  have h1 := (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_ble_eq_true h.1)
  have h2 := (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_ble_eq_true h.2)
  clear h
  have e : (((Nat.mul 2 x : ℕ) : ℝ) / 32768) = x / 16384 := by rw [Nat.mul_eq, Nat.cast_mul]; push_cast; ring
  rw [e] at ha
  change (a : ℝ) = s * Zonal.P n (x / 16384) + o at ha
  simp only [Nat.add_eq, Nat.mul_eq] at h1 h2
  push_cast at h1 h2
  rw [ha] at h1 h2
  generalize Zonal.P n (x / 16384) = v at *
  constructor
  · rw [le_div_iff₀ (by norm_num)]; refine le_of_mul_le_mul_right ?_ S0; linarith
  · rw [le_div_iff₀ (by norm_num)]; refine le_of_mul_le_mul_right ?_ S0; linarith

/-- An interval of an axis: the curvatures of `-P_n` and of `P_n`. -/
def CurP (x y n p q : ℕ) : Prop :=
    (∃ c : ℝ, 1 + c * ((y / 16384 - x / 16384 : ℝ) ^ 2 / 8) ≤ p / 2 ^ 24 ∧ Curved (fun t => -Zonal.P n t) (x / 16384) (y / 16384) c) ∧
    ∃ c : ℝ, 1 + c * ((y / 16384 - x / 16384 : ℝ) ^ 2 / 8) ≤ q / 2 ^ 24 ∧ Curved (fun t => Zonal.P n t) (x / 16384) (y / 16384) c
theorem curOne_sound {x y n p q : ℕ} (hxy : x < y) (hy : y ≤ 16384) (h : curOne x y n p q = true) : CurP x y n p q := by
  have lt : (x / 16384 : ℝ) < y / 16384 := div_lt_div_of_pos_right (by exact_mod_cast hxy) (by norm_num)
  have pos_curved : ∀ m : ℝ, (∀ t ∈ Set.Icc (x / 16384 : ℝ) (y / 16384), Zonal.D n 2 t ≤ m) →
      Curved (fun t => Zonal.P n t) (x / 16384) (y / 16384) m := fun m h =>
    curved_of_deriv lt (fun t _ => Two.D_deriv_all n 0 t) (fun t _ => Two.D_deriv_all n 1 t) h
  have small : n < 2 → 16777216 ≤ p ∧ 16777216 ≤ q → CurP x y n p q := fun hn hpq => by
    have hp : (16777216 : ℝ) ≤ p := by exact_mod_cast hpq.1
    have hq : (16777216 : ℝ) ≤ q := by exact_mod_cast hpq.2
    exact ⟨⟨0, by rw [zero_mul, add_zero, le_div_iff₀ (by norm_num)]; linarith,
        leg_curved n lt fun t _ => by rw [Zonal.D_hi hn]; simp⟩,
      ⟨0, by rw [zero_mul, add_zero, le_div_iff₀ (by norm_num)]; linarith, pos_curved 0 fun t _ => by rw [Zonal.D_hi hn]⟩⟩
  match n with
  | 0 => simp only [curOne, Bool.and_eq_true] at h
         exact small (by norm_num) ⟨Nat.le_of_ble_eq_true h.1, Nat.le_of_ble_eq_true h.2⟩
  | 1 => simp only [curOne, Bool.and_eq_true] at h
         exact small (by norm_num) ⟨Nat.le_of_ble_eq_true h.1, Nat.le_of_ble_eq_true h.2⟩
  | n + 2 =>
    clear small
    have h' := run_sound (n := n + 2) (Z := Nat.add x y) (δ := Nat.sub y x) (lo := 2) (j := n) (by rw [Nat.add_eq]; omega) (Nat.add_comm 2 n) h
    clear h
    have S0 := SS_pos
    revert h' S0
    generalize OO = o
    generalize SS = s
    intro h' S0
    obtain ⟨a, B, ha, hB, h⟩ := h'
    rw [frcL_eq, frcL_eq, Bool.and_eq_true] at h
    have h1 := (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_ble_eq_true h.1)
    have h2 := (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_ble_eq_true h.2)
    clear h
    simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at h1 h2 ha hB
    push_cast [Nat.cast_sub hxy.le] at h1 h2 ha hB
    have e1 : ((x : ℝ) + y) / 32768 - (y - x) / 32768 = x / 16384 := by ring
    have e2 : ((x : ℝ) + y) / 32768 + (y - x) / 32768 = y / 16384 := by ring
    rw [e1, e2] at hB
    have w0 : (0 : ℝ) < y - x := sub_pos.mpr (by exact_mod_cast hxy)
    have cv : Convex ℝ (Set.Icc (x / 16384 : ℝ) (y / 16384)) := convex_Icc _ _
    have dev : ∀ t ∈ Set.Icc (x / 16384 : ℝ) (y / 16384), |Zonal.D (n+2) 2 t - Zonal.D (n+2) 2 ((x + y) / 32768)| ≤ B / s * ((y - x) / 32768) := by
      intro t ht
      have mt := cv.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Zonal.D (n+2) 2) (f' := Zonal.D (n+2) (2 + 1)) (C := B / s)
        (fun x _ => (Two.D_deriv_all (n+2) 2 x).hasDerivWithinAt)
        (fun s hs => by rw [Real.norm_eq_abs, le_div_iff₀ S0, mul_comm]; exact hB s hs) (x := (x + y) / 32768) (y := t)
        ⟨by linarith, by linarith⟩ ht
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at mt
      refine mt.trans (mul_le_mul_of_nonneg_left (abs_sub_le_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩) (by positivity))
    generalize Zonal.D (n+2) 2 ((x + y) / 32768) = d at *
    rw [ha] at h1 h2
    constructor
    · refine ⟨-d + B / s * ((y - x) / 32768), ?_, leg_curved _ lt fun t ht => by have := abs_sub_le_iff.mp (dev t ht); linarith⟩
      rw [le_div_iff₀ (by norm_num)]
      refine le_of_mul_le_mul_right ?_ (mul_pos S0 (by norm_num) : 0 < (s : ℝ) * 70368744177664)
      refine (le_of_sub_nonneg ((sub_nonneg.mpr h1).trans (le_of_eq ?_)))
      field_simp; ring
    · refine ⟨d + B / s * ((y - x) / 32768), ?_, pos_curved _ fun t ht => by have := abs_sub_le_iff.mp (dev t ht); linarith⟩
      rw [le_div_iff₀ (by norm_num)]
      refine le_of_mul_le_mul_right ?_ (mul_pos S0 (by norm_num) : 0 < (s : ℝ) * 70368744177664)
      refine (le_of_sub_nonneg ((sub_nonneg.mpr h2).trans (le_of_eq ?_)))
      field_simp; ring


/-! ### Parity -/
theorem D_neg (n : ℕ) (x : ℝ) : ∀ j k : ℕ, n + 2 ≤ k + j → Zonal.D n k (-x) = (-1) ^ (n + k) * Zonal.D n k x := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro k hk
    rcases lt_trichotomy n k with h | rfl | h
    · rw [Zonal.D_hi h, Zonal.D_hi h, mul_zero]
    · rw [Zonal.D_eq_top, Zonal.D_eq_top, ← two_mul, pow_mul]; norm_num
    · have r1 := Zonal.D_rec h.le (-x)
      have r2 := Zonal.D_rec h.le x
      have i1 := ih (j - 1) (by omega) (k + 1) (by omega)
      have i2 := ih (j - 2) (by omega) (k + 2) (by omega)
      rw [i1, i2] at r1
      have m := Zonal.μ_pos (n := n) (k := k) h
      refine mul_left_cancel₀ m.ne' ?_
      have q : Zonal.μ n k * ((-1) ^ (n + k) * Zonal.D n k x) = (-1) ^ (n + k) * (Zonal.μ n k * Zonal.D n k x) := by ring
      rw [r1, q, r2, show n + (k + 1) = n + k + 1 by ring, show n + (k + 2) = n + k + 1 + 1 by ring, pow_succ, pow_succ]
      ring
theorem P_neg (n : ℕ) (x : ℝ) : Zonal.P n (-x) = (-1) ^ n * Zonal.P n x := by
  have h := D_neg n x (n + 2) 0 (by omega)
  rw [add_zero] at h; exact h

theorem mirror {f g : ℝ → ℝ} {a b c : ℝ} (hab : a < b) (h : Curved f a b c) (e : ∀ t, g (-t) = f t) : Curved g (-b) (-a) c := fun t ht => by
  have := h (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have p : pos (-b) (-a) t = 1 - pos a b (-t) := by
    unfold pos; have : b - a ≠ 0 := by linarith
    rw [show -a - -b = b - a by ring, eq_sub_iff_add_eq, ← add_div, show t - -b + (-t - a) = b - a by ring, div_self this]
  rw [p, e, e, show g t = f (-t) by rw [← e, neg_neg]]
  have q : lerp (1 - pos a b (-t)) (f b) (f a) = lerp (pos a b (-t)) (f a) (f b) := by unfold lerp; ring
  have r : bump (-b) (-a) t = bump a b (-t) := by unfold bump; ring
  rw [q, r]; exact this

/-! ### Rows -/
theorem leg_even (l : ℕ) (t : ℝ) : leg (2 * l) t = Zonal.P (l + 1) t := by unfold leg; rw [if_pos (by omega), show 2 * l / 2 + 1 = l + 1 by omega]
theorem leg_odd (l : ℕ) (t : ℝ) : leg (2 * l + 1) t = -Zonal.P (l + 1) t := by unfold leg; rw [if_neg (by omega), show (2 * l + 1) / 2 + 1 = l + 1 by omega]
theorem two_cases {D j : ℕ} (h : j < 2 * D) : ∃ l < D, j = 2 * l ∨ j = 2 * l + 1 := ⟨j / 2, by omega, by omega⟩

theorem valsT_sound {x D : ℕ} {P : List ℕ} (hx : x ≤ 16384) (h : valsT x D P = true) : ∀ j < 2 * D, leg j (x / 16384) + 1 ≤ (P.getD j 0 : ℝ) / 2 ^ 24 := by
  intro j hj
  obtain ⟨l, hl, rfl | rfl⟩ := two_cases hj
  · rw [leg_even]; exact (valOne_sound hx (allN_iff.mp h l hl)).1
  · rw [leg_odd]; exact (valOne_sound hx (allN_iff.mp h l hl)).2
theorem valsN_sound {x D : ℕ} {P : List ℕ} (hx : x ≤ 16384) (h : valsN x D P = true) : ∀ j < 2 * D, leg j (-(x / 16384)) + 1 ≤ (P.getD j 0 : ℝ) / 2 ^ 24 := by
  intro j hj
  obtain ⟨l, hl, c⟩ := two_cases hj
  have t := allN_iff.mp h l hl
  rcases Nat.mod_two_eq_zero_or_one l with m | m
  · rw [show Nat.beq (Nat.mod l 2) 0 = true from by rw [show Nat.mod l 2 = 0 from m]; rfl] at t
    have v := valOne_sound hx t
    have o : (-1 : ℝ) ^ (l + 1) = -1 := Odd.neg_one_pow ⟨l / 2, by omega⟩
    rcases c with rfl | rfl
    · rw [leg_even, P_neg, o, neg_one_mul]; exact v.2
    · rw [leg_odd, P_neg, o, neg_one_mul, neg_neg]; exact v.1
  · rw [show Nat.beq (Nat.mod l 2) 0 = false from by rw [show Nat.mod l 2 = 1 from m]; rfl] at t
    have v := valOne_sound hx t
    have o : (-1 : ℝ) ^ (l + 1) = 1 := Even.neg_one_pow ⟨(l + 1) / 2, by omega⟩
    rcases c with rfl | rfl
    · rw [leg_even, P_neg, o, one_mul]; exact v.1
    · rw [leg_odd, P_neg, o, one_mul]; exact v.2

theorem cursT_sound {x y D : ℕ} {Q : List ℕ} (hxy : x < y) (hy : y ≤ 16384) (h : cursT x y D Q = true) : ∀ j < 2 * D,
    ∃ c : ℝ, 1 + c * ((y / 16384 - x / 16384 : ℝ) ^ 2 / 8) ≤ (Q.getD j 0 : ℝ) / 2 ^ 24 ∧ Curved (fun t => -leg j t) (x / 16384) (y / 16384) c := by
  intro j hj
  obtain ⟨l, hl, rfl | rfl⟩ := two_cases hj
  · obtain ⟨c, h1, h2⟩ := (curOne_sound hxy hy (allN_iff.mp h l hl)).1
    exact ⟨c, h1, by simp only [leg_even]; exact h2⟩
  · obtain ⟨c, h1, h2⟩ := (curOne_sound hxy hy (allN_iff.mp h l hl)).2
    exact ⟨c, h1, by simp only [leg_odd, neg_neg]; exact h2⟩
theorem cursN_sound {x y D : ℕ} {Q : List ℕ} (hxy : x < y) (hy : y ≤ 16384) (h : cursN x y D Q = true) : ∀ j < 2 * D,
    ∃ c : ℝ, 1 + c * ((-(x / 16384 : ℝ) - -(y / 16384)) ^ 2 / 8) ≤ (Q.getD j 0 : ℝ) / 2 ^ 24 ∧ Curved (fun t => -leg j t) (-(y / 16384)) (-(x / 16384)) c := by
  intro j hj
  have lt : (x / 16384 : ℝ) < y / 16384 := div_lt_div_of_pos_right (by exact_mod_cast hxy) (by norm_num)
  have w : (-(x / 16384 : ℝ) - -(y / 16384)) = y / 16384 - x / 16384 := by ring
  rw [w]
  obtain ⟨l, hl, c⟩ := two_cases hj
  have t := allN_iff.mp h l hl
  rcases Nat.mod_two_eq_zero_or_one l with m | m
  · rw [show Nat.beq (Nat.mod l 2) 0 = true from by rw [show Nat.mod l 2 = 0 from m]; rfl] at t
    obtain ⟨⟨c1, h1, k1⟩, c2, h2, k2⟩ := curOne_sound hxy hy t
    have o : (-1 : ℝ) ^ (l + 1) = -1 := Odd.neg_one_pow ⟨l / 2, by omega⟩
    rcases c with rfl | rfl
    · exact ⟨c2, h2, mirror lt k2 fun t => by simp only [leg_even]; rw [P_neg, o]; ring⟩
    · exact ⟨c1, h1, mirror lt k1 fun t => by simp only [leg_odd]; rw [P_neg, o]; ring⟩
  · rw [show Nat.beq (Nat.mod l 2) 0 = false from by rw [show Nat.mod l 2 = 1 from m]; rfl] at t
    obtain ⟨⟨c1, h1, k1⟩, c2, h2, k2⟩ := curOne_sound hxy hy t
    have o : (-1 : ℝ) ^ (l + 1) = 1 := Even.neg_one_pow ⟨(l + 1) / 2, by omega⟩
    rcases c with rfl | rfl
    · exact ⟨c1, h1, mirror lt k1 fun t => by simp only [leg_even]; rw [P_neg, o]; ring⟩
    · exact ⟨c2, h2, mirror lt k2 fun t => by simp only [leg_odd]; rw [P_neg, o]; ring⟩
end N19.Hull
