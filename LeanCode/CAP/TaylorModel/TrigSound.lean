module

public import CAP.TaylorModel.Trig
public import CAP.TaylorModel.Comp
public import CAP.Interval.SeriesSound

/-!
# E10, Taylor models: soundness of the cosine and the sine

* `altGo_sound`: the nested rule yields a model of Horner's rule `horR` for the series.
* `altSeries_sound`: `altSeries` yields a model of the sum of the series `serF α β` at `x`, from a model of `x²`.
  The tail is that of `CAP.Interval.ser_tail`.
* `cosTM_sound`, `sinTM_sound`.
-/

@[expose] public section

namespace CAP.TaylorModel

open CAP.Interval (serK serF serDen horR)

variable {N S B W : ℕ}

theorem serDenN_succ (α β n : ℕ) : serDenN α β (n + 1) = serDenN α β n * serK α β n := rfl

theorem serDenN_eq (α β : ℕ) : ∀ n : ℕ, ((serDenN α β n : ℕ) : ℝ) = serDen α β n
  | 0 => by
    show ((1 : ℕ) : ℝ) = serDen α β 0
    simp [serDen]
  | n + 1 => by
    rw [serDenN_succ, CAP.Interval.serDen_succ, ← serDenN_eq α β n]
    push_cast
    rfl

theorem altGo_zero (c : Ctx) (α β : ℕ) (Z : TM) (off : ℕ) : altGo c α β Z 0 off = constTM c false c.twoS 0 := rfl

theorem altGo_succ (c : Ctx) (α β : ℕ) (Z : TM) (n off : ℕ) :
    altGo c α β Z (n + 1) off = addC c false c.twoS 0
      (neg c (smul c false (ratMag c 1 (serK α β off)) 1 (mul c Z (altGo c α β Z n (off + 1))))) := rfl

/-- **Soundness of the nested rule.** -/
theorem altGo_sound (hg : Good N S B W) {α β : ℕ} {Z : TM} {z : ℝ → ℝ} (hZ : Encl (mkCtx N S B W) Z z) :
    ∀ (n off : ℕ), (altGo (mkCtx N S B W) α β Z n off).ok = true →
      Encl (mkCtx N S B W) (altGo (mkCtx N S B W) α β Z n off)
        (fun t => horR (z t) (fun j => (serK α β (off + j) : ℝ)) n) := by
  intro n
  induction n with
  | zero =>
    intro off hok
    rw [altGo_zero] at hok ⊢
    exact constTM_sound hg false (2 ^ S) 0 (1 : ℝ) (by simp) hok
  | succ n ih =>
    intro off hok
    rw [altGo_succ] at hok ⊢
    have h1 : (neg (mkCtx N S B W) (smul (mkCtx N S B W) false (ratMag (mkCtx N S B W) 1 (serK α β off)) 1
        (mul (mkCtx N S B W) Z (altGo (mkCtx N S B W) α β Z n (off + 1))))).ok = true := addC_ok hok
    have h2 : (smul (mkCtx N S B W) false (ratMag (mkCtx N S B W) 1 (serK α β off)) 1
        (mul (mkCtx N S B W) Z (altGo (mkCtx N S B W) α β Z n (off + 1)))).ok = true := h1
    have h3 := smul_ok h2
    have hH := ih (off + 1) (mul_ok h3).2
    have hm := mul_sound hg hZ hH h3
    have hs := smul_sound hg hm false (ratMag (mkCtx N S B W) 1 (serK α β off)) 1
      (qval (false, 1, serK α β off)) (ratMag_err (false, 1, serK α β off)) h2
    have ha := addC_sound (neg_sound hs) false (2 ^ S) 0 (1 : ℝ) (by simp) hok hg
    refine ha.congr (fun t _ => ?_)
    have e : (fun j => (serK α β (off + (j + 1)) : ℝ)) = fun j => (serK α β (off + 1 + j) : ℝ) := by
      funext j
      rw [show off + (j + 1) = off + 1 + j by omega]
    show -(qval (false, 1, serK α β off) * (z t * horR (z t) (fun j => (serK α β (off + 1 + j) : ℝ)) n)) + 1
      = 1 - z t / (serK α β (off + 0) : ℝ) * horR (z t) (fun j => (serK α β (off + (j + 1)) : ℝ)) n
    have hq : qval (false, 1, serK α β off) = 1 / (serK α β off : ℝ) := by simp [qval]
    rw [e, Nat.add_zero, hq]
    ring_nf

theorem altSeries_ok {c : Ctx} {α β n : ℕ} {Z0 : TM} (h : (altSeries c α β n Z0).ok = true) :
    (altGo c α β (refresh c Z0) n 0).ok = true ∧ Z0.ok = true ∧
      2 * ((refresh c Z0).s + (refresh c Z0).e) ≤ serK α β (n + 1) * c.twoS := by
  have e : (altSeries c α β n Z0).ok = ((altGo c α β (refresh c Z0) n 0).ok && Z0.ok &&
      Nat.ble (2 * ((refresh c Z0).s + (refresh c Z0).e)) (serK α β (n + 1) * c.twoS)) := rfl
  rw [e] at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- **Soundness of the series.** -/
theorem altSeries_sound (hg : Good N S B W) {α β : ℕ} (hα : 1 ≤ α) (hβ : 1 ≤ β) {Z0 : TM} {x : ℝ → ℝ}
    (hZ : Encl (mkCtx N S B W) Z0 (fun t => x t ^ 2)) (n : ℕ)
    (hok : (altSeries (mkCtx N S B W) α β n Z0).ok = true) :
    Encl (mkCtx N S B W) (altSeries (mkCtx N S B W) α β n Z0) (fun t => serF α β (x t)) := by
  obtain ⟨hH, _, hr⟩ := altSeries_ok hok
  have hZr := refresh_sound hg hZ
  have hG := altGo_sound hg (α := α) (β := β) hZr n 0 hH
  set Z := refresh (mkCtx N S B W) Z0 with hZdef
  set rz := Z.s + Z.e with hrz
  have hr' : 2 * rz ≤ serK α β (n + 1) * 2 ^ S := hr
  have h2S : (0 : ℝ) < 2 ^ S := by positivity
  have hden : (0 : ℝ) < serDen α β (n + 1) := CAP.Interval.serDen_pos hα hβ (n + 1)
  have hden' : serDen α β (n + 1) ≠ 0 := hden.ne'
  have hDpos : 0 < (2 ^ S) ^ n * serDenN α β (n + 1) := by
    have h : (0 : ℝ) < (((2 ^ S) ^ n * serDenN α β (n + 1) : ℕ) : ℝ) := by
      push_cast
      rw [serDenN_eq]
      positivity
    exact_mod_cast h
  have hrem : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |serF α β (x t) - horR (x t ^ 2) (fun j => (serK α β (0 + j) : ℝ)) n| ≤
        (((2 * rz ^ (n + 1) + ((2 ^ S) ^ n * serDenN α β (n + 1) - 1))
          / ((2 ^ S) ^ n * serDenN α β (n + 1)) : ℕ) : ℝ) / 2 ^ (mkCtx N S B W).S := by
    intro t ht
    have hx0 : (0 : ℝ) ≤ x t ^ 2 := sq_nonneg _
    have hx : x t ^ 2 ≤ (rz : ℝ) / 2 ^ S := by
      have h := range_sound hZr t ht
      rw [abs_of_nonneg hx0] at h
      exact h
    have hk : 2 * x t ^ 2 ≤ (serK α β (n + 1) : ℝ) := by
      have h1 : ((2 * rz : ℕ) : ℝ) ≤ ((serK α β (n + 1) * 2 ^ S : ℕ) : ℝ) := by exact_mod_cast hr'
      push_cast at h1
      have h2 : 2 * ((rz : ℝ) / 2 ^ S) ≤ serK α β (n + 1) := by
        rw [← mul_div_assoc, div_le_iff₀ h2S]
        exact h1
      linarith
    have htail := CAP.Interval.ser_tail hα hβ hk
    have e0 : (fun j => (serK α β (0 + j) : ℝ)) = fun j => (serK α β j : ℝ) := by
      funext j
      rw [Nat.zero_add]
    rw [e0, CAP.Interval.ser_partial_eq]
    refine htail.trans ?_
    have hpow : x t ^ (2 * (n + 1)) ≤ ((rz : ℝ) / 2 ^ S) ^ (n + 1) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ hx0 hx (n + 1)
    have hceil := le_ceil_div (2 * rz ^ (n + 1)) ((2 ^ S) ^ n * serDenN α β (n + 1)) hDpos
    calc 2 * (x t ^ (2 * (n + 1)) / serDen α β (n + 1))
        ≤ 2 * (((rz : ℝ) / 2 ^ S) ^ (n + 1) / serDen α β (n + 1)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow hden.le) (by norm_num)
      _ = (((2 * rz ^ (n + 1) : ℕ) : ℝ) / (((2 ^ S) ^ n * serDenN α β (n + 1) : ℕ) : ℝ)) / 2 ^ S := by
          push_cast
          rw [serDenN_eq, div_pow, pow_succ]
          field_simp
          ring
      _ ≤ _ := by
          simp only [mk_S]
          exact div_le_div_of_nonneg_right hceil h2S.le
  have hw := widen_sound _ hG hrem
  exact hw.of_fields rfl rfl rfl rfl

theorem mul_sinc (x : ℝ) : x * Real.sinc x = Real.sin x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [Real.sinc_of_ne_zero hx]
    field_simp

/-- **Soundness of the cosine.** -/
theorem cosTM_sound (hg : Good N S B W) {G : TM} {g : ℝ → ℝ} (hG : Encl (mkCtx N S B W) G g) (n : ℕ)
    (hok : (cosTM (mkCtx N S B W) n G).ok = true) :
    Encl (mkCtx N S B W) (cosTM (mkCtx N S B W) n G) (fun t => Real.cos (g t)) := by
  have hok' : (altSeries (mkCtx N S B W) 1 2 n (mul (mkCtx N S B W) G G)).ok = true := hok
  have hZ := (mul_sound hg hG hG (altSeries_ok hok').2.1).congr (g := fun t => g t ^ 2) (fun t _ => by ring)
  have h := altSeries_sound hg (by norm_num) (by norm_num) hZ n hok'
  exact h.congr (fun t _ => (CAP.Interval.cos_eq_ser (g t)).symm)

theorem cosTM_ok {c : Ctx} {n : ℕ} {G : TM} (h : (cosTM c n G).ok = true) : G.ok = true :=
  (mul_ok (altSeries_ok (show (altSeries c 1 2 n (mul c G G)).ok = true from h)).2.1).1

theorem sinTM_ok {c : Ctx} {n : ℕ} {G : TM} (h : (sinTM c n G).ok = true) : G.ok = true :=
  (mul_ok (show (mul c G (altSeries c 2 3 n (mul c G G))).ok = true from h)).1

/-- **Soundness of the sine.** -/
theorem sinTM_sound (hg : Good N S B W) {G : TM} {g : ℝ → ℝ} (hG : Encl (mkCtx N S B W) G g) (n : ℕ)
    (hok : (sinTM (mkCtx N S B W) n G).ok = true) :
    Encl (mkCtx N S B W) (sinTM (mkCtx N S B W) n G) (fun t => Real.sin (g t)) := by
  have hok' : (mul (mkCtx N S B W) G (altSeries (mkCtx N S B W) 2 3 n (mul (mkCtx N S B W) G G))).ok = true := hok
  have hA := (mul_ok hok').2
  have hZ := (mul_sound hg hG hG (altSeries_ok hA).2.1).congr (g := fun t => g t ^ 2) (fun t _ => by ring)
  have h := altSeries_sound hg (by norm_num) (by norm_num) hZ n hA
  have hm := mul_sound hg hG h hok'
  refine hm.congr (fun t _ => ?_)
  show g t * serF 2 3 (g t) = Real.sin (g t)
  rw [← CAP.Interval.sinc_eq_ser, mul_sinc]

end CAP.TaylorModel
