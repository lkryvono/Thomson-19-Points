module

public import CAP.TaylorModel.PatSound
public import CAP.TaylorModel.Sem

/-!
# Taylor models for a pattern of kept slots: the semantics, a variable, and the sum with weights

* `Pat.sem`: the models of a pattern are a semantics (`Sem`), so the composite operations of `Sem.lean` hold.
* `Pat.varTM_sound`: the model of a variable on an interval, for a kept slot.
* `dot_digit`: a digit of a product of two packed vectors is the sum of the digits of the first one times the
  digits of the second one in reversed order.
* `Pat.integ2_eq`: the two numbers of `integ2` are the sums of the two parts of the coefficients by their signs,
  times the weights.
-/

@[expose] public section

namespace CAP.TaylorModel
open Nat

/-- **The models of a pattern are a semantics.** -/
def Pat.sem {X : Type*} (P : Pat X) : Sem X where
  c := P.c
  D := P.D
  Encl := P.Encl
  hS := rfl
  congr := fun h hfg => h.congr hfg
  of_fields := fun h hv ha hs he => h.of_fields hv ha hs he
  widen := fun δ h hfg => P.widen_sound δ h hfg
  self := fun h => P.self_sound h
  range := fun h => P.range_sound h
  rangeX := fun h => P.rangeX_sound h
  zero := P.zero_sound
  neg := fun h => P.neg_sound h
  add := fun hA hB hok => P.add_sound hA hB hok
  addC := fun hA ng mag dq κ hκ hok => P.addC_sound hA ng mag dq κ hκ hok
  smul := fun hA ng q dq σ hσ hok => P.smul_sound hA ng q dq σ hσ hok
  mul := fun hA hB hok => P.mul_sound hA hB hok
  refresh := fun h => P.refresh_sound h

/-! ## More on packed vectors -/

theorem pk_append (W n m : ℕ) (f : ℕ → ℕ) :
    pk W (n + m) f = pk W n f + 2 ^ (W * n) * pk W m (fun i => f (n + i)) := by
  unfold pk
  rw [List.range_add, List.map_append, Nat.ofDigits_append, List.length_map, List.length_range, List.map_map,
    pow_mul]
  rfl

theorem sm_append (n m : ℕ) (f : ℕ → ℕ) : sm (n + m) f = sm n f + sm m (fun i => f (n + i)) := by
  unfold sm
  rw [List.range_add, List.map_append, List.sum_append, List.map_map]
  rfl

theorem pk_cons (W n : ℕ) (f : ℕ → ℕ) : pk W (n + 1) f = f 0 + 2 ^ W * pk W n (fun i => f (i + 1)) := by
  unfold pk
  rw [List.range_succ_eq_map, List.map_cons, Nat.ofDigits_cons, List.map_map]
  rfl

theorem pk_zero (W n : ℕ) : pk W n (fun _ => 0) = 0 := by
  rw [pk_ext (ℓ := 0) (Nat.zero_le _) (fun _ _ => rfl)]
  simp [pk]

/-- The vector with one entry, in the slot `sl`. -/
theorem pk_at {W n sl : ℕ} (hsl : sl < n) (d : ℕ) :
    pk W n (fun k => if k = sl then d else 0) = d * 2 ^ (W * sl) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = sl + (m + 1) := ⟨n - sl - 1, by omega⟩
  rw [pk_append]
  have e1 : pk W sl (fun k => if k = sl then d else 0) = 0 := by
    rw [pk_congr (g := fun _ => 0) (fun k hk => if_neg (by omega))]
    exact pk_zero W sl
  have e2 : pk W (m + 1) (fun i => if sl + i = sl then d else 0) = d := by
    rw [pk_congr (g := fun i => if i = 0 then d else 0) (fun i _ => by simp)]
    exact pk_single W m d
  rw [e1, e2]
  ring

theorem sm_at {n sl : ℕ} (hsl : sl < n) (d : ℕ) : sm n (fun k => if k = sl then d else 0) = d := by
  rw [sm_eq_sum, Finset.sum_eq_single sl]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (Finset.mem_range.mpr hsl) h

theorem hz_natCast (W n : ℕ) (α : ℕ → ℕ) : hz W n (fun k => (α k : ℤ)) = ((pk W n α : ℕ) : ℤ) := by
  unfold hz pk
  generalize List.range n = L
  induction L with
  | nil => simp
  | cons k L ih =>
    simp only [List.map_cons, horner_cons, Nat.ofDigits_cons, ih]
    push_cast
    ring

theorem Pat.ev_at {X : Type*} (P : Pat X) (x : X) {sl : ℕ} (hsl : sl < P.n) (z : ℤ) :
    P.ev x (fun k => if k = sl then z else 0) = z * P.mon x sl := by
  unfold Pat.ev
  rw [Finset.sum_eq_single sl]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (Finset.mem_range.mpr hsl) h

/-! ## A variable on an interval -/

/-- **The model of a variable**: for a kept slot `sl ≠ 0`, `varTM` encloses the function
`x ↦ (lo + hi) / (2 den) + (hi - lo) / (2 den) u`, where `u` is the monomial of the slot at `x`. -/
theorem Pat.varTM_sound {X : Type*} (P : Pat X) {sl : ℕ} (hsl : P.kp sl = true) (hsl0 : sl ≠ 0)
    (hsln : sl < P.n) (den lo hi : ℕ) (hok : (varTM P.c sl den lo hi).ok = true) :
    P.Encl (varTM P.c sl den lo hi)
      (fun x => ((lo + hi : ℕ) : ℝ) / ((2 * den : ℕ) : ℝ) +
        ((hi - lo : ℕ) : ℝ) / ((2 * den : ℕ) : ℝ) * P.mon x sl) := by
  set Mm := ratMag P.c (lo + hi) (2 * den) with hMm
  set Rr := ratMag P.c (hi - lo) (2 * den) with hRr
  have hs : Mm + Rr < 2 ^ P.B := by
    have e : (varTM P.c sl den lo hi).ok = Nat.blt (Mm + Rr) (2 ^ P.B) := rfl
    rw [e] at hok
    simpa using hok
  obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero P.n_pos.ne'
  set α : ℕ → ℕ := fun k => (if k = 0 then Mm else 0) + (if k = sl then Rr else 0) with hα
  have hsp : pk P.W P.n (fun k => if k = 0 then Mm else 0) = Mm := by rw [hn']; exact pk_single _ _ _
  have hss : sm P.n (fun k => if k = 0 then Mm else 0) = Mm := by rw [hn']; exact sm_single _ _
  have ha : (varTM P.c sl den lo hi).a = pk P.W P.n α := by
    show Mm + Rr <<< (P.W * sl) = _
    rw [hα, ← pk_add, hsp, pk_at hsln, Nat.shiftLeft_eq]
  have hαle : ∀ k, α k ≤ Mm + Rr := by
    intro k
    rw [hα]
    simp only
    split_ifs <;> omega
  have hBW : 2 ^ P.B ≤ 2 ^ P.W := Nat.pow_le_pow_right (by norm_num) (by have := P.BW; omega)
  have hlt : pk P.W P.n α < 2 ^ (P.W * P.n) :=
    pk_lt P.W0 (fun k _ => lt_of_le_of_lt (hαle k) (hs.trans_le hBW))
  refine ⟨fun k => ((α k : ℕ) : ℤ), α, ⟨?_, ha, fun k => by simp, ?_, hs, ?_⟩, ?_⟩
  · show ((varTM P.c sl den lo hi).a : ℤ) = _
    rw [ha, hz_natCast]
    exact (Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)).symm
  · show Mm + Rr = _
    rw [hα, sm_add, hss, sm_at hsln]
  · intro k hk
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [P.h0] at hk
      exact absurd hk (by simp)
    have hks : k ≠ sl := by
      rintro rfl
      rw [hsl] at hk
      exact absurd hk (by simp)
    rw [hα]
    simp [hk0, hks]
  · intro x hx
    have key : ∀ n d : ℕ, |((n : ℕ) : ℝ) / ((d : ℕ) : ℝ) - ((ratMag P.c n d : ℕ) : ℝ) / 2 ^ P.S| ≤
        1 / 2 ^ P.S := by
      intro n d
      have h := CAP.TaylorModel.ratMag_err (N := 0) (S := P.S) (B := 0) (W := 0) (false, n, d)
      simp only [qval, Bool.false_eq_true, if_false, Nat.cast_one] at h
      exact h
    have h1 := key (lo + hi) (2 * den)
    have h2 := key (hi - lo) (2 * den)
    have hu := P.mon_le x hx sl
    have hev : P.ev x (fun k => ((α k : ℕ) : ℤ)) = (Mm : ℝ) + (Rr : ℝ) * P.mon x sl := by
      rw [P.ev_congr x (d := fun k => (if k = 0 then (Mm : ℤ) else 0) + (if k = sl then (Rr : ℤ) else 0))
        (fun k _ => by rw [hα]; push_cast; split_ifs <;> simp), P.ev_add, P.ev_single hx, P.ev_at x hsln]
      push_cast
      ring
    show |((lo + hi : ℕ) : ℝ) / ((2 * den : ℕ) : ℝ) + ((hi - lo : ℕ) : ℝ) / ((2 * den : ℕ) : ℝ) * P.mon x sl -
      P.ev x (fun k => ((α k : ℕ) : ℤ)) / 2 ^ P.S| ≤ ((2 : ℕ) : ℝ) / 2 ^ P.S
    rw [hev]
    have hD : (0 : ℝ) < 2 ^ P.S := by positivity
    have e : ((lo + hi : ℕ) : ℝ) / ((2 * den : ℕ) : ℝ) + ((hi - lo : ℕ) : ℝ) / ((2 * den : ℕ) : ℝ) * P.mon x sl -
        ((Mm : ℝ) + (Rr : ℝ) * P.mon x sl) / 2 ^ P.S =
        (((lo + hi : ℕ) : ℝ) / ((2 * den : ℕ) : ℝ) - (Mm : ℝ) / 2 ^ P.S) +
          (((hi - lo : ℕ) : ℝ) / ((2 * den : ℕ) : ℝ) - (Rr : ℝ) / 2 ^ P.S) * P.mon x sl := by ring
    rw [e]
    calc |(((lo + hi : ℕ) : ℝ) / ((2 * den : ℕ) : ℝ) - (Mm : ℝ) / 2 ^ P.S) +
          (((hi - lo : ℕ) : ℝ) / ((2 * den : ℕ) : ℝ) - (Rr : ℝ) / 2 ^ P.S) * P.mon x sl|
        ≤ |((lo + hi : ℕ) : ℝ) / ((2 * den : ℕ) : ℝ) - (Mm : ℝ) / 2 ^ P.S| +
          |((hi - lo : ℕ) : ℝ) / ((2 * den : ℕ) : ℝ) - (Rr : ℝ) / 2 ^ P.S| * |P.mon x sl| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ 1 / 2 ^ P.S + 1 / 2 ^ P.S * 1 :=
          add_le_add h1 (mul_le_mul h2 hu (abs_nonneg _) (by positivity))
      _ = ((2 : ℕ) : ℝ) / 2 ^ P.S := by push_cast; ring

/-! ## The sum of the digits with weights -/

theorem getD_convL (b : List ℕ) : ∀ (a : List ℕ) (k : ℕ),
    (convL a b).getD k 0 = ∑ i ∈ Finset.range (k + 1), a.getD i 0 * b.getD (k - i) 0
  | [], k => by simp [convL]
  | x :: xs, k => by
    show (addL (scaleL x b) (0 :: convL xs b)).getD k 0 = _
    rw [getD_addL, getD_scaleL, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, Nat.sub_zero, List.getD_cons_succ]
    cases k with
    | zero => simp
    | succ k =>
      rw [List.getD_cons_succ, getD_convL b xs k, Finset.sum_range_succ', add_comm]
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero]

/-- A digit of a number with digits below the base. -/
theorem digit_ofDigits {W : ℕ} : ∀ (L : List ℕ), (∀ d ∈ L, d < 2 ^ W) → ∀ k : ℕ,
    (Nat.ofDigits (2 ^ W) L / 2 ^ (W * k)) % 2 ^ W = L.getD k 0
  | [], _, k => by simp
  | d :: L, hL, 0 => by
    simp only [Nat.mul_zero, pow_zero, Nat.div_one, Nat.ofDigits_cons, List.getD_cons_zero]
    rw [Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (hL d (by simp))
  | d :: L, hL, k + 1 => by
    have ih := digit_ofDigits L (fun x hx => hL x (List.mem_cons_of_mem _ hx)) k
    rw [List.getD_cons_succ, ← ih, Nat.ofDigits_cons, show W * (k + 1) = W + W * k by ring, pow_add,
      ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos W),
      Nat.div_eq_of_lt (hL d (by simp)), zero_add]

/-- **A digit of a product**: the sum of the digits of the first factor times the digits of the second factor
in reversed order, if no carry occurs. -/
theorem dot_digit {W ℓ : ℕ} (hℓ : 0 < ℓ) (π ρ : ℕ → ℕ) (hsum : sm ℓ π * sm ℓ ρ < 2 ^ W) :
    (pk W ℓ π * pk W ℓ ρ) >>> (W * (ℓ - 1)) &&& (2 ^ W - 1) = ∑ i ∈ Finset.range ℓ, π i * ρ (ℓ - 1 - i) := by
  set πL := (List.range ℓ).map π with hπL
  set ρL := (List.range ℓ).map ρ with hρL
  have hprod : pk W ℓ π * pk W ℓ ρ = Nat.ofDigits (2 ^ W) (convL πL ρL) := by
    rw [ofDigits_convL]
    rfl
  have hdig : ∀ d ∈ convL πL ρL, d < 2 ^ W := by
    intro d hd
    refine lt_of_le_of_lt (mem_le_sum hd) ?_
    rw [sum_convL]
    exact hsum
  rw [hprod, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod, digit_ofDigits _ hdig, getD_convL,
    Nat.sub_add_cancel hℓ]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' : i < ℓ := Finset.mem_range.mp hi
  rw [hπL, hρL, getD_map_range, getD_map_range, if_pos hi', if_pos (by omega)]

/-- **The two numbers of `integ2`**: the sums of the two parts of the coefficients by their signs, times the
weights `ρ` in reversed order. -/
theorem Pat.integ2_eq {X : Type*} (P : Pat X) {T : TM} {c : ℕ → ℤ} {α : ℕ → ℕ} (hR : P.PRep T c α)
    (ρ : ℕ → ℕ) (hρ : 2 ^ P.B * sm P.ℓ ρ ≤ 2 ^ P.W) :
    integ2 P.c (pk P.W P.ℓ ρ) (P.W * (P.ℓ - 1)) T =
      (∑ i ∈ Finset.range P.ℓ, (c i).toNat * ρ (P.ℓ - 1 - i),
        ∑ i ∈ Finset.range P.ℓ, (-c i).toNat * ρ (P.ℓ - 1 - i)) := by
  obtain ⟨h1, h2⟩ := hR.parts
  have e : integ2 P.c (pk P.W P.ℓ ρ) (P.W * (P.ℓ - 1)) T =
      ((pk P.W P.n (fun k => (c k).toNat) * pk P.W P.ℓ ρ) >>> (P.W * (P.ℓ - 1)) &&& (2 ^ P.W - 1),
        (pk P.W P.n (fun k => (-c k).toNat) * pk P.W P.ℓ ρ) >>> (P.W * (P.ℓ - 1)) &&& (2 ^ P.W - 1)) := by
    rw [← h1, ← h2]
    rfl
  have hc0 : ∀ k, P.ℓ ≤ k → c k = 0 := fun k hk => hR.c_zero (P.kp_false_of_le hk)
  have hna : ∀ k, (c k).natAbs ≤ α k := fun k => by
    have := hR.dom k
    rw [Int.abs_eq_natAbs] at this
    exact_mod_cast this
  have hbound : ∀ (π : ℕ → ℕ), (∀ k, π k ≤ α k) → sm P.ℓ π * sm P.ℓ ρ < 2 ^ P.W := by
    intro π hπ
    have h3 : sm P.ℓ π ≤ sm P.n α := by
      have h4 : sm P.ℓ π ≤ sm P.ℓ α := sm_le (fun k _ => hπ k)
      have h5 : sm P.n α = sm P.ℓ α :=
        sm_ext P.ℓ_le_n (fun k hk => hR.sup k (P.kp_false_of_le hk))
      omega
    have h6 : sm P.ℓ π < 2 ^ P.B := by
      have := hR.sB
      rw [hR.hs] at this
      omega
    rcases Nat.eq_zero_or_pos (sm P.ℓ ρ) with h0 | hpos
    · rw [h0, mul_zero]
      positivity
    · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h6 hpos) hρ
  rw [e, pk_ext P.ℓ_le_n (fun k hk => by rw [hc0 k hk]; rfl),
    pk_ext (f := fun k => (-c k).toNat) P.ℓ_le_n (fun k hk => by rw [hc0 k hk]; rfl),
    dot_digit P.ℓ_pos _ ρ (hbound _ (fun k => by have := hna k; omega)),
    dot_digit P.ℓ_pos _ ρ (hbound _ (fun k => by have := hna k; omega))]

end CAP.TaylorModel
