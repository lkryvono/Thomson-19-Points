module

public import CAP.TaylorModel.Transc
public import CAP.TaylorModel.Cells

/-!
# E10, Taylor models: a function of a parameter on cells, soundness

For the pairs `(w_k, l_k)` of a weight and a real number let

    energyR s = Σ_k w_k exp(-(s / 2) l_k).

`cellsOk_sound`: if the checker accepts the cells, then for every cell `(lo, hi, v, e)` of the list
and every `s` with `lo / den ≤ s ≤ hi / den`

    |energyR s - p((2 den s - (lo + hi)) / (hi - lo))| ≤ e / 2^S,

where `p` is the polynomial of degree at most `N` with the coefficients `decode v / 2^S`.

The statements on `sqIterR` and `expR` are taken from `AllS/ThomsonCompact/Target/Psi.lean` of the
source of T5.
-/

@[expose] public section

namespace CAP.TaylorModel

variable {N S B W : ℕ}

/-! ## The exponential with refreshed squarings -/

theorem sqIterR_ok {c : Ctx} : ∀ (j : ℕ) (H : TM), (sqIterR c j H).ok = true → H.ok = true
  | 0, _, h => h
  | j + 1, H, h => (mul_ok (show (mul c H H).ok = true from sqIterR_ok j (refresh c (mul c H H)) h)).1

theorem sqIterR_sound (hg : Good N S B W) : ∀ (j : ℕ) {H : TM} {h : ℝ → ℝ}, Encl (mkCtx N S B W) H h →
    (sqIterR (mkCtx N S B W) j H).ok = true →
      Encl (mkCtx N S B W) (sqIterR (mkCtx N S B W) j H) (fun t => h t ^ (2 ^ j))
  | 0, _, _, hH, _ => hH.congr (fun t _ => by simp)
  | j + 1, H, h, hH, hok => by
    have hm : (mul (mkCtx N S B W) H H).ok = true :=
      sqIterR_ok j (refresh (mkCtx N S B W) (mul (mkCtx N S B W) H H)) hok
    have hr := refresh_sound hg (mul_sound hg hH hH hm)
    have ih := sqIterR_sound hg j hr hok
    exact ih.congr (fun t _ => by rw [← sq, ← pow_mul, ← pow_succ'])

theorem expR_sound (hg : Good N S B W) {F : TM} {f : ℝ → ℝ} (hF : Encl (mkCtx N S B W) F f) (n j : ℕ)
    (hok : (expR (mkCtx N S B W) n j F).ok = true) :
    Encl (mkCtx N S B W) (expR (mkCtx N S B W) n j F) (fun t => Real.exp (f t)) := by
  have hokE : (expR (mkCtx N S B W) n j F).ok = ((sqIterR (mkCtx N S B W) j (refresh (mkCtx N S B W)
      (expSeries (mkCtx N S B W) n (smul (mkCtx N S B W) false (2 ^ (S - j)) 0 F)))).ok && Nat.ble j S) := rfl
  rw [hokE] at hok
  simp only [Bool.and_eq_true, Nat.ble_eq] at hok
  obtain ⟨h1, hjS⟩ := hok
  have hser0 := sqIterR_ok j _ h1
  have hser : (expSeries (mkCtx N S B W) n (smul (mkCtx N S B W) false (2 ^ (S - j)) 0 F)).ok = true := hser0
  have hSm := expSeries_ok_arg hser
  have hq : (((2 ^ (S - j) : ℕ) : ℝ)) / 2 ^ S = ((2 : ℝ) ^ j)⁻¹ := by
    rw [show (2 : ℝ) ^ S = 2 ^ (S - j) * 2 ^ j by rw [← pow_add, Nat.sub_add_cancel hjS]]
    push_cast
    field_simp
  have hG0 := smul_sound hg hF false (2 ^ (S - j)) 0 ((2 : ℝ) ^ j)⁻¹
    (by simp only [Bool.false_eq_true, if_false, hq, sub_self, abs_zero]; positivity) hSm
  have hE := refresh_sound hg (expSeries_sound hg hG0 n hser)
  have hQ := sqIterR_sound hg j hE h1
  have hQ' : Encl (mkCtx N S B W) (expR (mkCtx N S B W) n j F)
      (fun t => Real.exp (((2 : ℝ) ^ j)⁻¹ * f t) ^ (2 ^ j)) := hQ.of_fields rfl rfl rfl rfl
  refine hQ'.congr (fun t _ => ?_)
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  field_simp

theorem expR_ok_arg {c : Ctx} {n j : ℕ} {F : TM} (h : (expR c n j F).ok = true) : F.ok = true := by
  have e : (expR c n j F).ok = ((sqIterR c j (refresh c (expSeries c n (smul c false (Nat.pow 2 (Nat.sub c.S j)) 0 F)))).ok &&
      Nat.ble j c.S) := rfl
  rw [e] at h
  simp only [Bool.and_eq_true] at h
  have h1 := sqIterR_ok j _ h.1
  have h2 : (expSeries c n (smul c false (Nat.pow 2 (Nat.sub c.S j)) 0 F)).ok = true := h1
  exact smul_ok (expSeries_ok_arg h2)

theorem powLR_ok {c : Ctx} {nX jX : ℕ} {Lg Sv : TM} (h : (powLR c nX jX Lg Sv).ok = true) :
    Lg.ok = true ∧ Sv.ok = true := by
  have e : (powLR c nX jX Lg Sv).ok = ((expR c nX jX (neg c (mul c (smul c false (Nat.pow 2 (Nat.sub c.S 1)) 0 Sv)
      Lg))).ok && Nat.ble 1 c.S) := rfl
  rw [e] at h
  simp only [Bool.and_eq_true] at h
  have h1 := expR_ok_arg h.1
  have h2 : (mul c (smul c false (Nat.pow 2 (Nat.sub c.S 1)) 0 Sv) Lg).ok = true := h1
  exact ⟨(mul_ok h2).2, smul_ok (mul_ok h2).1⟩

/-- `exp(-(s/2)·l)` with refreshed squarings -/
theorem powLR_sound (hg : Good N S B W) {Lg Sv : TM} {l s : ℝ → ℝ} (hL : Encl (mkCtx N S B W) Lg l)
    (hS : Encl (mkCtx N S B W) Sv s) (nX jX : ℕ) (hok : (powLR (mkCtx N S B W) nX jX Lg Sv).ok = true) :
    Encl (mkCtx N S B W) (powLR (mkCtx N S B W) nX jX Lg Sv) (fun t => Real.exp (-(s t / 2) * l t)) := by
  have hokE : (powLR (mkCtx N S B W) nX jX Lg Sv).ok = ((expR (mkCtx N S B W) nX jX (neg (mkCtx N S B W)
      (mul (mkCtx N S B W) (smul (mkCtx N S B W) false (2 ^ (S - 1)) 0 Sv) Lg))).ok && Nat.ble 1 S) := rfl
  rw [hokE] at hok
  simp only [Bool.and_eq_true, Nat.ble_eq] at hok
  obtain ⟨hX, hS1⟩ := hok
  have h1 := expR_ok_arg hX
  have h2 : (mul (mkCtx N S B W) (smul (mkCtx N S B W) false (2 ^ (S - 1)) 0 Sv) Lg).ok = true := h1
  have hsm := smul_sound hg hS false (2 ^ (S - 1)) 0 (1 / 2)
    (by simp only [Bool.false_eq_true, if_false, half_eq hS1, sub_self, abs_zero]; positivity) (mul_ok h2).1
  have hm := mul_sound hg hsm hL h2
  have hn := neg_sound hm
  have hx := expR_sound hg hn nX jX hX
  have hx' : Encl (mkCtx N S B W) (powLR (mkCtx N S B W) nX jX Lg Sv)
      (fun t => Real.exp (-(1 / 2 * s t * l t))) := hx.of_fields rfl rfl rfl rfl
  refine hx'.congr (fun t _ => ?_)
  show Real.exp (-(1 / 2 * s t * l t)) = Real.exp (-(s t / 2) * l t)
  congr 1
  ring

/-! ## The model of the parameter on a cell -/

theorem digitsN_zero (W : ℕ) : ∀ n, digitsN W n 0 = List.replicate n 0
  | 0 => by simp [digitsN]
  | n + 1 => by rw [digitsN_succ, Nat.zero_mod, Nat.zero_div, digitsN_zero W n]; rfl

theorem digitsN_two {W : ℕ} (a b : ℕ) (ha : a < 2 ^ W) (hb : b < 2 ^ W) (n : ℕ) :
    digitsN W (n + 1 + 1) (a + b * 2 ^ W) = a :: b :: List.replicate n 0 := by
  rw [digitsN_succ, digitsN_succ, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos W), Nat.div_eq_of_lt ha, Nat.zero_add,
    Nat.mod_eq_of_lt hb, Nat.div_eq_of_lt hb, digitsN_zero]

theorem zipWith_sub_zero (n : ℕ) :
    List.zipWith (fun (p q : ℕ) => (p : ℤ) - (q : ℤ)) (List.replicate n 0) (List.replicate n 0) =
      List.replicate n 0 := by
  induction n with
  | zero => rfl
  | succ n _ => simp [List.replicate_succ]

/-- The polynomial of the data `a + b 2^W` is `a + b t`. -/
theorem evalZ_affine (W n a b : ℕ) (ha : a < 2 ^ W) (hb : b < 2 ^ W) (t : ℝ) :
    evalZ (pqCoeffs W (n + 1 + 1) (a + b * 2 ^ W) 0) t = a + b * t := by
  rw [pqCoeffs, digitsN_two a b ha hb, digitsN_zero]
  simp only [List.replicate_succ, List.zipWith_cons_cons, zipWith_sub_zero, evalZ, List.map_cons,
    List.map_replicate, horner, Int.cast_zero, horner_replicate_zero, Int.cast_natCast,
    Nat.cast_zero, sub_zero, mul_zero, add_zero]
  ring

/-- A model with the coefficients `M` and `R` encloses every affine function whose coefficients are
within one unit of `M 2^-S` and `R 2^-S`. -/
theorem affine_sound {n : ℕ} (hg : Good (n + 1) S B W) (M R : ℕ) (hM : M < 2 ^ W) (hR : R < 2 ^ W)
    (mid rad : ℝ) (h1 : |mid - (M : ℝ) / 2 ^ S| ≤ 1 / 2 ^ S) (h2 : |rad - (R : ℝ) / 2 ^ S| ≤ 1 / 2 ^ S)
    (hok : (ofPQ (mkCtx (n + 1) S B W) (M + R * 2 ^ W) 0 0).ok = true) :
    Encl (mkCtx (n + 1) S B W) (widen (ofPQ (mkCtx (n + 1) S B W) (M + R * 2 ^ W) 0 0) 2)
      (fun t => mid + rad * t) := by
  refine widen_sound 2 (ofPQ_sound hg (M + R * 2 ^ W) 0 0 hok) (fun t ht => ?_)
  rw [evalZ_affine W n M R hM hR t]
  simp only [mk_S]
  have hta : |t| ≤ 1 := abs_le.mpr ⟨ht.1, ht.2⟩
  have hD : (0 : ℝ) < 2 ^ S := by positivity
  have key : mid + rad * t - ((M : ℝ) + R * t) / 2 ^ S =
      (mid - (M : ℝ) / 2 ^ S) + (rad - (R : ℝ) / 2 ^ S) * t := by ring
  have hbt : |(rad - (R : ℝ) / 2 ^ S) * t| ≤ 1 / 2 ^ S := by
    rw [abs_mul]
    calc |rad - (R : ℝ) / 2 ^ S| * |t| ≤ (1 / 2 ^ S) * 1 :=
          mul_le_mul h2 hta (abs_nonneg _) (by positivity)
      _ = 1 / 2 ^ S := mul_one _
  have ha := abs_le.mp h1
  have hb := abs_le.mp hbt
  have h2D : ((2 : ℕ) : ℝ) / 2 ^ S = 1 / 2 ^ S + 1 / 2 ^ S := by push_cast; ring
  rw [key, h2D, abs_le]
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

/-- The model of the parameter on the cell `[lo / den, hi / den]`. -/
theorem cellTM_sound (hg : Good N S B W) (hN : 1 ≤ N) (den lo hi : ℕ) (hlh : lo ≤ hi)
    (hok : (cellTM (mkCtx N S B W) den lo hi).ok = true) :
    Encl (mkCtx N S B W) (cellTM (mkCtx N S B W) den lo hi)
      (fun t => ((lo : ℝ) + hi) / (2 * den) + ((hi : ℝ) - lo) / (2 * den) * t) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hokE : (cellTM (mkCtx (n + 1) S B W) den lo hi).ok =
      ((ofPQ (mkCtx (n + 1) S B W) (ratMag (mkCtx (n + 1) S B W) (lo + hi) (2 * den) +
          ratMag (mkCtx (n + 1) S B W) (hi - lo) (2 * den) * 2 ^ W) 0 0).ok &&
        Nat.ble (ratMag (mkCtx (n + 1) S B W) (lo + hi) (2 * den)) (2 ^ W - 1) &&
        Nat.ble (ratMag (mkCtx (n + 1) S B W) (hi - lo) (2 * den)) (2 ^ W - 1)) := rfl
  rw [hokE] at hok
  simp only [Bool.and_eq_true, Nat.ble_eq] at hok
  obtain ⟨⟨hT, hMW⟩, hRW⟩ := hok
  have hW2 := Nat.two_pow_pos W
  have e1 := ratMag_err (N := n + 1) (S := S) (B := B) (W := W) (false, lo + hi, 2 * den)
  have e2 := ratMag_err (N := n + 1) (S := S) (B := B) (W := W) (false, hi - lo, 2 * den)
  simp only [qval, Bool.false_eq_true, if_false] at e1 e2
  push_cast at e1
  push_cast [Nat.cast_sub hlh] at e2
  have h := affine_sound hg _ _ (by omega) (by omega) _ _ e1 e2 hT
  exact h.of_fields rfl rfl rfl rfl

/-! ## The energy -/

/-- `Σ w exp(-(s/2) l)` over the pairs `(w, l)`. -/
noncomputable def energyR (s : ℝ) : List (ℕ × ℝ) → ℝ
  | [] => 0
  | x :: L => x.1 * Real.exp (-(s / 2) * x.2) + energyR s L

/-- The weights agree, and the model `x.2` encloses the number `y.2`. -/
def LogOk (c : Ctx) (x : ℕ × TM) (y : ℕ × ℝ) : Prop :=
  x.1 = y.1 ∧ (x.2.ok = true → Encl c x.2 (fun _ => y.2))

theorem energyTM_sound (hg : Good N S B W) (nX jX : ℕ) {Sv : TM} {s : ℝ → ℝ}
    (hS : Encl (mkCtx N S B W) Sv s) {Ls : List (ℕ × TM)} {ls : List (ℕ × ℝ)}
    (hL : List.Forall₂ (LogOk (mkCtx N S B W)) Ls ls)
    (hok : (energyTM (mkCtx N S B W) nX jX Sv Ls).ok = true) :
    Encl (mkCtx N S B W) (energyTM (mkCtx N S B W) nX jX Sv Ls) (fun t => energyR (s t) ls) := by
  induction hL with
  | nil => exact zero_sound
  | @cons x y L M hxy _ ih =>
    obtain ⟨hw, hx⟩ := hxy
    have hokE : (energyTM (mkCtx N S B W) nX jX Sv (x :: L)).ok =
        (add (mkCtx N S B W) (smul (mkCtx N S B W) false (x.1 * 2 ^ S) 0
          (powLR (mkCtx N S B W) nX jX x.2 Sv)) (energyTM (mkCtx N S B W) nX jX Sv L)).ok := rfl
    rw [hokE] at hok
    obtain ⟨h1, h2⟩ := add_ok hok
    have h3 := smul_ok h1
    have hp := powLR_sound hg (hx (powLR_ok h3).1) hS nX jX h3
    have hsm := smul_sound hg hp false (x.1 * 2 ^ S) 0 (x.1 : ℝ)
      (by
        have hD : (0 : ℝ) < 2 ^ S := by positivity
        have e : (((x.1 * 2 ^ S : ℕ) : ℝ)) / 2 ^ S = x.1 := by
          push_cast
          field_simp
        simp only [Bool.false_eq_true, if_false, e, sub_self, abs_zero]
        positivity) h1
    have ha := add_sound hsm (ih h2) hok
    have ha' : Encl (mkCtx N S B W) (energyTM (mkCtx N S B W) nX jX Sv (x :: L))
        (fun t => (x.1 : ℝ) * Real.exp (-(s t / 2) * y.2) + energyR (s t) M) := ha
    refine ha'.congr (fun t _ => ?_)
    show _ = (y.1 : ℝ) * Real.exp (-(s t / 2) * y.2) + energyR (s t) M
    rw [hw]

/-! ## The cells -/

/-- The polynomial of the cell `x = (lo, hi, v, e)` as a function of the parameter. -/
noncomputable def cellPoly (c : Ctx) (den : ℕ) (x : ℕ × ℕ × ℕ × ℕ) (s : ℝ) : ℝ :=
  evalZ (decode c x.2.2.1) ((2 * den * s - ((x.1 : ℝ) + x.2.1)) / ((x.2.1 : ℝ) - x.1)) / 2 ^ c.S

theorem cellOk_sound (hg : Good N S B W) (hN : 1 ≤ N) (nX jX : ℕ) {Ls : List (ℕ × TM)}
    {ls : List (ℕ × ℝ)} (hL : List.Forall₂ (LogOk (mkCtx N S B W)) Ls ls) (den : ℕ) (hden : 0 < den)
    (x : ℕ × ℕ × ℕ × ℕ) (h : cellOk (mkCtx N S B W) nX jX Ls den x = true) (s : ℝ)
    (h1 : (x.1 : ℝ) / den ≤ s) (h2 : s ≤ (x.2.1 : ℝ) / den) :
    |energyR s ls - cellPoly (mkCtx N S B W) den x s| ≤ (x.2.2.2 : ℝ) / 2 ^ S := by
  obtain ⟨lo, hi, v, e⟩ := x
  have hE : cellOk (mkCtx N S B W) nX jX Ls den (lo, hi, v, e) =
      ((cellTM (mkCtx N S B W) den lo hi).ok &&
        (energyTM (mkCtx N S B W) nX jX (cellTM (mkCtx N S B W) den lo hi) Ls).ok && Nat.blt lo hi &&
        Nat.beq (energyTM (mkCtx N S B W) nX jX (cellTM (mkCtx N S B W) den lo hi) Ls).v v &&
        Nat.ble (energyTM (mkCtx N S B W) nX jX (cellTM (mkCtx N S B W) den lo hi) Ls).e e) := rfl
  rw [hE] at h
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨hsv, hok⟩, hlh⟩, hv⟩, he⟩ := h
  have hlh' : (lo : ℝ) < hi := by exact_mod_cast hlh
  have hden' : (0 : ℝ) < den := by exact_mod_cast hden
  have hne : (hi : ℝ) - lo ≠ 0 := ne_of_gt (by linarith)
  have hdne : (den : ℝ) ≠ 0 := ne_of_gt hden'
  have hT := energyTM_sound hg nX jX (cellTM_sound hg hN den lo hi hlh.le hsv) hL hok
  simp only at h1 h2
  have ht1 : (-1 : ℝ) ≤ (2 * den * s - ((lo : ℝ) + hi)) / ((hi : ℝ) - lo) := by
    rw [le_div_iff₀ (by linarith)]
    rw [div_le_iff₀ hden'] at h1
    linarith
  have ht2 : (2 * den * s - ((lo : ℝ) + hi)) / ((hi : ℝ) - lo) ≤ 1 := by
    rw [div_le_iff₀ (by linarith)]
    rw [le_div_iff₀ hden'] at h2
    linarith
  have hX := hT.export hg _ ⟨ht1, ht2⟩
  simp only [poly, err, mk_S] at hX
  rw [hv] at hX
  have hs : ((lo : ℝ) + hi) / (2 * den) +
      ((hi : ℝ) - lo) / (2 * den) * ((2 * den * s - ((lo : ℝ) + hi)) / ((hi : ℝ) - lo)) = s := by
    field_simp
    ring
  rw [hs] at hX
  refine hX.trans ?_
  exact div_le_div_of_nonneg_right (by exact_mod_cast he) (by positivity)

/-- **Taylor models on cells.** If the checker accepts the list, then on every cell of the list the
function `energyR` differs from the polynomial of the cell by at most the error of the cell. -/
theorem cellsOk_sound (hg : Good N S B W) (hN : 1 ≤ N) (nX jX : ℕ) {Ls : List (ℕ × TM)}
    {ls : List (ℕ × ℝ)} (hL : List.Forall₂ (LogOk (mkCtx N S B W)) Ls ls) (den : ℕ) (hden : 0 < den) :
    ∀ (cells : List (ℕ × ℕ × ℕ × ℕ)), cellsOk (mkCtx N S B W) nX jX Ls den cells = true →
      ∀ x ∈ cells, ∀ s : ℝ, (x.1 : ℝ) / den ≤ s → s ≤ (x.2.1 : ℝ) / den →
        |energyR s ls - cellPoly (mkCtx N S B W) den x s| ≤ (x.2.2.2 : ℝ) / 2 ^ S
  | [], _, x, hx => by simp at hx
  | y :: L, h, x, hx => by
    have e : cellsOk (mkCtx N S B W) nX jX Ls den (y :: L) =
        (cellOk (mkCtx N S B W) nX jX Ls den y && cellsOk (mkCtx N S B W) nX jX Ls den L) := rfl
    rw [e] at h
    simp only [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact cellOk_sound hg hN nX jX hL den hden x h.1
    · exact cellsOk_sound hg hN nX jX hL den hden L h.2 x hx

theorem errsBelow_sound (E : ℕ) : ∀ (cells : List (ℕ × ℕ × ℕ × ℕ)), errsBelow E cells = true →
    ∀ x ∈ cells, x.2.2.2 ≤ E
  | [], _, x, hx => by simp at hx
  | y :: L, h, x, hx => by
    have e : errsBelow E (y :: L) = (Nat.ble y.2.2.2 E && errsBelow E L) := rfl
    rw [e] at h
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact errsBelow_sound E L h.2 x hx

theorem mem_pairs : ∀ (cells : List (ℕ × ℕ × ℕ × ℕ)) (p : ℕ × ℕ), p ∈ pairs cells →
    ∃ x ∈ cells, p = (x.1, x.2.1)
  | [], p, hp => by simp [pairs] at hp
  | y :: L, p, hp => by
    have e : pairs (y :: L) = (y.1, y.2.1) :: pairs L := rfl
    rw [e] at hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨y, List.mem_cons_self .., rfl⟩
    · obtain ⟨x, hx, rfl⟩ := mem_pairs L p hp
      exact ⟨x, List.mem_cons_of_mem _ hx, rfl⟩

end CAP.TaylorModel
