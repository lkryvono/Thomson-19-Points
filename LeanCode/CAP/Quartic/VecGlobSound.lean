module

public import CAP.Quartic.VecGlob

/-! # Soundness of the test of all points -/

@[expose] public section
namespace CAP.Quartic.V
open Finset CAP CAP.Slab.K CAP.Quartic.K CAP.Quartic

/-! ### Linear and cubic forms -/
/-- the coefficients of the forms number `k` -/
noncomputable def lA (D : Gn) (U : Ug) (k a : ℕ) : ℤ := (la D U k a : ℤ) - 2 ^ (U.uA - 1)
noncomputable def cC (D : Gn) (U : Ug) (k a b c : ℕ) : ℤ := (slot U.uC D.C (10660 * k + t3 a b c) : ℤ) - 2 ^ (U.uC - 1)
/-- the entries of the products of the forms number `k` that the test computes -/
noncomputable def lz (D : Gn) (U : Ug) (k a b c d : ℕ) : ℤ :=
  (if b ≤ c ∧ c ≤ d then lA D U k a * cC D U k b c d else 0) + (if a ≤ c ∧ c ≤ d then lA D U k b * cC D U k a c d else 0) + (if b ≤ d then lA D U k c * cC D U k a b d else 0) +
    if b ≤ c then lA D U k d * cC D U k a b c else 0
section
variable {D : Gn} {U : Ug}
theorem hf_eq (u : ℕ) : (hf u : ℤ) = 2 ^ (u - 1) := by show ((2 ^ (u - 1) : ℕ) : ℤ) = _; push_cast; rfl
theorem lr_eq (k s : ℕ) : (lr D U k s : ℤ) = ∑ d ∈ range 39, (lA D U k d + 2 ^ (U.uA - 1)) * 2 ^ (96 * s * d) := by
  unfold lr; rw [sv_eq]; push_cast; exact sum_congr rfl fun d _ => by unfold lA; ring
theorem from_eq {s b : ℕ} (hb : b ≤ 39) (f : ℕ → ℤ) : ∑ d ∈ range 39, (if b ≤ d then f d else 0) * (2 : ℤ) ^ (96 * s * d) = (∑ e ∈ range (39 - b), f (b + e) * 2 ^ (96 * s * e)) * 2 ^ (96 * s * b) := by
  have : ∀ d ∈ range 39, (if b ≤ d then f d else 0) * (2 : ℤ) ^ (96 * s * d) = if b ≤ d then f d * 2 ^ (96 * s * d) else 0 := fun d _ => by split_ifs <;> simp
  rw [sum_congr rfl this, sum_from hb fun d => f d * 2 ^ (96 * s * d), sum_mul]
  exact sum_congr rfl fun e _ => by rw [mul_assoc (f (b + e)), ← pow_add]; congr 2; ring
theorem cr_eq {k s a b : ℕ} (hb : b ≤ 39) : (cr D U k s a b : ℤ) = ∑ d ∈ range 39, (if b ≤ d then cC D U k a b d + 2 ^ (U.uC - 1) else 0) * 2 ^ (96 * s * d) := by
  rw [from_eq hb]; unfold cr
  rw [show ∀ x : ℕ, Nat.shiftLeft x (Nat.mul (Nat.mul 96 s) b) = x * 2 ^ (96 * s * b) from fun x => Nat.shiftLeft_eq _ _, sv_eq]
  push_cast
  congr 1
  refine sum_congr rfl fun e _ => ?_
  unfold cC; rw [sub_add_cancel]; rfl
theorem jo_eq {s b : ℕ} (hs : 0 < s) (hb : b ≤ 39) : (jo s b : ℤ) = ∑ d ∈ range 39, (if b ≤ d then 1 else 0) * 2 ^ (96 * s * d) := by
  rw [from_eq hb fun _ => 1]; unfold jo
  rw [show ∀ x : ℕ, Nat.shiftLeft x (Nat.mul (Nat.mul 96 s) b) = x * 2 ^ (96 * s * b) from fun x => Nat.shiftLeft_eq _ _, on_eq (by omega)]
  push_cast
  congr 1
  exact sum_congr rfl fun e _ => (one_mul _).symm
theorem cf_eq {k a : ℕ} : (cf D U k a : ℤ) = V2 96 39 fun c d => if a ≤ c ∧ c ≤ d then cC D U k a c d + 2 ^ (U.uC - 1) else 0 := by
  unfold cf V2; rw [sn_eq]; push_cast
  refine sum_congr rfl fun c hc => ?_
  have hc := mem_range.mp hc
  rw [cond_blt]
  by_cases q : c < a
  · rw [if_pos q]; symm
    refine (sum_congr rfl fun d _ => ?_).trans sum_const_zero
    rw [if_neg fun r => absurd r.1 (not_le.mpr q), zero_mul]
  · rw [if_neg q, show ∀ x : ℕ, Nat.shiftLeft x (Nat.mul 3744 c) = x * 2 ^ (96 * (39 * c)) from fun x => by rw [show Nat.mul 3744 c = 96 * (39 * c) by show 3744 * c = _; ring]; exact Nat.shiftLeft_eq _ _]
    push_cast
    rw [cr_eq hc.le, sum_mul]
    refine sum_congr rfl fun d _ => ?_
    by_cases r : c ≤ d
    · rw [if_pos r, if_pos ⟨not_lt.mp q, r⟩, mul_assoc, ← pow_add]; congr 2; ring
    · rw [if_neg r, if_neg fun z => r z.2]; simp
/-- **Linear times cubic forms.** -/
theorem lp_lm {a b : ℕ} (hb : b < 39) : (lp D U a b : ℤ) - lm D U a b = V2 96 39 fun c d => ∑ k ∈ range 3, lz D U k a b c d := by
  unfold lp lm
  simp only [Nat.add_eq, Nat.mul_eq]
  rw [sn_eq, sn_eq]
  push_cast
  have o1 : (on 96 1 39 : ℤ) = ∑ d ∈ range 39, 1 * 2 ^ (96 * d) := on1 (by norm_num)
  have on' : (on 96 39 39 : ℤ) = ∑ d ∈ range 39, 1 * 2 ^ (96 * 39 * d) := onn (by norm_num)
  have l1 : ∀ k, (lr D U k 1 : ℤ) = ∑ d ∈ range 39, (lA D U k d + 2 ^ (U.uA - 1)) * 2 ^ (96 * d) := fun k => by rw [lr_eq]
  have c1 : ∀ k, (cr D U k 1 a b : ℤ) = ∑ d ∈ range 39, (if b ≤ d then cC D U k a b d + 2 ^ (U.uC - 1) else 0) * 2 ^ (96 * d) := fun k => by rw [cr_eq hb.le]
  have j1 : (jo 1 b : ℤ) = ∑ d ∈ range 39, (if b ≤ d then 1 else 0) * 2 ^ (96 * d) := by rw [jo_eq (by norm_num) hb.le]
  have la' : ∀ k x, (la D U k x : ℤ) = lA D U k x + 2 ^ (U.uA - 1) := fun k x => by unfold lA; ring
  have t : ∀ k, (la D U k a : ℤ) * cf D U k b + la D U k b * cf D U k a + (lr D U k 39 * cr D U k 1 a b + cr D U k 39 a b * lr D U k 1) =
      V2 96 39 fun c d => (lA D U k a + 2 ^ (U.uA - 1)) * (if b ≤ c ∧ c ≤ d then cC D U k b c d + 2 ^ (U.uC - 1) else 0) + (lA D U k b + 2 ^ (U.uA - 1)) * (if a ≤ c ∧ c ≤ d then cC D U k a c d + 2 ^ (U.uC - 1) else 0) +
        ((lA D U k c + 2 ^ (U.uA - 1)) * (if b ≤ d then cC D U k a b d + 2 ^ (U.uC - 1) else 0) + (if b ≤ c then cC D U k a b c + 2 ^ (U.uC - 1) else 0) * (lA D U k d + 2 ^ (U.uA - 1))) := fun k => by
    rw [la', la', cf_eq, cf_eq, lr_eq k 39, c1, cr_eq hb.le, l1, V2_smul, V2_smul, V2_mul, V2_mul, V2_add, V2_add, V2_add]
  have m : ∀ k, (hf U.uA : ℤ) * (cf D U k a + cf D U k b + (on 96 39 39 * cr D U k 1 a b + cr D U k 39 a b * on 96 1 39)) +
      hf U.uC * (la D U k a * sel 96 39 b + la D U k b * sel 96 39 a + (lr D U k 39 * jo 1 b + jo 39 b * lr D U k 1)) =
      V2 96 39 fun c d => 2 ^ (U.uA - 1) * ((if a ≤ c ∧ c ≤ d then cC D U k a c d + 2 ^ (U.uC - 1) else 0) + (if b ≤ c ∧ c ≤ d then cC D U k b c d + 2 ^ (U.uC - 1) else 0) +
          (1 * (if b ≤ d then cC D U k a b d + 2 ^ (U.uC - 1) else 0) + (if b ≤ c then cC D U k a b c + 2 ^ (U.uC - 1) else 0) * 1)) +
        2 ^ (U.uC - 1) * ((lA D U k a + 2 ^ (U.uA - 1)) * (if b ≤ c ∧ c ≤ d then 1 else 0) + (lA D U k b + 2 ^ (U.uA - 1)) * (if a ≤ c ∧ c ≤ d then 1 else 0) +
          ((lA D U k c + 2 ^ (U.uA - 1)) * (if b ≤ d then 1 else 0) + (if b ≤ c then 1 else 0) * (lA D U k d + 2 ^ (U.uA - 1)))) := fun k => by
    rw [hf_eq, hf_eq, la', la', cf_eq, cf_eq, lr_eq k 39, c1, cr_eq hb.le, l1, on', o1, sel_V2 (by norm_num), sel_V2 (by norm_num), j1, jo_eq (by norm_num) hb.le, V2_mul, V2_mul, V2_mul, V2_mul]
    simp only [V2_smul, V2_add]
  have q : (hf U.uA : ℤ) * hf U.uC * 3 * (sel 96 39 a + sel 96 39 b + (on 96 39 39 * jo 1 b + jo 39 b * on 96 1 39)) =
      V2 96 39 fun c d => ∑ _k ∈ range 3, 2 ^ (U.uA - 1) * 2 ^ (U.uC - 1) * ((if a ≤ c ∧ c ≤ d then 1 else 0) + (if b ≤ c ∧ c ≤ d then 1 else 0) + (1 * (if b ≤ d then 1 else 0) + (if b ≤ c then 1 else 0) * 1)) := by
    rw [hf_eq, hf_eq, sel_V2 (by norm_num), sel_V2 (by norm_num), on', o1, j1, jo_eq (by norm_num) hb.le, V2_mul, V2_mul, V2_add, V2_add, V2_add, V2_smul]
    exact V2_congr fun c _ d _ => by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  rw [sum_congr rfl fun k _ => t k, sum_congr rfl fun k _ => m k, V2_sum, V2_sum,
    show (3 : ℤ) * (hf U.uA * hf U.uC) * (sel 96 39 a + sel 96 39 b + (on 96 39 39 * jo 1 b + jo 39 b * on 96 1 39)) = hf U.uA * hf U.uC * 3 * (sel 96 39 a + sel 96 39 b + (on 96 39 39 * jo 1 b + jo 39 b * on 96 1 39)) by ring, q, V2_add, V2_sub]
  refine V2_congr fun c _ d _ => ?_
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  unfold lz
  split_ifs <;> ring
theorem lz_abs (hA : 0 < U.uA) (hC : 0 < U.uC) (a b c d : ℕ) : |∑ k ∈ range 3, lz D U k a b c d| ≤ 12 * (2 ^ (U.uA - 1) * 2 ^ (U.uC - 1)) := by
  have p : (0 : ℤ) ≤ 2 ^ (U.uA - 1) * 2 ^ (U.uC - 1) := by positivity
  have one : ∀ (q : Prop) [Decidable q] (k x u v w : ℕ), |(if q then lA D U k x * cC D U k u v w else 0)| ≤ 2 ^ (U.uA - 1) * 2 ^ (U.uC - 1) := fun q _ k x u v w => by
    split_ifs
    · rw [abs_mul]; exact mul_le_mul (lane_abs hA _ _) (lane_abs hC _ _) (abs_nonneg _) (by positivity)
    · rw [abs_zero]; exact p
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _k ∈ range 3, 4 * ((2 : ℤ) ^ (U.uA - 1) * 2 ^ (U.uC - 1)) := sum_le_sum fun k _ => by
        unfold lz
        refine (abs_add_le _ _).trans ?_
        have h1 := abs_add_le ((if b ≤ c ∧ c ≤ d then lA D U k a * cC D U k b c d else 0) + (if a ≤ c ∧ c ≤ d then lA D U k b * cC D U k a c d else 0)) (if b ≤ d then lA D U k c * cC D U k a b d else 0)
        have h2 := abs_add_le (if b ≤ c ∧ c ≤ d then lA D U k a * cC D U k b c d else 0) (if a ≤ c ∧ c ≤ d then lA D U k b * cC D U k a c d else 0)
        have := one (b ≤ c ∧ c ≤ d) k a b c d
        have := one (a ≤ c ∧ c ≤ d) k b a c d
        have := one (b ≤ d) k c a b d
        have := one (b ≤ c) k d a b c
        linarith
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-! ### The polynomials -/
/-- the coefficients of all polynomials minus the bound, as the test computes them -/
noncomputable def tT (D : Gn) (a b c d : ℕ) : ℤ :=
  ∑ j ∈ range 19, ∑ i ∈ range j, ent (fun c' d' => pe (pn D.P i j) (nx i j a) (nx i j b) c' d') i j a b c d - if b = 0 ∧ c = 0 ∧ d = 0 then (D.E : ℤ) else 0
theorem gn_le {i j x y : ℕ} (h : i < j) (hx : x ≤ y) : gn i j x ≤ gn i j y := by
  rcases hx.eq_or_lt with rfl | hx
  · exact le_rfl
  · exact (gn_mono h hx).le
theorem ent_sel {i j a b c d : ℕ} (h : i < j) (hj : j < 19) (hb : b < 39) (hc : c < 39) (hd : d < 39) (g : ℕ → ℕ → ℤ) (q : ¬(b ≤ c ∧ c ≤ d)) : ent g i j a b c d = 0 := by
  unfold ent; refine if_neg fun z => q ?_
  have E := emb_nm (n := 39) h (by omega)
  have e1 := E.gl b hb z.2.1
  have e2 := E.gl c hc (lt_of_le_of_lt z.2.2.2.2 z.2.2.1)
  have e3 := E.gl d hd z.2.2.1
  rw [← e1, ← e2, ← e3]
  exact ⟨gn_le h z.2.2.2.1, gn_le h z.2.2.2.2⟩
theorem tP_tO {a b : ℕ} (hab : a ≤ b) (hb : b < 39) :
    (tP D.P a b : ℤ) - (off * tO a b + if b = 0 then (D.E : ℤ) else 0) = V2 96 39 fun c d => if b ≤ c ∧ c ≤ d then tT D a b c d else 0 := by
  have z : ∀ (g : ℕ → ℕ → ℕ) i j, ¬(nx i j a < 5 ∧ nx i j b < 5) → pr2 g i j (nx i j a) (nx i j b) = 0 := fun g i j q => by
    unfold pr2
    have : (and (Nat.blt (nx i j a) 5) (Nat.blt (nx i j b) 5)) = false := by rw [← Bool.not_eq_true]; exact fun r => q ⟨blt_iff.mp (and_iff.mp r).1, blt_iff.mp (and_iff.mp r).2⟩
    rw [this]; rfl
  unfold tP tO
  rw [ps_eq hab hb fun i j _ _ q => z _ i j q, ps_eq hab hb fun i j _ _ q => z _ i j q]
  push_cast
  have e : ∀ j ∈ range 19, ∀ i ∈ range j, (pr2 (fun c d => slot 48 (pn D.P i j) (Nat.add (Nat.add (om (nx i j a)) (om (nx i j b))) (Nat.add (om c) (om d)))) i j (nx i j a) (nx i j b) : ℤ) -
      off * pr2 (fun _ _ => 1) i j (nx i j a) (nx i j b) = V2 96 39 (ent (fun c' d' => pe (pn D.P i j) (nx i j a) (nx i j b) c' d') i j a b) := fun j hj i hi => by
    have hi := mem_range.mp hi
    have hj := mem_range.mp hj
    rw [pr2_eq hi hj, pr2_eq hi hj, V2_smul, V2_sub]
    refine V2_congr fun c _ d _ => ?_
    unfold ent
    split_ifs
    · beta_reduce; unfold pe; rw [rd_eq]; push_cast; ring
    · ring
  have e0 : (if b = 0 then (D.E : ℤ) else 0) = V2 96 39 fun c d => if b = 0 ∧ c = 0 ∧ d = 0 then (D.E : ℤ) else 0 := by
    unfold V2
    by_cases q : b = 0
    · rw [if_pos q, sum_eq_single 0, sum_eq_single 0]
      · beta_reduce; rw [if_pos ⟨q, rfl, rfl⟩]; simp
      · exact fun d _ hd => by beta_reduce; rw [if_neg fun r => hd r.2.2, zero_mul]
      · exact fun r => absurd (mem_range.mpr (by norm_num)) r
      · exact fun c _ hc => sum_eq_zero fun d _ => by beta_reduce; rw [if_neg fun r => hc r.2.1, zero_mul]
      · exact fun r => absurd (mem_range.mpr (by norm_num)) r
    · rw [if_neg q]; symm
      exact sum_eq_zero fun c _ => sum_eq_zero fun d _ => by beta_reduce; rw [if_neg fun r => q r.1, zero_mul]
  rw [← sub_sub, mul_sum, ← sum_sub_distrib]
  have e1 : ∀ j ∈ range 19, (∑ i ∈ range j, (pr2 (fun c d => slot 48 (pn D.P i j) (Nat.add (Nat.add (om (nx i j a)) (om (nx i j b))) (Nat.add (om c) (om d)))) i j (nx i j a) (nx i j b) : ℤ)) -
      off * ∑ i ∈ range j, (pr2 (fun _ _ => 1) i j (nx i j a) (nx i j b) : ℤ) = V2 96 39 fun c d => ∑ i ∈ range j, ent (fun c' d' => pe (pn D.P i j) (nx i j a) (nx i j b) c' d') i j a b c d := fun j hj => by
    rw [mul_sum, ← sum_sub_distrib, sum_congr rfl (e j hj), V2_sum]
  rw [sum_congr rfl e1, V2_sum, e0, V2_sub]
  refine V2_congr fun c hc d hd => ?_
  by_cases q : b ≤ c ∧ c ≤ d
  · rw [if_pos q]; rfl
  · rw [if_neg q, if_neg fun r => q (by omega), sub_zero]
    exact sum_eq_zero fun j hj => sum_eq_zero fun i hi => ent_sel (mem_range.mp hi) (mem_range.mp hj) hb hc hd _ q
theorem pe_abs (P a b c d : ℕ) : |pe P a b c d| ≤ 2 ^ 47 := by unfold pe; rw [rd_eq, off_eq]; exact lane_abs (u := 48) (by norm_num) _ _
theorem tT_abs (a b c d : ℕ) : |tT D a b c d| ≤ ((171 * off + D.E : ℕ) : ℤ) := by
  unfold tT
  refine (abs_sub _ _).trans ?_
  push_cast; rw [off_eq]
  refine add_le_add ?_ (by split_ifs <;> simp)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ j ∈ range 19, ∑ _i ∈ range j, (2 : ℤ) ^ 47 := sum_le_sum fun j _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by
        unfold ent; split_ifs
        · exact pe_abs _ _ _ _ _
        · rw [abs_zero]; positivity)
    _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]; decide
/-- for ordered indices these are the coefficients of the polynomials -/
theorem tT_eq {a b c d : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ d) (hd : d < 39) : tT D a b c d = ∑ j ∈ range 19, ∑ i ∈ range j, ex D.P i j a b c d - if d = 0 then (D.E : ℤ) else 0 := by
  unfold tT
  rw [if_congr (show (b = 0 ∧ c = 0 ∧ d = 0) ↔ d = 0 by omega) rfl rfl]
  congr 1
  refine sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
  have hi := mem_range.mp hi
  have hj := mem_range.mp hj
  have E := emb_nm (n := 39) hi (by omega)
  have mono : ∀ {x y : ℕ}, x ≤ y → y < 39 → nx i j x < 5 → nx i j y < 5 → nx i j x ≤ nx i j y := fun {x y} p q r s => by
    by_contra w
    have := gn_mono (x := nx i j y) (y := nx i j x) hi (not_le.mp w)
    rw [nx_eq, nx_eq, E.gl x (by omega) r, E.gl y q s] at this; omega
  unfold ent
  by_cases q : nx i j a < 5 ∧ nx i j b < 5 ∧ nx i j c < 5 ∧ nx i j d < 5
  · rw [if_pos ⟨q.1, q.2.1, q.2.2.2, mono h2 (by omega) q.2.1 q.2.2.1, mono h3 hd q.2.2.1 q.2.2.2⟩]
    show _ = (cond (and (and (Nat.blt (nm (i + 1) (j + 1) a) 5) (Nat.blt (nm (i + 1) (j + 1) b) 5)) (and (Nat.blt (nm (i + 1) (j + 1) c) 5) (Nat.blt (nm (i + 1) (j + 1) d) 5)))
      (pe (pn D.P i j) (nm (i + 1) (j + 1) a) (nm (i + 1) (j + 1) b) (nm (i + 1) (j + 1) c) (nm (i + 1) (j + 1) d)) (of 0) : ℤ)
    rw [cond4, if_pos (show nm (i + 1) (j + 1) a < 5 ∧ nm (i + 1) (j + 1) b < 5 ∧ nm (i + 1) (j + 1) c < 5 ∧ nm (i + 1) (j + 1) d < 5 from q)]; rfl
  · rw [if_neg fun z => q ⟨z.1, z.2.1, lt_of_le_of_lt z.2.2.2.2 z.2.2.1, z.2.2.1⟩, ex_zero q]
end
end CAP.Quartic.V
