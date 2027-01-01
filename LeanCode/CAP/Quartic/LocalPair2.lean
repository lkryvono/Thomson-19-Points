module

public import CAP.Quartic.LocalPair

/-! # The energy of a pair is above its polynomial -/

@[expose] public section
namespace CAP.Quartic.V
open Finset CAP CAP.Slab.K CAP.Quartic.K CAP.Quartic
open CAP.Slab (V)
open scoped RealInnerProductSpace

/-! ### The relation of the distance -/
/-- search in a list of real numbers -/
noncomputable def lkr (l : List (ℕ × ℝ)) (k : ℕ) : ℝ := List.rec (motive := fun _ => ℝ) 0 (fun x _ r => cond (Nat.beq x.1 k) x.2 r) l
theorem lk_near {e : ℝ} (he : 0 ≤ e) : ∀ {l : List (ℕ × ℤ)} {l' : List (ℕ × ℝ)}, List.Forall₂ (fun x y => x.1 = y.1 ∧ |(x.2 : ℝ) - y.2| ≤ e) l l' → ∀ k, |(lk l k : ℝ) - lkr l' k| ≤ e
  | _, _, .nil, k => by show |((of 0 : ℤ) : ℝ) - 0| ≤ e; rw [Slab.K.of_eq]; simpa using he
  | x :: l, y :: l', .cons h t, k => by
    show |((cond (Nat.beq x.1 k) x.2 (lk l k) : ℤ) : ℝ) - cond (Nat.beq y.1 k) y.2 (lkr l' k)| ≤ e
    rw [cond_beq, cond_beq, ← h.1]
    split_ifs
    · exact h.2
    · exact lk_near he t k
section
variable {D : Chart} {Y : ℕ → V}
/-- the relation with exact numbers, unit `2^-40` -/
noncomputable def l6 (D : Chart) (i j : ℕ) : List (ℕ × ℝ) :=
  [(11, 4 * 2 ^ 40 * wf D i j 0 0), (12, 4 * 2 ^ 40 * wf D i j 0 1), (19, 4 * 2 ^ 40 * wf D i j 1 0), (20, 4 * 2 ^ 40 * wf D i j 1 1), (1, 16 * 2 ^ 40 * wf D i j 0 2), (2, 16 * 2 ^ 40 * wf D i j 1 2),
    (3, 16 * 2 ^ 40 * wf D i j 2 0), (4, 16 * 2 ^ 40 * wf D i j 2 1), (14, 2 * 2 ^ 40 * wf D i j 0 2), (22, 2 * 2 ^ 40 * wf D i j 1 2), (29, 2 * 2 ^ 40 * wf D i j 2 0), (37, 2 * 2 ^ 40 * wf D i j 2 1),
    (5, 8 * 2 ^ 40 * wf D i j 2 2), (6, 8 * 2 ^ 40 * wf D i j 2 2), (46, 1 * 2 ^ 40 * wf D i j 2 2), (7, 8 * ds D i j), (63, 2 ^ 40),
    (0, 64 * (ds D i j : ℝ) ^ 2 / 2 ^ 40 - 128 * 2 ^ 40 + 128 * 2 ^ 40 * wf D i j 2 2)]
theorem wr_near (hD : frmK D = true) {i j : ℕ} (hi : i < 19) (hj : j < 19) (c a b : ℕ) : |(wr D i j c a b : ℝ) - c * 2 ^ 40 * wf D i j a b| ≤ 1 := by
  have n1 := (fr_orth hD hi).1
  have n2 := (fr_orth hD hj).1
  have m0 : 0 < nr D i * nr D j := by exact_mod_cast mul_pos n1 n2
  have := dv_err (im (of (Nat.mul c p40)) (ww D i j a b)) m0
  refine le_of_eq_of_le (congrArg abs ?_) this
  show _ = (wr D i j c a b : ℝ) - _
  congr 1
  rw [im_eq, Slab.K.of_eq]
  unfold wf ww fr
  rw [i3_eq]; simp only [im_eq, sum_range_succ, range_zero, sum_empty, zero_add]
  have p4 : ((Nat.mul c p40 : ℕ) : ℤ) = (c : ℤ) * 2 ^ 40 := by show ((c * p40 : ℕ) : ℤ) = _; unfold p40; push_cast; norm_num
  rw [p4]; push_cast; field_simp
  norm_num; ring
theorem l6_near (hD : frmK D = true) {i j : ℕ} (hi : i < 19) (hj : j < 19) (a b : ℕ) : |(cv D i j 6 a b : ℝ) - lkr (l6 D i j) (8 * a + b)| ≤ 2 := by
  have w := fun c a b => (wr_near hD hi hj c a b).trans (by norm_num : (1 : ℝ) ≤ 2)
  have w' : ∀ (c a b : ℕ) (x : ℝ), (c : ℝ) = x → |(wr D i j c a b : ℝ) - x * 2 ^ 40 * wf D i j a b| ≤ 2 := fun c a b x h => by rw [← h]; exact w c a b
  have key : List.Forall₂ (fun (x : ℕ × ℤ) (y : ℕ × ℝ) => x.1 = y.1 ∧ |(x.2 : ℝ) - y.2| ≤ 2)
      [(11, wr D i j 4 0 0), (12, wr D i j 4 0 1), (19, wr D i j 4 1 0), (20, wr D i j 4 1 1), (1, wr D i j 16 0 2), (2, wr D i j 16 1 2), (3, wr D i j 16 2 0), (4, wr D i j 16 2 1),
      (14, wr D i j 2 0 2), (22, wr D i j 2 1 2), (29, wr D i j 2 2 0), (37, wr D i j 2 2 1), (5, wr D i j 8 2 2), (6, wr D i j 8 2 2), (46, wr D i j 1 2 2), (7, of (Nat.mul 8 (ds D i j))),
      (63, of p40), (0, ia (is (K.dv (of (Nat.mul 64 (Nat.mul (ds D i j) (ds D i j)))) p40) (of 140737488355328)) (wr D i j 128 2 2))] (l6 D i j) := by
    refine .cons ⟨rfl, w' _ _ _ _ (by norm_num)⟩ (.cons ⟨rfl, w' _ _ _ _ (by norm_num)⟩ (.cons ⟨rfl, w' _ _ _ _ (by norm_num)⟩ (.cons ⟨rfl, w' _ _ _ _ (by norm_num)⟩ (.cons ⟨rfl, w' _ _ _ _ (by norm_num)⟩
      (.cons ⟨rfl, w' _ _ _ _ (by norm_num)⟩ (.cons ⟨rfl, w' _ _ _ _ (by norm_num)⟩ (.cons ⟨rfl, w' _ _ _ _ (by norm_num)⟩ (.cons ⟨rfl, w' _ _ _ _ (by norm_num)⟩ (.cons ⟨rfl, w' _ _ _ _ (by norm_num)⟩
      (.cons ⟨rfl, w' _ _ _ _ (by norm_num)⟩ (.cons ⟨rfl, w' _ _ _ _ (by norm_num)⟩ (.cons ⟨rfl, w' _ _ _ _ (by norm_num)⟩ (.cons ⟨rfl, w' _ _ _ _ (by norm_num)⟩ (.cons ⟨rfl, w' _ _ _ _ (by norm_num)⟩
      (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, ?_⟩ .nil)))))))))))))))))
    · show |((of (8 * ds D i j) : ℤ) : ℝ) - 8 * ds D i j| ≤ 2; rw [Slab.K.of_eq]; push_cast; norm_num
    · show |((of p40 : ℤ) : ℝ) - 2 ^ 40| ≤ 2; rw [Slab.K.of_eq]; unfold p40; norm_num
    · have a := dv_err (of (Nat.mul 64 (Nat.mul (ds D i j) (ds D i j)))) (m := p40) (by unfold p40; norm_num)
      have b := wr_near hD hi hj 128 2 2
      show |((ia (is (K.dv (of (Nat.mul 64 (Nat.mul (ds D i j) (ds D i j)))) p40) (of 140737488355328)) (wr D i j 128 2 2) : ℤ) : ℝ) - (64 * (ds D i j : ℝ) ^ 2 / 2 ^ 40 - 128 * 2 ^ 40 + 128 * 2 ^ 40 * wf D i j 2 2)| ≤ 2
      have c : (((of (Nat.mul 64 (Nat.mul (ds D i j) (ds D i j))) : ℤ) : ℝ)) / (p40 : ℕ) = 64 * (ds D i j : ℝ) ^ 2 / 2 ^ 40 := by
        rw [Slab.K.of_eq, show Nat.mul 64 (Nat.mul (ds D i j) (ds D i j)) = 64 * (ds D i j * ds D i j) from rfl]; unfold p40; push_cast; norm_num; ring
      rw [c] at a
      have o : ((of 140737488355328 : ℤ) : ℝ) = 140737488355328 := by rw [Slab.K.of_eq]; norm_num
      rw [ia_eq, is_eq]
      push_cast at b ⊢
      rw [o]
      rw [abs_le] at a b ⊢
      constructor <;> linarith [a.1, a.2, b.1, b.2, show (128 : ℝ) * 2 ^ 40 = 140737488355328 by norm_num]
  exact lk_near (by norm_num) key (8 * a + b)
/-- **The relation of the distance is almost zero** for the rounded matrix. -/
theorem rel_small (hD : ChOk D) (h : InChart D Y) {i j : ℕ} (hij : i < j) (hj : j < 19) : |T2 8 (fun a b => (cv D i j 6 (min a b) (max a b) : ℝ)) (zl D Y i j)| ≤ 2 * (∑ a ∈ range 8, |zl D Y i j a|) ^ 2 := by
  have hi := hij.trans hj
  have near := T2_abs (n := 8) (A := fun a b => (cv D i j 6 (min a b) (max a b) : ℝ) - lkr (l6 D i j) (8 * min a b + max a b)) (m := 2) (fun a _ b _ => l6_near hD.fr hi hj _ _) (zl D Y i j)
  have z : T2 8 (fun a b => lkr (l6 D i j) (8 * min a b + max a b)) (zl D Y i j) = 0 := by
    have e : T2 8 (fun a b => lkr (l6 D i j) (8 * min a b + max a b)) (zl D Y i j) = 2 ^ 40 * 64 * (2 * ⟪Y i, Y j⟫ - 2 + ‖Y i - Y j‖ ^ 2) := by
      obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := zl_val (D := D) (Y := Y) i j
      unfold T2
      simp only [sum_range_succ, range_zero, sum_empty, zero_add]
      simp only [e0, e1, e2, e3, e4, e5, e6, e7]
      rw [inner_zt hD.fr hi hj]
      simp only [sum_range_succ, range_zero, sum_empty, zero_add]
      norm_num [lkr, l6, Nat.beq]
      ring
    have d2 : ‖Y i - Y j‖ ^ 2 = 2 - 2 * ⟪Y i, Y j⟫ := by rw [norm_sub_sq_real, h.unit i hi, h.unit j hj]; ring
    rw [e, d2]; ring
  have := T2_sub 8 (fun a b => (cv D i j 6 (min a b) (max a b) : ℝ)) (fun a b => lkr (l6 D i j) (8 * min a b + max a b)) (zl D Y i j)
  rw [z, sub_zero] at this
  rw [this]; exact near

/-! ### The conditions of a pair -/
/-- a stored matrix with the entries of the condition number `k` -/
theorem qz_cv {i j u X k k' : ℕ} (h : ∀ b < 8, ∀ a ≤ b, dv 8 u X k a b = cv D i j k' a b) (z : ℕ → ℝ) : qz 8 (dv 8 u X k) z = T2 8 (fun a b => (cv D i j k' (min a b) (max a b) : ℝ)) z := by
  unfold qz
  refine T2_congr (fun a ha b hb => ?_) z
  have e : dv 8 u X k a b = dv 8 u X k (min a b) (max a b) := by
    rcases le_total a b with c | c
    · rw [min_eq_left c, max_eq_right c]
    · rw [min_eq_right c, max_eq_left c]; unfold dv de; rw [tm_comm]
  rw [e, h _ (max_lt ha hb) _ min_le_max]
theorem nrm_ok : (al 8 fun b => al (Nat.succ b) fun a => and (ieq (rd 6 32 nrm (tm 8 0 a b)) (lk [(5, of 8), (45, of 1), (9, of 4), (18, of 4)] (8 * a + b)))
    (ieq (rd 6 32 nrm (tm 8 1 a b)) (lk [(6, of 8), (54, of 1), (27, of 4), (36, of 4)] (8 * a + b)))) = true := by decide +kernel
/-- the relations of the norms hold exactly -/
theorem norm_zero (hD : ChOk D) (h : InChart D Y) {i j : ℕ} (hij : i < j) (hj : j < 19) : qz 8 (dv 8 6 nrm 0) (zl D Y i j) = 0 ∧ qz 8 (dv 8 6 nrm 1) (zl D Y i j) = 0 := by
  have hi := hij.trans hj
  have t : ∀ b < 8, ∀ a ≤ b, dv 8 6 nrm 0 a b = cv D i j 4 a b ∧ dv 8 6 nrm 1 a b = cv D i j 5 a b := fun b hb a ha => by
    obtain ⟨p, q⟩ := and_iff.mp (al_iff.mp (al_iff.mp nrm_ok b hb) a (Nat.lt_succ_of_le ha))
    have p := ieq_iff.mp p
    have q := ieq_iff.mp q
    rw [rd_eq] at p q
    exact ⟨p, q⟩
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, -⟩ := zl_val (D := D) (Y := Y) i j
  have ni := norm_zt hD.fr hi (h.unit i hi)
  have nj := norm_zt hD.fr hj (h.unit j hj)
  constructor
  · rw [qz_cv (D := D) (i := i) (j := j) (k' := 4) fun b hb a ha => (t b hb a ha).1, cv_sum4]
    simp only [e0, e1, e2, e5, Slab.K.of_eq]
    push_cast
    linear_combination 64 * ni
  · rw [qz_cv (D := D) (i := i) (j := j) (k' := 5) fun b hb a ha => (t b hb a ha).2, cv_sum5]
    simp only [e0, e3, e4, e6, Slab.K.of_eq]
    push_cast
    linear_combination 64 * nj
/-- the four conditions are not negative -/
theorem conds_nonneg (hD : ChOk D) (h : InChart D Y) {i j : ℕ} (hij : i < j) (hj : j < 19) (t : lmK D i j = true) :
    0 ≤ T2 8 (fun a b => (cv D i j 0 (min a b) (max a b) : ℝ)) (zl D Y i j) ∧ 0 ≤ T2 8 (fun a b => (cv D i j 1 (min a b) (max a b) : ℝ)) (zl D Y i j) ∧
    0 ≤ T2 8 (fun a b => (cv D i j 2 (min a b) (max a b) : ℝ)) (zl D Y i j) ∧ 0 ≤ T2 8 (fun a b => (cv D i j 3 (min a b) (max a b) : ℝ)) (zl D Y i j) := by
  have hi19 := hij.trans hj
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := zl_val (D := D) (Y := Y) i j
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cv_sum0]
    simp only [e0, e1, e2, e3, e4, Slab.K.of_eq, nn_eq]
    push_cast
    have := u_two hD h hij hj
    unfold r2 at this
    rw [le_div_iff₀ (by norm_num)] at this
    linarith
  · obtain ⟨a, b, -⟩ := dist_range hij hj h t
    rw [cv_sum1]
    simp only [e0, e7, Slab.K.of_eq, nn_eq, ng_eq, im_eq, ia_eq]
    push_cast
    have p := mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)
    have e : (8192 : ℝ) ^ 2 * ((‖Y i - Y j‖ - ((ds D i j : ℝ) / 2 ^ 40 + (lo D i j : ℝ) / 8192)) * ((ds D i j : ℝ) / 2 ^ 40 + (hi D i j : ℝ) / 8192 - ‖Y i - Y j‖)) =
      (8192 * (‖Y i - Y j‖ - (ds D i j : ℝ) / 2 ^ 40) - lo D i j) * (hi D i j - 8192 * (‖Y i - Y j‖ - (ds D i j : ℝ) / 2 ^ 40)) := by ring
    have p := mul_nonneg (by norm_num : (0 : ℝ) ≤ 8192 ^ 2) p
    rw [e] at p
    refine p.trans (le_of_eq ?_); ring
  · rw [cv_sum2]
    simp only [e0, e1, e2, e5, Slab.K.of_eq]
    push_cast
    have := height hD h hi19
    linarith
  · rw [cv_sum3]
    simp only [e0, e3, e4, e6, Slab.K.of_eq]
    push_cast
    have := height hD h hj
    linarith
/-- **The polynomial of a pair lies below three times its energy**, up to a small error. -/
theorem pair_bound (hD : ChOk D) (h : InChart D Y) {U : Un} (hU : UOk U) {m c i j : ℕ} {P : Pn} (hij : i < j) (hj : j < 19) (t : pairA D U m c i j P = true) (hr : 0 < ‖Y i - Y j‖) {s : ℝ}
    (hs : s ^ 2 = 1 / (2 ^ 40 * 2 ^ U.e)) {W : ℝ} (hW : ∑ a ∈ range 8, |zl D Y i j a| ≤ W) :
    T4 5 (fun a b c d => (pe P.P a b c d : ℝ)) (zl D Y i j) / 2 ^ 40 ≤ 3 / ‖Y i - Y j‖ + (1 / 2 ^ 40 + 2 ^ U.t * s ^ 2 + 12 * s ^ 2 * 2 ^ U.s6 * 2 ^ m) * W ^ 4 := by
  obtain ⟨t1, t2⟩ := and_iff.mp t
  obtain ⟨tc, th'⟩ := and_iff.mp t1
  obtain ⟨t3, tv'⟩ := and_iff.mp t2
  obtain ⟨tl', tq⟩ := and_iff.mp t3
  set z := zl D Y i j with hz
  have z0 : z 0 = 1 := (zl_val i j).1
  have z7 : z 7 = 8 * (‖Y i - Y j‖ - ds D i j / 2 ^ 40) := (zl_val i j).2.2.2.2.2.2.2
  have f := pairV_form hU tv' z0 hs
  have cC : ∀ k < 4, ∀ b < 8, ∀ a ≤ b, dv 8 U.uC P.C k a b = cv D i j k a b := fun k hk b hb a ha => by
    have := ieq_iff.mp (al_iff.mp (and_iff.mp (al_iff.mp (al_iff.mp tc b hb) a (Nat.lt_succ_of_le ha))).1 k hk)
    rw [rd_eq] at this; rw [← this]; unfold dv de; rw [show Nat.pow 2 (Nat.pred U.uC) = 2 ^ (U.uC - 1) from rfl]; push_cast; rfl
  have cR : ∀ b < 8, ∀ a ≤ b, dv 8 48 P.R 0 a b = cv D i j 6 a b := fun b hb a ha => by
    have := ieq_iff.mp (and_iff.mp (al_iff.mp (al_iff.mp tc b hb) a (Nat.lt_succ_of_le ha))).2
    rw [rd_eq, off_eq] at this; rw [← this]; rfl
  obtain ⟨c0, c1, c2, c3⟩ := conds_nonneg hD h hij hj tl'
  rw [← qz_cv (cC 0 (by norm_num))] at c0
  rw [← qz_cv (cC 1 (by norm_num))] at c1
  rw [← qz_cv (cC 2 (by norm_num))] at c2
  rw [← qz_cv (cC 3 (by norm_num))] at c3
  obtain ⟨n0, n1⟩ := norm_zero hD h hij hj
  have rs := rel_small hD h hij hj
  rw [← qz_cv cR] at rs
  -- the multiplier of the relation
  have hH : |qz 8 (dv 8 48 P.H 2) z| ≤ 2 ^ m * (∑ a ∈ range 8, |z a|) ^ 2 := by
    refine T2_abs (fun a ha b hb => ?_) z
    have e : dv 8 48 P.H 2 a b = dv 8 48 P.H 2 (min a b) (max a b) := by
      rcases le_total a b with c | c
      · rw [min_eq_left c, max_eq_right c]
      · rw [min_eq_right c, max_eq_left c]; unfold dv de; rw [tm_comm]
    have := ble_iff.mp (al_iff.mp (al_iff.mp th' (max a b) (max_lt ha hb)) (min a b) (Nat.lt_succ_of_le min_le_max))
    rw [ab_eq, rd_eq, off_eq] at this
    have this : |(slot 48 P.H (tm 8 2 (min a b) (max a b)) : ℤ) - 2 ^ 47| ≤ ((2 ^ m : ℕ) : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast this
    rw [e]
    have : |((dv 8 48 P.H 2 (min a b) (max a b) : ℤ) : ℝ)| ≤ ((2 ^ m : ℕ) : ℝ) := by unfold dv de; exact_mod_cast this
    push_cast at this; exact this
  set Z := ∑ a ∈ range 8, |z a| with hZ
  have Z0 : 0 ≤ Z := sum_nonneg fun _ _ => abs_nonneg _
  have s0 : 0 ≤ s ^ 2 := sq_nonneg s
  have sm : ((pl P U).map fun y => 2 ^ y.2.2 * (qz 8 y.1 z * qz 8 y.2.1 z)).sum ≥ -(2 ^ U.s6 * (2 * Z ^ 2 * (2 ^ m * Z ^ 2))) := by
    unfold pl
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [n0, n1]
    have k0 := mul_nonneg c0 (kk_nonneg 8 U.uK P.K 0 z)
    have k1 := mul_nonneg c1 (kk_nonneg 8 U.uK P.K 1 z)
    have k2 := mul_nonneg c2 (kk_nonneg 8 U.uK P.K 2 z)
    have k3 := mul_nonneg c3 (kk_nonneg 8 U.uK P.K 3 z)
    have k0 := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ U.s0) k0
    have k1 := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ U.s1) k1
    have k2 := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ U.s2) k2
    have k3 := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ U.s3) k3
    have k6 : |qz 8 (dv 8 48 P.R 0) z * qz 8 (dv 8 48 P.H 2) z| ≤ 2 * Z ^ 2 * (2 ^ m * Z ^ 2) := by
      rw [abs_mul]; exact mul_le_mul rs hH (abs_nonneg _) (by positivity)
    have k6 := mul_le_mul_of_nonneg_left (abs_le.mp k6).1 (by positivity : (0 : ℝ) ≤ 2 ^ U.s6)
    linarith
  have q := quartic_le tq hr (dist_range hij hj h tl').2.1 z7
  have w7 : 1 + |z 7| ≤ Z := by
    rw [hZ]; simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    rw [z0, abs_one]
    have := abs_nonneg (z 1); have := abs_nonneg (z 2); have := abs_nonneg (z 3); have := abs_nonneg (z 4); have := abs_nonneg (z 5); have := abs_nonneg (z 6)
    linarith
  have w4 : (1 + |z 7|) ^ 4 ≤ W ^ 4 := pow_le_pow_left₀ (by positivity) (w7.trans hW) 4
  have Z4 : Z ^ 4 ≤ W ^ 4 := pow_le_pow_left₀ Z0 hW 4
  have b1 : 6 * s ^ 2 * (2 ^ U.s6 * (2 * Z ^ 2 * (2 ^ m * Z ^ 2))) ≤ 12 * s ^ 2 * 2 ^ U.s6 * 2 ^ m * W ^ 4 := by
    have : 6 * s ^ 2 * (2 ^ U.s6 * (2 * Z ^ 2 * (2 ^ m * Z ^ 2))) = 12 * s ^ 2 * 2 ^ U.s6 * 2 ^ m * Z ^ 4 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left Z4 (by positivity)
  have b2 : 2 ^ U.t * s ^ 2 * Z ^ 4 ≤ 2 ^ U.t * s ^ 2 * W ^ 4 := mul_le_mul_of_nonneg_left Z4 (by positivity)
  have b3 : (1 + |z 7|) ^ 4 / 2 ^ 40 ≤ 1 / 2 ^ 40 * W ^ 4 := by rw [div_mul_eq_mul_div, one_mul]; exact div_le_div_of_nonneg_right w4 (by positivity)
  have b4 := mul_le_mul_of_nonneg_left sm (by positivity : 0 ≤ 6 * s ^ 2)
  linarith
end
end CAP.Quartic.V
