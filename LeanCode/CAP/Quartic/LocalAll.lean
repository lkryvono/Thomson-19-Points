module

public import CAP.Quartic.LocalPair2
public import CAP.Quartic.VecGlobForm
public import Mathlib.Algebra.Order.Chebyshev

/-! # The energy of all pairs in a chart -/

@[expose] public section
namespace CAP.Quartic.V
open Finset CAP CAP.Slab.K CAP.Quartic.K CAP.Quartic
open CAP.Slab (V)
open scoped RealInnerProductSpace

section
variable {D : Chart} {Y : ℕ → V}
/-! ### The symbols of all points -/
theorem zg_zero : zg D Y 0 = 1 := if_pos rfl
theorem zg_succ (i a : ℕ) (ha : a < 2) : zg D Y (2 * i + a + 1) = 4 * zt D Y i a := by
  unfold zg; rw [if_neg (by omega), show (2 * i + a + 1 - 1) / 2 = i by omega, show (2 * i + a + 1 - 1) % 2 = a by omega]
/-- a sum over all symbols -/
theorem sum_sym (f : ℕ → ℝ) : ∑ a ∈ range 39, f a = f 0 + ∑ i ∈ range 19, ∑ a ∈ range 2, f (2 * i + a + 1) := by
  rw [sum_range_succ', add_comm, show 38 = 2 * 19 from rfl, sum_flat 2 19 fun j => f (j + 1)]
/-- the size of the symbols -/
theorem zg_sum (hD : ChOk D) (h : InChart D Y) {W : ℝ} (h1 : 1 ≤ W) (hW : 608 * r2 D ≤ (W - 1) ^ 2) : ∑ a ∈ range 39, |zg D Y a| ≤ W := by
  rw [sum_sym, zg_zero, abs_one]
  have e : ∑ i ∈ range 19, ∑ a ∈ range 2, |zg D Y (2 * i + a + 1)| = ∑ i ∈ range 19, ∑ a ∈ range 2, 4 * |zt D Y i a| :=
    sum_congr rfl fun i _ => sum_congr rfl fun a ha => by rw [zg_succ i a (mem_range.mp ha), abs_mul]; norm_num
  rw [e]
  have cs := sq_sum_le_card_mul_sum_sq (s := range 19 ×ˢ range 2) (f := fun p => 4 * |zt D Y p.1 p.2|)
  rw [sum_product, sum_product, card_product, card_range, card_range] at cs
  have u := u_sum hD h
  have e2 : ∑ i ∈ range 19, ∑ a ∈ range 2, (4 * |zt D Y i a|) ^ 2 = 16 * ∑ i ∈ range 19, (zt D Y i 0 ^ 2 + zt D Y i 1 ^ 2) := by
    rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, mul_pow, sq_abs]; ring
  simp only at cs
  rw [e2] at cs
  have : ∑ i ∈ range 19, ∑ a ∈ range 2, 4 * |zt D Y i a| ≤ W - 1 := by
    refine le_of_sq ?_ (by linarith)
    push_cast at cs; linarith
  linarith
/-- the size of the symbols of a pair -/
theorem zl_sum (hD : ChOk D) (h : InChart D Y) {i j : ℕ} (hij : i < j) (hj : j < 19) (t : lmK D i j = true) (hl : |(lo D i j : ℝ)| ≤ 8192) (hh : |(hi D i j : ℝ)| ≤ 8192) {W : ℝ} (h1 : 0 ≤ W - 9 - 4 * r2 D)
    (hW : 64 * r2 D ≤ (W - 9 - 4 * r2 D) ^ 2) : ∑ a ∈ range 8, |zl D Y i j a| ≤ W := by
  have hi' := hij.trans hj
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := zl_val (D := D) (Y := Y) i j
  simp only [sum_range_succ, range_zero, sum_empty, zero_add]
  rw [e0, e1, e2, e3, e4, e5, e6, e7]
  have u := u_two hD h hij hj
  obtain ⟨a, b, -⟩ := dist_range hij hj h t
  have s : |8 * (‖Y i - Y j‖ - (ds D i j : ℝ) / 2 ^ 40)| ≤ 8 := by
    have := (abs_le.mp hl).1
    have := (abs_le.mp hh).2
    rw [abs_le]; constructor <;> linarith
  have ri : |8 * (zt D Y i 2 - 1)| = 8 * (1 - zt D Y i 2) := by rw [abs_of_nonpos (by have := zt_le_one hD h hi'; linarith)]; ring
  have rj : |8 * (zt D Y j 2 - 1)| = 8 * (1 - zt D Y j 2) := by rw [abs_of_nonpos (by have := zt_le_one hD h hj; linarith)]; ring
  have rr : 2 * (1 - zt D Y i 2) + 2 * (1 - zt D Y j 2) ≤ r2 D := by
    have := sum_le_sum_of_subset_of_nonneg (s := {i, j}) (t := range 19) (f := fun i => 2 * (1 - zt D Y i 2)) (fun x hx => by
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_range.mpr hi'
      · rw [mem_singleton.mp hx]; exact mem_range.mpr hj) fun x hx _ => by have := zt_le_one hD h (mem_range.mp hx); linarith
    rw [sum_pair hij.ne] at this
    exact this.trans h.size
  have m : ∀ x : ℝ, |4 * x| = 4 * |x| := fun x => by rw [abs_mul]; norm_num
  rw [ri, rj, abs_one, m, m, m, m]
  have cs : 4 * (|zt D Y i 0| + |zt D Y i 1| + |zt D Y j 0| + |zt D Y j 1|) ≤ W - 9 - 4 * r2 D := by
    refine le_of_sq (le_trans ?_ hW) h1
    have q0 := sq_abs (zt D Y i 0); have q1 := sq_abs (zt D Y i 1); have q2 := sq_abs (zt D Y j 0); have q3 := sq_abs (zt D Y j 1)
    nlinarith [sq_nonneg (|zt D Y i 0| - |zt D Y i 1|), sq_nonneg (|zt D Y i 0| - |zt D Y j 0|), sq_nonneg (|zt D Y i 0| - |zt D Y j 1|), sq_nonneg (|zt D Y i 1| - |zt D Y j 0|),
      sq_nonneg (|zt D Y i 1| - |zt D Y j 1|), sq_nonneg (|zt D Y j 0| - |zt D Y j 1|)]
  linarith

/-! ### The size and the alignment -/
theorem size_nonneg (hD : ChOk D) (h : InChart D Y) {u X : ℕ} (t : sizK D u X = true) : 0 ≤ qz 39 (dv 39 u X 0) (zg D Y) := by
  have e : ∀ a < 39, ∀ b < 39, dv 39 u X 0 a b = if a = b then if a = 0 then (D.R : ℤ) else -1024 else 0 := fun a ha b hb => by
    have k : dv 39 u X 0 a b = dv 39 u X 0 (min a b) (max a b) := by
      rcases le_total a b with c | c
      · rw [min_eq_left c, max_eq_right c]
      · rw [min_eq_right c, max_eq_left c]; unfold dv de; rw [tm_comm]
    have := ieq_iff.mp (al_iff.mp (al_iff.mp t (max a b) (max_lt ha hb)) (min a b) (Nat.lt_succ_of_le min_le_max))
    rw [rd_eq, cond_beq, cond_beq, nn_eq, Slab.K.of_eq, Slab.K.of_eq] at this
    have this : dv 39 u X 0 (min a b) (max a b) = if min a b = max a b then if min a b = 0 then (D.R : ℤ) else -((1024 : ℕ) : ℤ) else ((0 : ℕ) : ℤ) := by
      rw [← this]; unfold dv de; rw [show Nat.pow 2 (Nat.pred u) = 2 ^ (u - 1) from rfl]; push_cast; rfl
    rw [k, this]
    by_cases c : a = b
    · subst c; simp
    · rw [if_neg (by omega), if_neg c]; rfl
  unfold qz T2
  have e' : ∀ a ∈ range 39, ∑ b ∈ range 39, (dv 39 u X 0 a b : ℝ) * (zg D Y a * zg D Y b) = (if a = 0 then (D.R : ℝ) else -1024) * zg D Y a ^ 2 := fun a ha => by
    rw [sum_eq_single a]
    · rw [e a (mem_range.mp ha) a (mem_range.mp ha), if_pos rfl]; split_ifs <;> push_cast <;> ring
    · exact fun b hb ne => by rw [e a (mem_range.mp ha) b (mem_range.mp hb), if_neg (Ne.symm ne)]; simp
    · exact fun q => absurd ha q
  rw [sum_congr rfl e', sum_sym, if_pos rfl, zg_zero]
  have e2 : ∑ i ∈ range 19, ∑ a ∈ range 2, (if 2 * i + a + 1 = 0 then (D.R : ℝ) else -1024) * zg D Y (2 * i + a + 1) ^ 2 = -16384 * ∑ i ∈ range 19, (zt D Y i 0 ^ 2 + zt D Y i 1 ^ 2) := by
    rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
    rw [sum_congr rfl fun a ha => by rw [if_neg (by omega), zg_succ i a (mem_range.mp ha)]]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]; ring
  rw [e2]
  have := u_sum hD h
  unfold r2 at this
  rw [le_div_iff₀ (by norm_num)] at this
  linarith
/-- **The alignment makes the linear forms almost zero.** -/
theorem line_small (hD : ChOk D) (h : InChart D Y) {G : Gn} {U : Ug} (t : lnK D U.uA G.A = true) {k : ℕ} (hk : k < 3) : |l1 G U k (zg D Y)| ≤ ∑ a ∈ range 39, |zg D Y a| := by
  have t := al_iff.mp t k hk
  rw [frc_eq] at t
  obtain ⟨t0, t1⟩ := and_iff.mp t
  set l := (k + 1) % 3 with hl
  have hl3 : l < 3 := Nat.mod_lt _ (by norm_num)
  have z0 : lA G U k 0 = 0 := by
    have := ieq_iff.mp t0
    rw [rd_eq, Slab.K.of_eq] at this
    show (slot U.uA G.A (39 * k + 0) : ℤ) - 2 ^ (U.uA - 1) = 0
    have e : ((Nat.pow 2 (Nat.pred U.uA) : ℕ) : ℤ) = 2 ^ (U.uA - 1) := by show ((2 ^ (U.uA - 1) : ℕ) : ℤ) = _; push_cast; rfl
    rw [e] at this; exact this
  let x : ℕ → ℕ → ℝ := fun i a => 2 ^ 30 * (fr D i a k * fr D i 2 l - fr D i a l * fr D i 2 k)
  have near : ∀ i < 19, ∀ a < 2, |(lA G U k (2 * i + a + 1) : ℝ) - x i a| ≤ 1 := fun i hi a ha => by
    have n0 := (fr_orth hD.fr hi).1
    have m0 : 0 < nr D i * nr D i := by exact_mod_cast mul_pos n0 n0
    have := quot_near m0 (ble_iff.mp (al_iff.mp (al_iff.mp t1 i hi) a ha))
    refine le_of_eq_of_le (congrArg abs ?_) this
    congr 1
    · show ((lA G U k (2 * i + a + 1) : ℤ) : ℝ) = _
      rw [rd_eq]
      have e : ((Nat.pow 2 (Nat.pred U.uA) : ℕ) : ℤ) = 2 ^ (U.uA - 1) := by show ((2 ^ (U.uA - 1) : ℕ) : ℤ) = _; push_cast; rfl
      rw [e]; rfl
    · show 2 ^ 30 * (fr D i a k * fr D i 2 l - fr D i a l * fr D i 2 k) = _
      rw [show Nat.mod (Nat.succ k) 3 = l from rfl]
      unfold fr
      rw [im_eq, is_eq, im_eq, im_eq, Slab.K.of_eq]; push_cast; field_simp; norm_num; ring
  -- the exact forms vanish
  have ex : ∑ i ∈ range 19, ∑ a ∈ range 2, x i a * zg D Y (2 * i + a + 1) = 0 := by
    have e : ∀ i ∈ range 19, ∑ a ∈ range 2, x i a * zg D Y (2 * i + a + 1) = 2 ^ 32 * (Y i ⟨k, hk⟩ * ctr D i l - Y i ⟨l, hl3⟩ * ctr D i k) := fun i hi => by
      have hi := mem_range.mp hi
      rw [sum_congr rfl fun a ha => by rw [zg_succ i a (mem_range.mp ha)], zt_back hD.fr hi ⟨k, hk⟩, zt_back hD.fr hi ⟨l, hl3⟩]
      unfold ctr
      simp only [sum_range_succ, range_zero, sum_empty, zero_add, x]; ring
    rw [sum_congr rfl e, ← mul_sum, sum_sub_distrib]
    have := h.al ⟨k, hk⟩ ⟨l, hl3⟩
    simp only at this
    rw [this, sub_self, mul_zero]
  unfold l1
  have e : ∑ a ∈ range 39, (lA G U k a : ℝ) * zg D Y a = ∑ i ∈ range 19, ∑ a ∈ range 2, ((lA G U k (2 * i + a + 1) : ℝ) - x i a) * zg D Y (2 * i + a + 1) := by
    rw [sum_sym, z0]
    have : ∑ i ∈ range 19, ∑ a ∈ range 2, ((lA G U k (2 * i + a + 1) : ℝ) - x i a) * zg D Y (2 * i + a + 1) = ∑ i ∈ range 19, ∑ a ∈ range 2, (lA G U k (2 * i + a + 1) : ℝ) * zg D Y (2 * i + a + 1) -
        ∑ i ∈ range 19, ∑ a ∈ range 2, x i a * zg D Y (2 * i + a + 1) := by simp only [sub_mul, sum_sub_distrib]
    rw [this, ex]; simp
  rw [e, sum_sym]
  refine (abs_sum_le_sum_abs _ _).trans (le_add_of_nonneg_of_le (abs_nonneg _) (sum_le_sum fun i hi => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a ha => ?_)))
  rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (near i (mem_range.mp hi) a (mem_range.mp ha))
theorem cube_small {G : Gn} {U : Ug} (hU : GOk U) (k : ℕ) (z : ℕ → ℝ) : |l3 G U k z| ≤ 2 ^ (U.uC - 1) * (∑ a ∈ range 39, |z a|) ^ 3 := by
  have e : 2 ^ (U.uC - 1) * (∑ a ∈ range 39, |z a|) ^ 3 = ∑ b ∈ range 39, ∑ c ∈ range 39, ∑ d ∈ range 39, 2 ^ (U.uC - 1) * (|z b| * |z c| * |z d|) := by
    rw [show (∑ a ∈ range 39, |z a|) ^ 3 = (∑ a ∈ range 39, |z a|) * ((∑ a ∈ range 39, |z a|) * ∑ a ∈ range 39, |z a|) by ring]
    simp only [sum_mul_sum, sum_mul, mul_sum]
    exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun d _ => by ring
  rw [e]; unfold l3
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)))
  rw [abs_mul, abs_mul, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  unfold cS
  have := lane_abs hU.uC G.C (10660 * k + i3s b c d)
  exact_mod_cast this

/-! ### All pairs -/
theorem T4_five {F : ℕ → ℕ → ℕ → ℕ → ℝ} {z w : ℕ → ℝ} (h : ∀ x < 5, z x = w x) : T4 5 F z = T4 5 F w := by
  unfold T4
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => sum_congr rfl fun c hc => sum_congr rfl fun d hd => ?_
  rw [h a (mem_range.mp ha), h b (mem_range.mp hb), h c (mem_range.mp hc), h d (mem_range.mp hd)]
/-- **The energy in a chart.** If all conditions of the certificate are satisfied, then three times the energy is at least `E / 2^40`, up to small errors. -/
theorem all_bound (hD : ChOk D) (h : InChart D Y) {G : Gn} {U : Ug} {Up : Un} (hG : GOk U) (hp : UOk Up) (hc : Cv G U 0 39) (ts : sizK D U.uX G.X = true) (tl : lnK D U.uA G.A = true) {m : ℕ}
    (hP : ∀ i j, i < j → j < 19 → ∃ (P : Pn) (c : ℕ), P.P = pn G.P i j ∧ pairA D Up m c i j P = true) (hr : ∀ i j, i < j → j < 19 → 0 < ‖Y i - Y j‖) (hcore : ∀ k, 1 ≤ k → k < G.nc → 0 ≤ qz 39 (dv 39 U.uX G.X k) (zg D Y))
    (hlh : ∀ i j, i < j → j < 19 → |(lo D i j : ℝ)| ≤ 8192 ∧ |(hi D i j : ℝ)| ≤ 8192) {s s' W W' : ℝ} (hs : s ^ 2 = 1 / (2 ^ 40 * 2 ^ U.e)) (hs' : s' ^ 2 = 1 / (2 ^ 40 * 2 ^ Up.e))
    (hW1 : 1 ≤ W) (hW : 608 * r2 D ≤ (W - 1) ^ 2) (hW1' : 0 ≤ W' - 9 - 4 * r2 D) (hW' : 64 * r2 D ≤ (W' - 9 - 4 * r2 D) ^ 2) :
    (G.E : ℝ) / 2 ^ 40 - (2 ^ U.t * s ^ 2 + 12 * s ^ 2 * 2 ^ (U.uC - 1)) * W ^ 4 - 171 * ((1 / 2 ^ 40 + 2 ^ Up.t * s' ^ 2 + 12 * s' ^ 2 * 2 ^ Up.s6 * 2 ^ m) * W' ^ 4) ≤
      ∑ j ∈ range 19, ∑ i ∈ range j, 3 / ‖Y i - Y j‖ := by
  have f := globV_form hc (z := zg D Y) zg_zero hs
  set Z := ∑ a ∈ range 39, |zg D Y a| with hZ
  have Z0 : 0 ≤ Z := sum_nonneg fun _ _ => abs_nonneg _
  have ZW : Z ≤ W := zg_sum hD h hW1 hW
  have Z4 : Z ^ 4 ≤ W ^ 4 := pow_le_pow_left₀ Z0 ZW 4
  have s0 : 0 ≤ s ^ 2 := sq_nonneg s
  -- the conditions
  have cn : ∀ n ≤ G.nc, 0 ≤ ((gl G U n).map fun y => 2 ^ y.2.2 * (qz 39 y.1 (zg D Y) * qz 39 y.2.1 (zg D Y))).sum := fun n => by
    induction n with
    | zero => intro _; unfold gl; simp
    | succ n ih =>
      intro hn
      unfold gl
      rw [List.map_cons, List.sum_cons]
      refine add_nonneg (mul_nonneg (by positivity) (mul_nonneg ?_ (kk_nonneg _ _ _ _ _))) (ih (by omega))
      show 0 ≤ qz 39 (dv 39 U.uX G.X n) (zg D Y)
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · exact size_nonneg hD h ts
      · exact hcore n hn0 (by omega)
  have cn := cn G.nc le_rfl
  -- the linear and cubic forms
  have ln : -(3 * (Z * (2 ^ (U.uC - 1) * Z ^ 3))) ≤ ∑ k ∈ range 3, l1 G U k (zg D Y) * l3 G U k (zg D Y) := by
    have : ∑ k ∈ range 3, -(Z * (2 ^ (U.uC - 1) * Z ^ 3)) ≤ ∑ k ∈ range 3, l1 G U k (zg D Y) * l3 G U k (zg D Y) := sum_le_sum fun k hk => by
      refine (abs_le.mp ?_).1
      rw [abs_mul]; exact mul_le_mul (line_small hD h tl (mem_range.mp hk)) (cube_small hG k _) (abs_nonneg _) Z0
    rw [sum_const, card_range, nsmul_eq_mul] at this; push_cast at this; linarith
  -- the pairs
  have pp : ∀ j ∈ range 19, ∀ i ∈ range j, T4 5 (fun a b c d => (pe (pn G.P i j) a b c d : ℝ)) (fun x => zg D Y (gn i j x)) / 2 ^ 40 ≤
      3 / ‖Y i - Y j‖ + (1 / 2 ^ 40 + 2 ^ Up.t * s' ^ 2 + 12 * s' ^ 2 * 2 ^ Up.s6 * 2 ^ m) * W' ^ 4 := fun j hj i hi => by
    have hi := mem_range.mp hi
    have hj := mem_range.mp hj
    obtain ⟨P, c, e, t⟩ := hP i j hi hj
    have tl' := (and_iff.mp (and_iff.mp (and_iff.mp t).2).1).1
    have b := pair_bound hD h hp hi hj t (hr i j hi hj) hs' (zl_sum hD h hi hj tl' (hlh i j hi hj).1 (hlh i j hi hj).2 hW1' hW')
    rw [e] at b
    rw [T4_five (z := fun x => zg D Y (gn i j x)) (w := zl D Y i j) fun x hx => by unfold zl; rw [if_pos hx]]
    exact b
  have ps' := sum_le_sum fun j hj => sum_le_sum (pp j hj)
  have e1 : ∑ j ∈ range 19, ∑ i ∈ range j, T4 5 (fun a b c d => (pe (pn G.P i j) a b c d : ℝ)) (fun x => zg D Y (gn i j x)) / 2 ^ 40 =
      (∑ j ∈ range 19, ∑ i ∈ range j, T4 5 (fun a b c d => (pe (pn G.P i j) a b c d : ℝ)) (fun x => zg D Y (gn i j x))) / 2 ^ 40 := by simp only [sum_div]
  have e2 : ∑ j ∈ range 19, ∑ i ∈ range j, (3 / ‖Y i - Y j‖ + (1 / 2 ^ 40 + 2 ^ Up.t * s' ^ 2 + 12 * s' ^ 2 * 2 ^ Up.s6 * 2 ^ m) * W' ^ 4) =
      ∑ j ∈ range 19, ∑ i ∈ range j, 3 / ‖Y i - Y j‖ + 171 * ((1 / 2 ^ 40 + 2 ^ Up.t * s' ^ 2 + 12 * s' ^ 2 * 2 ^ Up.s6 * 2 ^ m) * W' ^ 4) := by
    simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_mul, ← mul_assoc]
    congr 1
    have : ∑ j ∈ range 19, (j : ℝ) = 171 := by norm_num [sum_range_succ]
    rw [this]
  rw [e1, e2] at ps'
  rw [sub_div] at f
  have b1 : 2 ^ U.t * s ^ 2 * Z ^ 4 ≤ 2 ^ U.t * s ^ 2 * W ^ 4 := mul_le_mul_of_nonneg_left Z4 (by positivity)
  have b2 : 12 * s ^ 2 * 2 ^ (U.uC - 1) * Z ^ 4 ≤ 12 * s ^ 2 * 2 ^ (U.uC - 1) * W ^ 4 := mul_le_mul_of_nonneg_left Z4 (by positivity)
  have b3 := mul_le_mul_of_nonneg_left ln (by positivity : 0 ≤ 4 * s ^ 2)
  have b4 : 4 * s ^ 2 * -(3 * (Z * (2 ^ (U.uC - 1) * Z ^ 3))) = -(12 * s ^ 2 * 2 ^ (U.uC - 1) * Z ^ 4) := by ring
  rw [b4] at b3
  have b5 := mul_nonneg (by positivity : 0 ≤ 6 * s ^ 2) cn
  linarith
end
end CAP.Quartic.V
