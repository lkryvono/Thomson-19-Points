import Certificates.Faces.Geo
import N19.Harmonic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! # S15 from the pole certificate -/

namespace N19.Pole
open Finset CaseGeometry N19.Two CAP.Pole
open scoped RealInnerProductSpace
noncomputable section

theorem polar {a b ρ : ℝ} (ρ0 : 0 ≤ ρ) (h : a ^ 2 + b ^ 2 = ρ ^ 2) : ∃ φ, a = ρ * Real.cos φ ∧ b = ρ * Real.sin φ := by
  have n : ‖(⟨a, b⟩ : ℂ)‖ = ρ := by
    have s : ‖(⟨a, b⟩ : ℂ)‖ ^ 2 = ρ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_mk, ← h]; ring
    exact (pow_left_inj₀ (norm_nonneg _) ρ0 two_ne_zero).mp s
  refine ⟨Complex.arg ⟨a, b⟩, ?_, ?_⟩
  · have h := Complex.norm_mul_cos_arg (⟨a, b⟩ : ℂ)
    rw [n] at h; exact h.symm
  · have h := Complex.norm_mul_sin_arg (⟨a, b⟩ : ℂ)
    rw [n] at h; exact h.symm

/-! ### The sizes of the objects -/

/-- A free point with the product `z` with the pole. -/
structure Fr (z t ρ : ℝ) : Prop where
  t0 : 0 ≤ t
  hz : zz t = z
  hs : ss t = ρ
  hi : iq t = (1 - z) / 2
  rt : ρ = t * (1 - z)
  tt : t * t * (1 - z) = 1 + z

theorem free_size {z : ℝ} (z0 : -1 ≤ z) (z1 : z < 1) : Fr z (√((1 + z) / (1 - z))) (√(1 - z ^ 2)) := by
  have d : 0 < 1 - z := by linarith
  have tt : √((1 + z) / (1 - z)) * √((1 + z) / (1 - z)) * (1 - z) = 1 + z := by
    rw [Real.mul_self_sqrt (div_nonneg (by linarith) d.le)]; field_simp
  have t0 := Real.sqrt_nonneg ((1 + z) / (1 - z))
  generalize √((1 + z) / (1 - z)) = t at *
  have rt : √(1 - z ^ 2) = t * (1 - z) := by
    rw [show 1 - z ^ 2 = (t * (1 - z)) ^ 2 by linear_combination (-(1 - z)) * tt]
    exact Real.sqrt_sq (mul_nonneg t0 d.le)
  have hi : iq t = (1 - z) / 2 := by
    rw [iq, inv_eq_iff_eq_inv, inv_div, eq_div_iff d.ne']; linarith
  exact ⟨t0, by rw [zz, hi]; ring, by rw [ss, hi, rt]; ring, hi, rt, tt⟩

/-- A corner with the product `z` with the pole. -/
structure Co (z T ρ : ℝ) : Prop where
  T0 : 0 < T
  hi : iq T = (1 + z) / 2
  rt : ρ = T * (1 + z)
  tt : T * T * (1 + z) = 1 - z

theorem corner_size {z : ℝ} (z0 : 0 < z) (z1 : z < 1) : Co z (√((1 - z) / (1 + z))) (√(1 - z ^ 2)) := by
  have d : 0 < 1 + z := by linarith
  have tt : √((1 - z) / (1 + z)) * √((1 - z) / (1 + z)) * (1 + z) = 1 - z := by
    rw [Real.mul_self_sqrt (div_nonneg (by linarith) d.le)]; field_simp
  have t0 : 0 < √((1 - z) / (1 + z)) := Real.sqrt_pos.mpr (div_pos (by linarith) d)
  generalize √((1 - z) / (1 + z)) = t at *
  have rt : √(1 - z ^ 2) = t * (1 + z) := by
    rw [show 1 - z ^ 2 = (t * (1 + z)) ^ 2 by linear_combination (-(1 + z)) * tt]
    exact Real.sqrt_sq (mul_nonneg t0.le d.le)
  have hi : iq t = (1 + z) / 2 := by
    rw [iq, inv_eq_iff_eq_inv, inv_div, eq_div_iff d.ne']; linarith
  exact ⟨t0, hi, rt, tt⟩

theorem rA_eq {z t ρ z' T ρ' x : ℝ} (F : Fr z t ρ) (C : Co z' T ρ') : rA t T x = 2 - 2 * (z * z' + ρ * ρ' * x) := by
  rw [rA, F.hi, C.hi, F.rt, C.rt]; linear_combination (T * T * (1 + z')) * F.tt + (1 + z) * C.tt

theorem r3_eq {z T ρ z' T' ρ' x : ℝ} (C : Co z T ρ) (C' : Co z' T' ρ') : r3 T T' x = 2 - 2 * (z * z' + ρ * ρ' * x) := by
  rw [r3, C.hi, C'.hi, C.rt, C'.rt]; linear_combination (1 + z') * C.tt + (1 + z) * C'.tt

/-! ### The proof -/

/-- A sum over all labels, split at four labels. -/
theorem sum_split {l i j k : Label} (li : l ≠ i) (lj : l ≠ j) (lk : l ≠ k) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (g : Label → ℝ) :
    ∑ a, g a = ∑ y : ↥(({l, i, j, k} : Finset Label)ᶜ), g y + (g l + ∑ c : Fin 3, g (![i, j, k] c)) := by
  rw [← sum_add_sum_compl ({l, i, j, k} : Finset Label) g, add_comm, sum_coe_sort (({l, i, j, k} : Finset Label)ᶜ) g]
  congr 1
  rw [sum_insert (by simp [li, lj, lk]), sum_insert (by simp [ij, ik]), sum_pair jk, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem s15 (h7 : S07) (h11 : S11) (h19 : S19) : S15 := by
  intro Y hY A t member
  obtain ⟨hU, sep⟩ := h7 Y hY
  obtain ⟨sz, adj⟩ := mem_filter.mp member
  obtain ⟨i, j, k, ij, ik, jk, rfl⟩ := card_eq_three.mp (mem_powersetCard.mp sz).2
  by_contra no
  have hy := hY.1
  have cap := h19 Y hY
  obtain ⟨l, p, q, r, sp, sq, sr, T, t1, t2, t3⟩ := one_inner hy sep cap A ⟨ij, jk, ik.symm, adj i (by simp) j (by simp) ij,
    adj j (by simp) k (by simp) jk, adj k (by simp) i (by simp) ik.symm⟩ no
  have un := hy.2
  have R := T.ring
  -- distances from the inner point
  have far : ∀ m, m ≠ l → m ≠ i → m ≠ j → m ≠ k → 1.075 < ‖Y l - Y m‖ := by
    intro m ml mi mj mk
    by_contra! h
    rcases only_corners A hy cap T t1 t2 t3 (h11 Y hY A l m ⟨ml.symm, h⟩) with h | h | h <;> contradiction
  have prod : ∀ a b, ‖Y a - Y b‖ ^ 2 = 2 - 2 * ⟪Y a, Y b⟫ := fun a b => by rw [norm_sub_sq_real, un, un]; ring
  have sepn : ∀ a b, a ≠ b → 0.655 < ‖Y a - Y b‖ := fun a b h => sep a b h
  have up : ∀ a b, a ≠ b → ⟪Y a, Y b⟫ < 0.7854876 := fun a b h => by
    have h1 := pow_lt_pow_left₀ (sepn a b h) (by norm_num) two_ne_zero
    rw [prod] at h1; norm_num at h1 ⊢; linarith
  -- a frame
  obtain ⟨e, oe, -⟩ := exists_ortho (un l) 0
  obtain ⟨f, of, fe⟩ := exists_ortho (un l) e
  have F : Long.Frame3 (Y l) e f := ⟨un l, oe.he, of.he, oe.hxe, of.hxe, by rw [real_inner_comm]; exact fe⟩
  have pol : ∀ v : V, ‖v‖ = 1 → ∃ φ, ⟪e, v⟫ = √(1 - ⟪Y l, v⟫ ^ 2) * Real.cos φ ∧ ⟪f, v⟫ = √(1 - ⟪Y l, v⟫ ^ 2) * Real.sin φ := by
    intro v hv
    have h := F.unit hv
    refine polar (Real.sqrt_nonneg _) ?_
    rw [Real.sq_sqrt (by nlinarith [sq_nonneg ⟪e, v⟫, sq_nonneg ⟪f, v⟫])]; linarith
  have inn : ∀ {v w : V} {φ φ' : ℝ}, ⟪e, v⟫ = √(1 - ⟪Y l, v⟫ ^ 2) * Real.cos φ → ⟪f, v⟫ = √(1 - ⟪Y l, v⟫ ^ 2) * Real.sin φ →
      ⟪e, w⟫ = √(1 - ⟪Y l, w⟫ ^ 2) * Real.cos φ' → ⟪f, w⟫ = √(1 - ⟪Y l, w⟫ ^ 2) * Real.sin φ' →
      ⟪v, w⟫ = ⟪Y l, v⟫ * ⟪Y l, w⟫ + √(1 - ⟪Y l, v⟫ ^ 2) * √(1 - ⟪Y l, w⟫ ^ 2) * Real.cos (φ - φ') := by
    intro v w φ φ' h1 h2 h3 h4
    rw [F.inner, h1, h2, h3, h4, Real.cos_sub]; ring
  -- the objects
  let cn : Fin 3 → Label := ![i, j, k]
  let nn : Fin 3 → V := ![p, q, r]
  let hn : Fin 3 → ℝ := ![sp, sq, sr]
  have nu : ∀ n, ‖nn n‖ = 1 := fun n => by fin_cases n <;> simp [nn, R.hp, R.hq, R.hr]
  have nl : ∀ n, ⟪Y l, nn n⟫ = hn n := fun n => by fin_cases n <;> simp [nn, hn, real_inner_comm, T.pl, T.ql, T.rl]
  have n0 : ∀ n, 0.74 ≤ hn n := fun n => by fin_cases n <;> simp [hn, R.p0, R.q0, R.r0]
  have n1 : ∀ n, hn n < 1 := fun n => by fin_cases n <;> simp [hn, R.p1, R.q1, R.r1]
  have nle : ∀ n m, ⟪nn n, Y m⟫ ≤ hn n := fun n m => by fin_cases n <;> simp [nn, hn, T.ps, T.qs, T.rs]
  have ina : ∀ n, ⟪nn n, Y (cn n)⟫ = hn n := fun n => by fin_cases n <;> simp [nn, hn, cn, R.pa, R.qb, R.rc]
  have inb : ∀ n, ⟪nn n, Y (cn (n + 1))⟫ = hn n := fun n => by fin_cases n <;> simp [nn, hn, cn, R.pb, R.qc, R.ra]
  have cl : ∀ c, cn c ≠ l := fun c => by fin_cases c <;> simp [cn, T.li.symm, T.lj.symm, T.lk.symm]
  have cinj : ∀ c c', c ≠ c' → cn c ≠ cn c' := fun c c' h => by
    fin_cases c <;> fin_cases c' <;> first | exact absurd rfl h | exact ij | exact ik | exact jk | exact ij.symm | exact ik.symm | exact jk.symm
  have clow : ∀ c, 0.0952 ≤ ⟪Y l, Y (cn c)⟫ := by
    obtain ⟨x, y, z, x0, y0, z0, el⟩ := T.inside
    obtain ⟨a, b, c⟩ := inner_low (un i) (un j) (un k) (un l) R.ab R.bc R.ca x0 y0 z0 el
    intro n; fin_cases n <;> simp [cn, a, b, c]
  choose φv hφ using fun a : Label => pol (Y a) (un a)
  choose χ hχ using fun n : Fin 3 => pol (nn n) (nu n)
  -- sizes
  have Cs : ∀ c, Co ⟪Y l, Y (cn c)⟫ (√((1 - ⟪Y l, Y (cn c)⟫) / (1 + ⟪Y l, Y (cn c)⟫))) (√(1 - ⟪Y l, Y (cn c)⟫ ^ 2)) := fun c =>
    corner_size (by linarith [clow c]) (by linarith [up l (cn c) (cl c).symm])
  obtain ⟨Tc, hTc⟩ : ∃ Tc : Fin 3 → ℝ, Tc = fun c => √((1 - ⟪Y l, Y (cn c)⟫) / (1 + ⟪Y l, Y (cn c)⟫)) := ⟨_, rfl⟩
  have Cs : ∀ c, Co ⟪Y l, Y (cn c)⟫ (Tc c) (√(1 - ⟪Y l, Y (cn c)⟫ ^ 2)) := fun c => by rw [hTc]; exact Cs c
  have Fs : ∀ y : ↥(({l, i, j, k} : Finset Label)ᶜ), Fr ⟪Y l, Y y.1⟫ (√((1 + ⟪Y l, Y y.1⟫) / (1 - ⟪Y l, Y y.1⟫))) (√(1 - ⟪Y l, Y y.1⟫ ^ 2)) := fun y => by
    have hm := y.2; simp only [mem_compl, mem_insert, mem_singleton, not_or] at hm
    refine free_size ?_ (by linarith [up l y.1 (Ne.symm hm.1)])
    have := abs_real_inner_le_norm (Y l) (Y y.1); rw [un, un, one_mul] at this; exact (abs_le.mp this).1
  obtain ⟨tf, htf⟩ : ∃ tf : ↥(({l, i, j, k} : Finset Label)ᶜ) → ℝ, tf = fun y => √((1 + ⟪Y l, Y y.1⟫) / (1 - ⟪Y l, Y y.1⟫)) := ⟨_, rfl⟩
  have Fs : ∀ y : ↥(({l, i, j, k} : Finset Label)ᶜ), Fr ⟪Y l, Y y.1⟫ (tf y) (√(1 - ⟪Y l, Y y.1⟫ ^ 2)) := fun y => by rw [htf]; exact Fs y
  have κs : ∀ n, 0 < √(1 - hn n ^ 2) ∧ 1.1001 ≤ hn n / √(1 - hn n ^ 2) := fun n => by
    have a := n0 n; have b := n1 n
    have d : 0 < 1 - hn n ^ 2 := by nlinarith
    have d' := Real.sqrt_pos.mpr d
    refine ⟨d', ?_⟩
    rw [le_div_iff₀ d']
    refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    rw [mul_pow, Real.sq_sqrt d.le]; nlinarith
  obtain ⟨κ, hκ⟩ : ∃ κ : Fin 3 → ℝ, κ = fun n => hn n / √(1 - hn n ^ 2) := ⟨_, rfl⟩
  have κe : ∀ n, κ n * √(1 - hn n ^ 2) = hn n := fun n => by rw [hκ]; exact div_mul_cancel₀ _ (κs n).1.ne'
  have κ0 : ∀ n, 1.1001 ≤ κ n := fun n => by rw [hκ]; exact (κs n).2
  -- incidences
  have hinc : ∀ n c, ⟪nn n, Y (cn c)⟫ = hn n → Real.cos (φv (cn c) - χ n) = κ n * Tc c := by
    intro n c h
    have g := inn (hφ (cn c)).1 (hφ (cn c)).2 (hχ n).1 (hχ n).2
    rw [real_inner_comm, h, nl, (Cs c).rt] at g
    have w := (κs n).1; have T0 := (Cs c).T0
    have p1 : 0 < 1 + ⟪Y l, Y (cn c)⟫ := by linarith [clow c]
    have key : Tc c * (1 + ⟪Y l, Y (cn c)⟫) * √(1 - hn n ^ 2) * (Real.cos (φv (cn c) - χ n) - κ n * Tc c) = 0 := by
      linear_combination -g - hn n * (Cs c).tt - Tc c * Tc c * (1 + ⟪Y l, Y (cn c)⟫) * κe n
    exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left (by positivity))
  have T0 : ∀ c, 0.3466 ≤ Tc c := fun c => by
    have h := (Cs c).tt; have p := (Cs c).T0; have u := up l (cn c) (cl c).symm; have v := clow c
    by_contra! g
    nlinarith
  have hi := fun n => hinc n n (ina n); have hj := fun n => hinc n (n + 1) (inb n)
  have dep : ∃ w₀ w₁ w₂ : ℝ, 0 < w₀ ∧ 0 < w₁ ∧ 0 < w₂ ∧ w₀ * Real.cos (φv i) + w₁ * Real.cos (φv j) + w₂ * Real.cos (φv k) = 0 ∧
      w₀ * Real.sin (φv i) + w₁ * Real.sin (φv j) + w₂ * Real.sin (φv k) = 0 := by
    obtain ⟨x, y, z, x0, y0, z0, el⟩ := T.inside
    have ρ : ∀ c, 0 < √(1 - ⟪Y l, Y (cn c)⟫ ^ 2) := fun c => by rw [(Cs c).rt]; exact mul_pos (Cs c).T0 (by linarith [clow c])
    refine ⟨x * √(1 - ⟪Y l, Y i⟫ ^ 2), y * √(1 - ⟪Y l, Y j⟫ ^ 2), z * √(1 - ⟪Y l, Y k⟫ ^ 2), mul_pos x0 (ρ 0), mul_pos y0 (ρ 1), mul_pos z0 (ρ 2), ?_, ?_⟩
    · have h := congrArg (fun v => ⟪e, v⟫) el
      simp only [inner_add_right, real_inner_smul_right] at h
      rw [real_inner_comm, oe.hxe, (hφ i).1, (hφ j).1, (hφ k).1] at h; linarith
    · have h := congrArg (fun v => ⟪f, v⟫) el
      simp only [inner_add_right, real_inner_smul_right] at h
      rw [real_inner_comm, of.hxe, (hφ i).2, (hφ j).2, (hφ k).2] at h; linarith
  have G : Ring3 (φv i) (φv j) (φv k) (χ 0) (χ 1) (χ 2) (Tc 0) (Tc 1) (Tc 2) (κ 0) (κ 1) (κ 2) :=
    ⟨dep, T0 0, T0 1, T0 2, κ0 0, κ0 1, κ0 2, hi 0, hj 0, hi 1, hj 1, hi 2, hj 2⟩
  have G1 := G.rot; have G2 := G1.rot
  -- the bound
  have cosc : ∀ a b : ℝ, Real.cos (a - b) = Real.cos (b - a) := fun a b => by rw [← Real.cos_neg, neg_sub]
  have card : Fintype.card ↥(({l, i, j, k} : Finset Label)ᶜ) = 15 := by
    rw [Fintype.card_coe, card_compl, card_insert_of_notMem (by simp [T.li, T.lj, T.lk]), card_insert_of_notMem (by simp [ij, ik]), card_pair jk]; rfl
  have mem : ∀ y : ↥(({l, i, j, k} : Finset Label)ᶜ), (y : Label) ≠ l ∧ (y : Label) ≠ i ∧ (y : Label) ≠ j ∧ (y : Label) ≠ k := fun y => by
    have hm := y.2; simpa only [mem_compl, mem_insert, mem_singleton, not_or] using hm
  have mc : ∀ (y : ↥(({l, i, j, k} : Finset Label)ᶜ)) c, (y : Label) ≠ cn c := fun y c => by
    obtain ⟨-, a, b, d⟩ := mem y
    fin_cases c <;> simp [cn, a, b, d]
  have B := pole_bound card tf (fun y => φv y.1) Tc (fun c => φv (cn c)) κ χ (fun y y' => ‖Y y.1 - Y y'.1‖) (fun y c => ‖Y y.1 - Y (cn c)‖) (fun y => ‖Y y.1 - Y l‖)
    (fun c c' => ‖Y (cn c) - Y (cn c')‖) (fun c => ‖Y (cn c) - Y l‖) (fun y => (Fs y).t0) (fun y => by
      have h := (Fs y).tt; have t0 := (Fs y).t0
      obtain ⟨a, b, c, d⟩ := mem y
      have g := pow_lt_pow_left₀ (far y.1 a b c d) (by norm_num) two_ne_zero
      rw [prod] at g; norm_num at g
      by_contra! no
      nlinarith) T0 (fun c => by fin_cases c <;> [exact G.t_le; exact G1.t_le; exact G2.t_le]) κ0
    (fun c => by fin_cases c <;> [exact G.k_le; exact G1.k_le; exact G2.k_le])
    (fun y y' h => ⟨(sepn y.1 y'.1 (fun g => h (Subtype.ext g))).le, by
        have := norm_sub_le (Y y.1) (Y y'.1); rw [un, un] at this; linarith, by
        rw [(Fs y).hz, (Fs y).hs, (Fs y').hz, (Fs y').hs, prod, inn (hφ y.1).1 (hφ y.1).2 (hφ y'.1).1 (hφ y'.1).2]; ring⟩)
    (fun y c => ⟨(sepn y.1 (cn c) (mc y c)).le, by rw [rA_eq (Fs y) (Cs c), prod, inn (hφ y.1).1 (hφ y.1).2 (hφ (cn c)).1 (hφ (cn c)).2]⟩)
    (fun y => ⟨by linarith [sepn y.1 l (mem y).1], by rw [(Fs y).hi, prod, real_inner_comm]; ring⟩)
    (fun c c' h => ⟨by linarith [sepn _ _ (cinj c c' h)], by rw [r3_eq (Cs c) (Cs c'), prod, inn (hφ (cn c)).1 (hφ (cn c)).2 (hφ (cn c')).1 (hφ (cn c')).2]⟩)
    (fun c => ⟨by linarith [sepn _ _ (cl c)], by rw [(Cs c).hi, prod, real_inner_comm]; linear_combination (-2) * (Cs c).tt⟩)
    (fun y n => by
      have h := nle n y.1
      rw [real_inner_comm, inn (hφ y.1).1 (hφ y.1).2 (hχ n).1 (hχ n).2, nl, (Fs y).rt] at h
      have w := (κs n).1
      have d : 0 < 1 - ⟪Y l, Y y.1⟫ := by linarith [up l y.1 (Ne.symm (mem y).1)]
      have key : (1 - ⟪Y l, Y y.1⟫) * √(1 - hn n ^ 2) * (tf y * Real.cos (φv y.1 - χ n)) ≤ (1 - ⟪Y l, Y y.1⟫) * √(1 - hn n ^ 2) * κ n := by
        have e : (1 - ⟪Y l, Y y.1⟫) * √(1 - hn n ^ 2) * κ n = (1 - ⟪Y l, Y y.1⟫) * hn n := by rw [mul_assoc, mul_comm (√_), κe]
        rw [e]; linarith
      exact le_of_mul_le_mul_left key (by positivity))
    (fun c c' h => by
      have c1 := G.corners; have c2 := G1.corners; have c3 := G2.corners
      fin_cases c <;> fin_cases c' <;> first | exact absurd rfl h | skip
      · refine ⟨c1.1, ?_⟩; have := c1.2; simp only [cn]; (try simp only [Fin.reduceFinMk, Matrix.cons_val]); norm_num at this ⊢; linarith
      · refine ⟨(cosc _ _).trans_le c3.1, ?_⟩; have := c3.2; simp only [cn]; rw [show Real.cos (φv k - φv i) = Real.cos (φv i - φv k) from cosc _ _] at this; (try simp only [Fin.reduceFinMk, Matrix.cons_val]); norm_num at this ⊢; linarith
      · refine ⟨(cosc _ _).trans_le c1.1, ?_⟩; have := c1.2; simp only [cn]; rw [cosc (φv i) (φv j)] at this; (try simp only [Fin.reduceFinMk, Matrix.cons_val]); norm_num at this ⊢; linarith
      · refine ⟨c2.1, ?_⟩; have := c2.2; simp only [cn]; (try simp only [Fin.reduceFinMk, Matrix.cons_val]); norm_num at this ⊢; linarith
      · refine ⟨c3.1, ?_⟩; have := c3.2; simp only [cn]; (try simp only [Fin.reduceFinMk, Matrix.cons_val]); norm_num at this ⊢; linarith
      · refine ⟨(cosc _ _).trans_le c2.1, ?_⟩; have := c2.2; simp only [cn]; rw [cosc (φv j) (φv k)] at this; (try simp only [Fin.reduceFinMk, Matrix.cons_val]); norm_num at this ⊢; linarith)
    (fun c c' h => by
      have c1 := G.normals; have c2 := G1.normals; have c3 := G2.normals
      fin_cases c <;> fin_cases c' <;> first | exact absurd rfl h | skip
      · refine ⟨c1.1, ?_⟩; have := c1.2; (try simp only [Fin.reduceFinMk, Matrix.cons_val]); norm_num at this ⊢; linarith
      · refine ⟨(cosc _ _).trans_le c3.1, ?_⟩; have := c3.2; rw [cosc (χ 2) (χ 0)] at this; (try simp only [Fin.reduceFinMk, Matrix.cons_val]); norm_num at this ⊢; linarith
      · refine ⟨(cosc _ _).trans_le c1.1, ?_⟩; have := c1.2; rw [cosc (χ 0) (χ 1)] at this; (try simp only [Fin.reduceFinMk, Matrix.cons_val]); norm_num at this ⊢; linarith
      · refine ⟨c2.1, ?_⟩; have := c2.2; (try simp only [Fin.reduceFinMk, Matrix.cons_val]); norm_num at this ⊢; linarith
      · refine ⟨c3.1, ?_⟩; have := c3.2; (try simp only [Fin.reduceFinMk, Matrix.cons_val]); norm_num at this ⊢; linarith
      · refine ⟨(cosc _ _).trans_le c2.1, ?_⟩; have := c2.2; rw [cosc (χ 1) (χ 2)] at this; (try simp only [Fin.reduceFinMk, Matrix.cons_val]); norm_num at this ⊢; linarith)
    (fun n => ⟨⟨hi n, by fin_cases n <;> [exact G.c00_le.trans (by norm_num); exact G1.c00_le.trans (by norm_num); exact G2.c00_le.trans (by norm_num)]⟩,
      ⟨hj n, by fin_cases n <;> [exact G.c01_le.trans (by norm_num); exact G1.c01_le.trans (by norm_num); exact G2.c01_le.trans (by norm_num)]⟩⟩)
    (fun n => by fin_cases n <;> [exact G.opposite; exact G1.opposite; exact G2.opposite])
  -- the energy
  have S := sum_eq_diag_pairs (fun a b => ‖Y a - Y b‖⁻¹) (fun a b => by rw [norm_sub_rev])
  rw [← energy_eq_pairs] at S
  simp only [sub_self, norm_zero, inv_zero, sum_const_zero, zero_add] at S
  have sp := fun g => sum_split T.li T.lj T.lk ij ik jk g
  have E : 2 * energy Y = ∑ y : ↥(({l, i, j, k} : Finset Label)ᶜ), ∑ y' : ↥(({l, i, j, k} : Finset Label)ᶜ), (if y = y' then 0 else ‖Y y - Y y'‖⁻¹) +
      2 * ∑ y : ↥(({l, i, j, k} : Finset Label)ᶜ), ∑ c, ‖Y y - Y (cn c)‖⁻¹ + 2 * ∑ y : ↥(({l, i, j, k} : Finset Label)ᶜ), ‖Y y - Y l‖⁻¹ +
      ∑ c, ∑ c', (if c = c' then 0 else ‖Y (cn c) - Y (cn c')‖⁻¹) + 2 * ∑ c, ‖Y (cn c) - Y l‖⁻¹ := by
    rw [← S, sp]
    simp only [fun a => sp fun b => ‖Y a - Y b‖⁻¹, sub_self, norm_zero, inv_zero, zero_add]
    have d1 : ∀ y y' : ↥(({l, i, j, k} : Finset Label)ᶜ), (if y = y' then 0 else ‖Y y - Y y'‖⁻¹) = ‖Y y - Y y'‖⁻¹ := fun y y' => by
      by_cases h : y = y'
      · rw [if_pos h, h, sub_self, norm_zero, inv_zero]
      · rw [if_neg h]
    have d2 : ∀ c c' : Fin 3, (if c = c' then 0 else ‖Y (cn c) - Y (cn c')‖⁻¹) = ‖Y (cn c) - Y (cn c')‖⁻¹ := fun y y' => by
      by_cases h : y = y'
      · rw [if_pos h, h, sub_self, norm_zero, inv_zero]
      · rw [if_neg h]
    have e1 : ∑ y : ↥(({l, i, j, k} : Finset Label)ᶜ), ‖Y l - Y y‖⁻¹ = ∑ y : ↥(({l, i, j, k} : Finset Label)ᶜ), ‖Y y - Y l‖⁻¹ := sum_congr rfl fun y _ => by rw [norm_sub_rev]
    have e2 : ∑ c, ‖Y l - Y (![i, j, k] c)‖⁻¹ = ∑ c, ‖Y (cn c) - Y l‖⁻¹ := sum_congr rfl fun y _ => by rw [norm_sub_rev]
    have e3 : ∑ c, ∑ y : ↥(({l, i, j, k} : Finset Label)ᶜ), ‖Y (![i, j, k] c) - Y y‖⁻¹ = ∑ y : ↥(({l, i, j, k} : Finset Label)ᶜ), ∑ c, ‖Y y - Y (cn c)‖⁻¹ := by
      rw [sum_comm]; exact sum_congr rfl fun y _ => sum_congr rfl fun c _ => by rw [norm_sub_rev]
    have e4 : ∑ c, ∑ c', ‖Y (![i, j, k] c) - Y (![i, j, k] c')‖⁻¹ = ∑ c, ∑ c', ‖Y (cn c) - Y (cn c')‖⁻¹ := rfl
    have e5 : ∑ c, ‖Y (![i, j, k] c) - Y l‖⁻¹ = ∑ c, ‖Y (cn c) - Y l‖⁻¹ := rfl
    have e6 : ∑ y : ↥(({l, i, j, k} : Finset Label)ᶜ), ∑ c, ‖Y y - Y (![i, j, k] c)‖⁻¹ = ∑ y : ↥(({l, i, j, k} : Finset Label)ᶜ), ∑ c, ‖Y y - Y (cn c)‖⁻¹ := rfl
    simp only [d1, d2, sum_add_distrib]
    rw [e1, e2, e3, e4, e5, e6]; ring
  rw [← E] at B
  linarith

end
end N19.Pole
#print axioms N19.Pole.s15
