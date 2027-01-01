import N19.Pole.Ring
import Certificates.Faces.Bound
import N19.Two.InnerOne
import N19.Fan.Frame

/-! # S15: every 3-cycle of the hull is a face

A 3-cycle that is not a face contains one point `l`, and `l` is joined to the three corners only (`only_corners`). So all other points have a distance
above `con%` from `l` by S11. Polar coordinates around `l` give the variables of the pole certificate, and `pole_bound` contradicts the energy of a
minimizer. -/

namespace N19.Pole
open Finset CaseGeometry N19.Two
open scoped RealInnerProductSpace
noncomputable section

/-! ### The neighbours of the inner point -/

/-- The part of the proof for a face `t` whose plane contains the corners `i, j`. -/
theorem crossing {Y : Config} (A : Faceted Y) (hy : admissible Y) (cap : Cap Y 0.74) {l i j : Label} (li : l ≠ i) (lj : l ≠ j) (ij : i ≠ j) (t1 : {i, j, l} ∈ A.tiles)
    {t : Finset Label} (ht : t ∈ A.tiles) (hl : l ∈ t) {m : Label} (hm : m ∈ t) (ml : m ≠ l) (mi : m ≠ i) (mj : m ≠ j) {a b : ℝ} (a0 : 0 < a) (b0 : 0 < b)
    (e : Y m = (1 - a - b) • Y l + a • Y i + b • Y j) : False := by
  have hh : (0 : ℝ) ≤ 0.74 := by norm_num
  have un := hy.2
  have nz : sideMap (Y i) (Y j) (Y l) ≠ 0 := A.side_nonzero hy hh cap t1 ij li.symm lj.symm
  -- the point `m` is on the sphere, so the first coefficient is not positive
  have sq : a * (1 - a - b) * (2 - 2 * ⟪Y l, Y i⟫) + b * (1 - a - b) * (2 - 2 * ⟪Y l, Y j⟫) + a * b * (2 - 2 * ⟪Y i, Y j⟫) = 0 := by
    have h : ⟪Y m, Y m⟫ = 1 := by rw [real_inner_self_eq_norm_sq, un, one_pow]
    have ll : ⟪Y l, Y l⟫ = 1 := by rw [real_inner_self_eq_norm_sq, un, one_pow]
    have ii : ⟪Y i, Y i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, un, one_pow]
    have jj : ⟪Y j, Y j⟫ = 1 := by rw [real_inner_self_eq_norm_sq, un, one_pow]
    rw [e] at h
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, ll, ii, jj] at h
    rw [real_inner_comm (Y l) (Y i), real_inner_comm (Y l) (Y j), real_inner_comm (Y i) (Y j)] at h
    linarith
  have lt1 : ∀ {p q : Label}, p ≠ q → 0 < 2 - 2 * ⟪Y p, Y q⟫ := by
    intro p q h
    have g := norm_sub_sq_real (Y p) (Y q)
    rw [un, un] at g
    have : 0 < ‖Y p - Y q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hy.1.ne h))
    nlinarith
  have neg : 1 - a - b < 0 := by
    by_contra! k
    have h1 := mul_nonneg (mul_nonneg a0.le k) (lt1 li).le
    have h2 := mul_nonneg (mul_nonneg b0.le k) (lt1 lj).le
    have h3 := mul_pos (mul_pos a0 b0) (lt1 ij)
    linarith
  -- the common point of the segments
  have s0 : 0 < a + b := by linarith
  obtain ⟨c, hc⟩ : ∃ c : V, c = (a / (a + b)) • Y i + (b / (a + b)) • Y j := ⟨_, rfl⟩
  have hc' : c = (1 / (a + b)) • Y m + ((a + b - 1) / (a + b)) • Y l := by
    rw [hc, e]
    have n0 : a + b ≠ 0 := s0.ne'
    match_scalars <;> field_simp <;> ring
  have cv : ∀ s : Finset Label, Convex ℝ (geomCell Y s) := fun s => convex_convexHull ℝ _
  have mem : ∀ {s : Finset Label} {p : Label}, p ∈ s → Y p ∈ geomCell Y s := fun {s p} h => subset_convexHull ℝ _ ⟨p, h, rfl⟩
  have c1 : c ∈ geomCell Y t := by
    rw [hc']
    exact cv t (mem hm) (mem hl) (by positivity) (div_nonneg (by linarith) s0.le) (by field_simp; ring)
  have c2 : c ∈ geomCell Y {i, j, l} := by
    rw [hc]
    exact cv _ (mem (by simp)) (mem (by simp)) (by positivity) (by positivity) (by field_simp)
  have c3 : c ∈ geomCell Y (t ∩ {i, j, l}) := by rw [← A.tile_intersection hy hh cap ht t1]; exact ⟨c1, c2⟩
  -- the face `t` does not contain both corners
  have card := A.tile_card ht
  rcases Classical.em (j ∈ t) with hj | hj
  · have hi : i ∉ t := by
      intro hi
      have sub : ({l, m, i, j} : Finset Label) ⊆ t := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have := card_le_card sub
      rw [card, card_insert_of_notMem (by simp [ml.symm, li, lj]), card_insert_of_notMem (by simp [mi, mj]), card_pair ij] at this
      omega
    have sub : t ∩ {i, j, l} ⊆ {j, l} := by
      intro x hx; simp only [mem_inter, mem_insert, mem_singleton] at hx ⊢
      rcases hx.2 with rfl | h | h
      · exact absurd hx.1 hi
      · exact .inl h
      · exact .inr h
    have z := span_pair_side Y j l (convexHull_mono (Set.image_mono (coe_subset.mpr sub)) c3)
    change sideMap (Y j) (Y l) c = 0 at z
    rw [hc, map_add, map_smul, map_smul, side_first, side_cyclic, smul_zero, add_zero, smul_eq_mul] at z
    exact mul_ne_zero (by positivity) nz z
  · have sub : t ∩ {i, j, l} ⊆ {l, i} := by
      intro x hx; simp only [mem_inter, mem_insert, mem_singleton] at hx ⊢
      rcases hx.2 with h | rfl | h
      · exact .inr h
      · exact absurd hx.1 hj
      · exact .inl h
    have z := span_pair_side Y l i (convexHull_mono (Set.image_mono (coe_subset.mpr sub)) c3)
    change sideMap (Y l) (Y i) c = 0 at z
    rw [hc, map_add, map_smul, map_smul, side_second, ← side_cyclic, smul_zero, zero_add, smul_eq_mul] at z
    refine mul_ne_zero (by positivity) ?_ z
    rwa [side_cyclic, side_cyclic] at nz ⊢

/-- **The inner point is joined to the corners only.** -/
theorem only_corners {Y : Config} (A : Faceted Y) (hy : admissible Y) (cap : Cap Y 0.74) {l i j k : Label} {p q r : V} {sp sq sr : ℝ} (T : Three Y l i j k p q r sp sq sr)
    (t1 : {i, j, l} ∈ A.tiles) (t2 : {j, k, l} ∈ A.tiles) (t3 : {k, i, l} ∈ A.tiles) {m : Label} (e : A.Edge l m) : m = i ∨ m = j ∨ m = k := by
  by_contra! no
  obtain ⟨mi, mj, mk⟩ := no
  have un := hy.2
  obtain ⟨lm, t, ht, hl, hm⟩ := (A.edge l m).mp e
  obtain ⟨n, s, hn, hs, on, le⟩ := A.tile_plane cap ht
  obtain ⟨x, y, z, x0, y0, z0, el⟩ := T.inside
  have R := T.ring
  have hh : (0 : ℝ) ≤ 0.74 := by norm_num
  have nz : sideMap (Y i) (Y j) (Y k) ≠ 0 := by
    have h := A.side_nonzero hy hh cap t1 T.ij T.li.symm T.lj.symm
    rw [el, map_add, map_add, map_smul, map_smul, map_smul, side_first, side_second, smul_zero, smul_zero, zero_add, zero_add, smul_eq_mul] at h
    exact right_ne_zero_of_mul h
  obtain ⟨α, β, γ, em⟩ : ∃ α β γ : ℝ, Y m = α • Y i + β • Y j + γ • Y k := ⟨_, _, _, basis_expand _ _ _ _ nz⟩
  -- inner products with a normal
  have pl : ∀ (n : V), ⟪n, Y l⟫ = x * ⟪n, Y i⟫ + y * ⟪n, Y j⟫ + z * ⟪n, Y k⟫ := fun n => by
    conv_lhs => rw [el]
    simp only [inner_add_right, real_inner_smul_right]
  have pm : ∀ (n : V), ⟪n, Y m⟫ = α * ⟪n, Y i⟫ + β * ⟪n, Y j⟫ + γ * ⟪n, Y k⟫ := fun n => by
    conv_lhs => rw [em]
    simp only [inner_add_right, real_inner_smul_right]
  have lt1 : ∀ {p q : Label}, p ≠ q → ⟪Y p, Y q⟫ < 1 := by
    intro p q h
    have g := norm_sub_sq_real (Y p) (Y q)
    rw [un, un] at g
    have : 0 < ‖Y p - Y q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hy.1.ne h))
    nlinarith
  have self : ∀ a, ⟪Y a, Y a⟫ = 1 := fun a => by rw [real_inner_self_eq_norm_sq, un, one_pow]
  -- the sum of the coefficients of `l` is larger than 1
  have S0 : 0 < x + y + z - 1 := by
    have h1 := pl (Y l); have h2 := pl (Y i); have h3 := pl (Y j); have h4 := pl (Y k)
    rw [self] at h1 h2 h3 h4
    rw [real_inner_comm (Y l) (Y i), real_inner_comm (Y k) (Y i)] at h2; rw [real_inner_comm (Y l) (Y j), real_inner_comm (Y i) (Y j)] at h3
    rw [real_inner_comm (Y l) (Y k), real_inner_comm (Y j) (Y k)] at h4
    have a := mul_pos (mul_pos x0 y0) (sub_pos.mpr (lt1 T.ij)); have b := mul_pos (mul_pos y0 z0) (sub_pos.mpr (lt1 T.jk)); have c := mul_pos (mul_pos z0 x0) (sub_pos.mpr (lt1 T.ki))
    have key : (x + y + z) ^ 2 = 1 + 2 * (x * y * (1 - ⟪Y i, Y j⟫)) + 2 * (y * z * (1 - ⟪Y j, Y k⟫)) + 2 * (z * x * (1 - ⟪Y k, Y i⟫)) := by
      rw [h2, h3, h4] at h1; linear_combination -h1
    nlinarith
  obtain ⟨S, hS⟩ : ∃ S, S = x + y + z - 1 := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = α + β + γ - 1 := ⟨_, rfl⟩
  rw [← hS] at S0
  -- the coefficients relative to `l`
  have p1 := T.ps m; rw [pm, R.pa, R.pb] at p1
  have p2 := T.qs m; rw [pm, R.qb, R.qc] at p2
  have p3 := T.rs m; rw [pm, R.rc, R.ra] at p3
  have q1 := pl p; rw [T.pl, R.pa, R.pb] at q1
  have q2 := pl q; rw [T.ql, R.qb, R.qc] at q2
  have q3 := pl r; rw [T.rl, R.rc, R.ra] at q3
  have sp0 : 0 < sp := by linarith [R.p0]
  have sq0 : 0 < sq := by linarith [R.q0]
  have sr0 : 0 < sr := by linarith [R.r0]
  have c3 : 0 ≤ γ - τ / S * z := by
    have h : 0 ≤ sp * (γ * S - τ * z) := by
      have := mul_le_mul_of_nonneg_left p1 z0.le
      have e : z * (α * sp + β * sp + γ * ⟪p, Y k⟫) = z * (α * sp + β * sp) + γ * (sp - x * sp - y * sp) := by linear_combination (-γ) * q1
      rw [e] at this; rw [hS, hτ]; linarith
    have h' := nonneg_of_mul_nonneg_right h sp0
    have : γ - τ / S * z = (γ * S - τ * z) / S := by field_simp
    rw [this]; exact div_nonneg h' S0.le
  have c1 : 0 ≤ α - τ / S * x := by
    have h : 0 ≤ sq * (α * S - τ * x) := by
      have := mul_le_mul_of_nonneg_left p2 x0.le
      have e : x * (α * ⟪q, Y i⟫ + β * sq + γ * sq) = x * (β * sq + γ * sq) + α * (sq - y * sq - z * sq) := by linear_combination (-α) * q2
      rw [e] at this; rw [hS, hτ]; linarith
    have h' := nonneg_of_mul_nonneg_right h sq0
    have : α - τ / S * x = (α * S - τ * x) / S := by field_simp
    rw [this]; exact div_nonneg h' S0.le
  have c2 : 0 ≤ β - τ / S * y := by
    have h : 0 ≤ sr * (β * S - τ * y) := by
      have := mul_le_mul_of_nonneg_left p3 y0.le
      have e : y * (α * sr + β * ⟪r, Y j⟫ + γ * sr) = y * (α * sr + γ * sr) + β * (sr - x * sr - z * sr) := by linear_combination (-β) * q3
      rw [e] at this; rw [hS, hτ]; linarith
    have h' := nonneg_of_mul_nonneg_right h sr0
    have : β - τ / S * y = (β * S - τ * y) / S := by field_simp
    rw [this]; exact div_nonneg h' S0.le
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = τ / S := ⟨_, rfl⟩
  have hμS : μ * S = τ := by rw [hμ]; field_simp
  rw [← hμ] at c1 c2 c3
  obtain ⟨a, ha⟩ : ∃ a, a = α - μ * x := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = β - μ * y := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = γ - μ * z := ⟨_, rfl⟩
  rw [← ha] at c1; rw [← hb] at c2; rw [← hc] at c3
  have hsum : μ = 1 - a - b - c := by
    have : a + b + c = α + β + γ - μ * (S + 1) := by rw [ha, hb, hc, hS]; ring
    rw [mul_add, hμS, hτ] at this; linarith
  have em' : Y m = (1 - a - b - c) • Y l + a • Y i + b • Y j + c • Y k := by
    rw [← hsum, em, el, ha, hb, hc]; module
  -- the deficits in the plane of `t`
  have dn : a * (s - ⟪n, Y i⟫) + b * (s - ⟪n, Y j⟫) + c * (s - ⟪n, Y k⟫) = 0 := by
    have h1 := pl n; have h2 := pm n
    rw [on l hl] at h1; rw [on m hm] at h2
    rw [ha, hb, hc]
    have : (α + β + γ) * s - s = μ * ((x + y + z) * s - s) := by
      have e1 : (α + β + γ) * s - s = τ * s := by rw [hτ]; ring
      have e2 : (x + y + z) * s - s = S * s := by rw [hS]; ring
      rw [e1, e2, ← hμS]; ring
    linear_combination this + h2 - μ * h1
  have di := mul_nonneg c1 (sub_nonneg.mpr (le i)); have dj := mul_nonneg c2 (sub_nonneg.mpr (le j)); have dk := mul_nonneg c3 (sub_nonneg.mpr (le k))
  have zi : a * (s - ⟪n, Y i⟫) = 0 := by linarith
  have zj : b * (s - ⟪n, Y j⟫) = 0 := by linarith
  have zk : c * (s - ⟪n, Y k⟫) = 0 := by linarith
  have s0 : 0 < s := by linarith
  have notall : ¬(0 < a ∧ 0 < b ∧ 0 < c) := by
    rintro ⟨h1, h2, h3⟩
    have e1 := (mul_eq_zero.mp zi).resolve_left h1.ne'; have e2 := (mul_eq_zero.mp zj).resolve_left h2.ne'; have e3 := (mul_eq_zero.mp zk).resolve_left h3.ne'
    have h := pl n
    rw [on l hl, show ⟪n, Y i⟫ = s by linarith, show ⟪n, Y j⟫ = s by linarith, show ⟪n, Y k⟫ = s by linarith] at h
    have : S * s = 0 := by rw [hS]; linarith
    exact (mul_pos S0 s0).ne' this
  -- one coefficient only: `m` would be on a line through `l` and a corner
  have line : ∀ {w : Label} {a : ℝ}, l ≠ w → m ≠ w → Y m = (1 - a) • Y l + a • Y w → False := by
    intro w a lw mw h
    have h1 : ⟪Y m, Y m⟫ = 1 := self m
    rw [h] at h1
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, self] at h1
    rw [real_inner_comm (Y l) (Y w)] at h1
    have h2 : a * (1 - a) * (1 - ⟪Y l, Y w⟫) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · rcases mul_eq_zero.mp h3 with h3 | h3
      · rw [h3, zero_smul, add_zero, sub_zero, one_smul] at h; exact lm.symm (hy.1 h)
      · rw [h3, zero_smul, zero_add, show a = 1 by linarith, one_smul] at h; exact mw (hy.1 h)
    · linarith [lt1 lw]
  rcases c1.lt_or_eq with a0 | a0 <;> rcases c2.lt_or_eq with b0 | b0 <;> rcases c3.lt_or_eq with c0 | c0
  · exact notall ⟨a0, b0, c0⟩
  · refine crossing A hy cap T.li T.lj T.ij t1 ht hl hm lm.symm mi mj a0 b0 ?_
    rw [em', ← c0, sub_zero, zero_smul, add_zero]
  · refine crossing A hy cap T.lk T.li T.ki t3 ht hl hm lm.symm mk mi c0 a0 ?_
    rw [em', ← b0, zero_smul, add_zero, show (1 : ℝ) - a - 0 - c = 1 - c - a by ring]; abel
  · refine line T.li mi (a := a) ?_
    rw [em', ← b0, ← c0, zero_smul, zero_smul, add_zero, add_zero, sub_zero, sub_zero]
  · refine crossing A hy cap T.lj T.lk T.jk t2 ht hl hm lm.symm mj mk b0 c0 ?_
    rw [em', ← a0, zero_smul, add_zero, show (1 : ℝ) - 0 - b - c = 1 - b - c by ring]
  · refine line T.lj mj (a := b) ?_
    rw [em', ← a0, ← c0, zero_smul, zero_smul, add_zero, add_zero, sub_zero, sub_zero]
  · refine line T.lk mk (a := c) ?_
    rw [em', ← a0, ← b0, zero_smul, zero_smul, add_zero, add_zero, sub_zero, sub_zero]
  · refine line T.li mi (a := 0) ?_
    rw [em', ← a0, ← b0, ← c0]; simp

end
end N19.Pole
