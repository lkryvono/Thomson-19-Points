import N19.Bound.PieceMain
import N19.Bound.PieceTree
import CAP.Face.FastLeaf

/-! # A leaf that passes the fast test bounds the energy -/
noncomputable section
namespace N19.Hull
open Finset CAP.Face CAP.Face.K CaseGeometry
open scoped RealInnerProductSpace
variable {σ : Equiv.Perm Label}
attribute [local irreducible] CAP.Face.pk

/-! ### The harmonic part -/
theorem gmF_sum {Y : Config} (hy : ∀ i, ‖Y i‖ = 1) (num : Label → ℕ) (l : List ℕ) (k : ℕ) :
    0 ≤ ∑ i, ∑ j, (gmF l (num i) (num j) : ℝ) * Zonal.P k ⟪Y i, Y j⟫ := by
  induction l with
  | nil => simp [gmF]
  | cons C l ih =>
    have e : ∀ i j : ℕ, (gmF (C :: l) i j : ℝ) = (lamF C i : ℝ) * lamF C j + gmF l i j := fun i j => by
      unfold gmF; push_cast [List.map_cons, List.sum_cons]; ring
    simp only [e, add_mul, sum_add_distrib]
    exact add_nonneg (zonal_weights (fun i => (lamF C (num i) : ℝ)) hy k) ih

/-- **The harmonic part of all pairs**, for coefficients that are sums of squares and further terms `a`. -/
theorem harmF {Y : Config} (hy : ∀ i, ‖Y i‖ = 1) (num : Label → ℕ) (cols : ℕ → List ℕ) (a : ℕ → ℕ → ℕ → ℤ) (a0 : ∀ l i, a l (num i) (num i) = 0) :
    -(∑ i, ∑ l ∈ range 6, (gmF (cols l) (num i) (num i) : ℝ) / 2 ^ 26) +
      ∑ i, ∑ j, ∑ l ∈ range 6, (a l (num i) (num j) : ℝ) / 2 ^ 26 * Zonal.P (l + 1) ⟪Y i, Y j⟫ ≤
    ∑ i, ∑ j, if i ≠ j then ∑ l ∈ range 6, ((gmF (cols l) (num i) (num j) + a l (num i) (num j) : ℤ) : ℝ) / 2 ^ 26 * Zonal.P (l + 1) ⟪Y i, Y j⟫ else 0 := by
  have one : ∀ i, ⟪Y i, Y i⟫ = (1 : ℝ) := fun i => by rw [real_inner_self_eq_norm_sq, hy]; norm_num
  have split : (∑ i, ∑ j, if i ≠ j then ∑ l ∈ range 6, ((gmF (cols l) (num i) (num j) + a l (num i) (num j) : ℤ) : ℝ) / 2 ^ 26 * Zonal.P (l + 1) ⟪Y i, Y j⟫ else 0) =
      (∑ i, ∑ j, ∑ l ∈ range 6, ((gmF (cols l) (num i) (num j) + a l (num i) (num j) : ℤ) : ℝ) / 2 ^ 26 * Zonal.P (l + 1) ⟪Y i, Y j⟫) -
        ∑ i, ∑ l ∈ range 6, (gmF (cols l) (num i) (num i) : ℝ) / 2 ^ 26 := by
    rw [eq_sub_iff_add_eq, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have : (∑ l ∈ range 6, (gmF (cols l) (num i) (num i) : ℝ) / 2 ^ 26) =
        ∑ j, if i = j then ∑ l ∈ range 6, ((gmF (cols l) (num i) (num j) + a l (num i) (num j) : ℤ) : ℝ) / 2 ^ 26 * Zonal.P (l + 1) ⟪Y i, Y j⟫ else 0 := by
      rw [sum_ite_eq, if_pos (mem_univ _)]
      exact sum_congr rfl fun l _ => by rw [one, Zonal.P_one, mul_one, a0, add_zero]
    rw [this, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · simp [h]
    · simp [h]
  rw [split]
  have g : 0 ≤ ∑ i, ∑ j, ∑ l ∈ range 6, (gmF (cols l) (num i) (num j) : ℝ) / 2 ^ 26 * Zonal.P (l + 1) ⟪Y i, Y j⟫ := by
    have : (∑ i, ∑ j, ∑ l ∈ range 6, (gmF (cols l) (num i) (num j) : ℝ) / 2 ^ 26 * Zonal.P (l + 1) ⟪Y i, Y j⟫) =
        ∑ l ∈ range 6, (∑ i, ∑ j, (gmF (cols l) (num i) (num j) : ℝ) * Zonal.P (l + 1) ⟪Y i, Y j⟫) / 2 ^ 26 := by
      simp only [sum_div]
      symm
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring
    rw [this]
    exact sum_nonneg fun l _ => div_nonneg (gmF_sum hy num _ _) (by positivity)
  have e : (∑ i, ∑ j, ∑ l ∈ range 6, ((gmF (cols l) (num i) (num j) + a l (num i) (num j) : ℤ) : ℝ) / 2 ^ 26 * Zonal.P (l + 1) ⟪Y i, Y j⟫) =
      (∑ i, ∑ j, ∑ l ∈ range 6, (gmF (cols l) (num i) (num j) : ℝ) / 2 ^ 26 * Zonal.P (l + 1) ⟪Y i, Y j⟫) +
        ∑ i, ∑ j, ∑ l ∈ range 6, (a l (num i) (num j) : ℝ) / 2 ^ 26 * Zonal.P (l + 1) ⟪Y i, Y j⟫ := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
    push_cast; ring
  rw [e]; linarith

/-- the series of a pair: the offsets cancel -/
theorem ser_hh {o1 o2 : ℕ} {s : ℕ → ℕ} {g : ℕ → ℤ} (h : ∀ k < 6, (s k : ℤ) = g k + offF o1 o2 k) (t : ℝ) :
    ser leg (hh o1 o2 s) t = ∑ k ∈ range 6, (g k : ℝ) / 2 ^ 26 * Zonal.P (k + 1) t := by
  have c : ∀ k < 6, (s k : ℝ) = g k + offF o1 o2 k := fun k hk => by exact_mod_cast h k hk
  unfold hh
  rw [ser_two, ser_two, ser_two, ser_two, ser_two, ser_two, c 0 (by norm_num), c 1 (by norm_num), c 2 (by norm_num), c 3 (by norm_num), c 4 (by norm_num), c 5 (by norm_num)]
  simp only [ser, List.length_nil, range_zero, sum_empty, sum_range_succ, leg, offF]
  norm_num
  ring

/-! ### The energy -/
/-- **The bound of a certificate**, from what it proves about faces, outer pairs and the harmonic part. -/
theorem energy_of (h11 : S11) (h15 : S15) (h19 : S19) (h23 : S23) {Y : Config} (hY : minimizes Y) (A : Faceted Y) {r : ℕ}
    (hσ : ∀ i j, adjacent A.mask (σ i) (σ j) = adjacent r i j) {n' : ℕ} {L : List Nd} {U : List ℕ} {p : ℕ → ℝ} (p0 : p 0 ≤ -1) (p1 : conp% ≤ p n') {m d : ℕ} {o : ℝ}
    {E : List Ed} {F : List Fa} {Ns : List (ℕ × ℕ × ℕ)} (cb : Comb r E F Ns) {He : ℕ → ℕ → List ℕ} {tr : ℕ → ℕ → ℝ}
    (HS : ∀ y z t, y < 19 → z < 19 → ser leg (He y z) t = ser leg (He z y) t)
    (out : ∀ x ∈ Ns, ∀ t : ℝ, p 0 ≤ t → t ≤ p n' → (x.2.2 : ℝ) / 2 ^ 50 ≤ (√(2 - 2 * t))⁻¹ - ser leg (He x.1 x.2.1) t)
    (fa : ∀ a ∈ F, (isE E a.e1 a.x2 a.x3 = true ∧ isE E a.e2 a.x1 a.x3 = true ∧ isE E a.e3 a.x1 a.x2 = true) ∧
      FaceP leg L U ((180960000 : ℕ) / 100000000) m d o (fun e => He (edAt E e).y (edAt E e).z) tr E a)
    (hr : ∀ e < E.length, InR L (edAt E e).lo (edAt E e).hi (product Y (lb σ (edAt E e).y) (lb σ (edAt E e).z)))
    {Z : ℝ} (harm : Z ≤ ∑ i, ∑ j, if i ≠ j then ser leg (He (nu σ i) (nu σ j)) ⟪Y i, Y j⟫ else 0) :
    2 * ((((Ns.map fun x => x.2.2).sum : ℕ) : ℝ) / 2 ^ 50) + ((((F.map fun a => a.k).sum : ℕ) : ℝ) / 2 ^ 26 - F.length * (o + o + o)) -
      2 * Real.pi * ((19 * m + ((∑ i ∈ range 19, ln d i : ℕ) : ℝ)) / 2 ^ 10) + Z ≤ 2 * energy Y := by
  have un := hY.1.2
  have cap : Cap Y cap% := h19 Y hY
  have fac := h15 Y hY A
  have dist : ∀ i j, ‖Y i - Y j‖ = √(2 - 2 * product Y i j) := fun i j => by
    rw [← show chord Y i j ^ 2 = 2 - 2 * product Y i j from chord_sq un i j]; exact (Real.sqrt_sq (norm_nonneg _)).symm
  have isS : ∀ a ∈ F, ∀ q ∈ sides a, isE E q.2.2.2.1 q.2.1 q.2.2.1 = true := fun a ha q hq => by
    obtain ⟨⟨g1, g2, g3⟩, -⟩ := fa a ha
    rcases mem_sides.mp hq with rfl | rfl | rfl
    exacts [g1, g2, g3]
  have cover : ∀ S ∈ A.tiles, ∃ i, fk σ F i = S := fun S hS => fk_cover hσ cb hY.1 cap fac hS
  classical
  have H := hull_abs h15 h19 hY A (e := eY Y σ He) (t := tY Y σ L U F tr) (w := fun v => m / 2 ^ 10 + (ln d (nu σ v) : ℕ) / 2 ^ 10)
    (f := at_ (fk σ F) fun i => (F[i].k : ℝ) / 2 ^ 26 - (o + o + o)) (κ := fun y z => at_ (nk σ Ns) (fun i => (Ns[i].2.2 : ℝ) / 2 ^ 50) {y, z})
    (E0 := Z)
    (fun y z => by unfold eY; rw [prod_symm Y y z, HS _ _ _ (nu_lt y) (nu_lt z)])
    (fun x y z => by unfold tY; rw [tra_symm x y z, prod_symm Y y z, quo_swap (product Y z y) (product Y x z)])
    ?_ ?_ ?_ ?_
  · -- the sums
    have s1 := at_sum (k := fk σ F) (fun i => (F[i].k : ℝ) / 2 ^ 26 - (o + o + o)) (fk_tile hσ cb fac)
    rw [sum_sub_distrib, ← sum_div, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at s1
    have k1 : (∑ i : Fin F.length, (F[i].k : ℝ)) = ((F.map fun a => a.k).sum : ℕ) := by
      rw [Nat.cast_list_sum, List.map_map]; exact (list_sum_fin F fun a => (a.k : ℝ)).symm
    have s2 := nk_sum hσ cb fun i => (Ns[i].2.2 : ℝ) / 2 ^ 50
    have k2 : (∑ i : Fin Ns.length, (Ns[i].2.2 : ℝ) / 2 ^ 50) = (((Ns.map fun x => x.2.2).sum : ℕ) : ℝ) / 2 ^ 50 := by
      rw [← sum_div, Nat.cast_list_sum, List.map_map]; exact congrArg (· / (2 : ℝ) ^ 50) (list_sum_fin Ns fun a => (a.2.2 : ℝ)).symm
    have s3 : (∑ v : Label, ((m : ℝ) / 2 ^ 10 + (ln d (nu σ v) : ℕ) / 2 ^ 10)) = (19 * m + ((∑ i ∈ range 19, ln d i : ℕ) : ℝ)) / 2 ^ 10 := by
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, ← sum_div, sum_nu (σ := σ) (fun i => ((ln d i : ℕ) : ℝ)), nsmul_eq_mul]
      push_cast; ring
    rw [s1, s2, s3, k1, k2] at H
    refine le_trans (le_of_eq ?_) H
    ring
  · -- transfers
    intro x x' y z xx t1 t2
    have c1 := tra_cancel (L := L) (tr := tr) cb cover isS xx t1 t2
    have c23 := (h23 Y hY A y z x x' xx t1 t2).1
    rw [corner_quo un, corner_quo un] at c23
    have := mul_nonneg (mu_nonneg L U (product Y y z)) c23
    unfold tY
    linarith
  · -- faces
    intro S hS
    obtain ⟨i, rfl⟩ := cover S hS
    have ma := List.getElem_mem i.2
    refine ⟨_, _, _, rfl, (le_of_eq (at_eq (fk_inj cb) _ i)).trans ?_⟩
    exact face_geo (He := He) cb hY.1 cap (fun y z t hy hz => HS y z t hy hz) ma (fk_tile hσ cb fac i) (fa _ ma).1 (fa _ ma).2 hr
  · -- pairs that are no edges
    intro y z yz ed
    obtain ⟨i, key, j⟩ := nk_cover hσ cb yz ed
    have up : product Y y z ≤ p n' := by
      have nc : ¬Contact Y y z := fun h => ed (h11 Y hY A y z h)
      have : con% < chord Y y z := by by_contra! c; exact nc ⟨yz, c⟩
      have q : chord Y y z ^ 2 = 2 - 2 * product Y y z := chord_sq un y z
      refine le_trans ?_ p1
      nlinarith
    have b := out _ (List.getElem_mem i.2) (product Y y z) (p0.trans (prod_ge un y z)) up
    refine le_trans (le_of_eq ?_) (b.trans (le_of_eq ?_))
    · rw [← key]; exact at_eq (nk_inj cb) _ i
    · unfold eY
      rcases j with ⟨j1, j2⟩ | ⟨j1, j2⟩
      · rw [show (Ns[i.val]).1 = nu σ y from j1, show (Ns[i.val]).2.1 = nu σ z from j2]
      · rw [show (Ns[i.val]).1 = nu σ z from j1, show (Ns[i.val]).2.1 = nu σ y from j2, HS _ _ _ (nu_lt z) (nu_lt y)]
  · -- harmonic part
    refine harm.trans (le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_))
    split_ifs with ij
    · unfold eY; rw [dist]; show _ = _ - (_ - ser leg _ ⟪Y i, Y j⟫); ring
    · rfl

/-! ### The numbers of a leaf as lists -/
/-- the leaf in the form of `pcOf`: bounds of the outer pairs, turns and bounds of the faces -/
def lfOf (l : Lq) (tu Ks : ℕ → ℕ) : Lf := ⟨l.m, nuL l, l.d, [], ⟨0, 0⟩, [], [], (List.range 120).map fun k => ln l.ks k * 262144, (List.range 34).map tu,
  (List.range 34).map fun k => 2147483648 - Ks k⟩
theorem sum_range_list (n : ℕ) (f : ℕ → ℕ) : ((List.range n).map f).sum = ∑ k ∈ range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

/-- the constants of the final test; `oc`, `s0`, `o1`, `o2`: offsets -/
structure CqF (q : Cq) (s0 o1 o2 oc : ℕ) : Prop where
  P2 : Real.pi * 2 ^ 41 ≤ q.P2
  os : q.os + 102 * (oc + 65535 * s0 * 8388608) = 34 * 36028797018963968 + 19 * (o1 + 5 * o2) * 16777216

theorem fin_real2 {N K oc s0 Pi z Tr Ad P2 U2 bk os o3 E Dg : ℝ}
    (key : 2 * (N * 262144 / 2 ^ 50) + ((34 * 2147483648 - K) / 2 ^ 26 - 34 * (oc / 2 ^ 50 + 65535 * s0 / 2 ^ 27 + (oc / 2 ^ 50 + 65535 * s0 / 2 ^ 27) + (oc / 2 ^ 50 + 65535 * s0 / 2 ^ 27))) -
      2 * Pi * (z / 2 ^ 10) + (-(Tr / 2 ^ 26) + Ad) ≤ 2 * E) (fin : U2 + bk + K * 16777216 + Dg * 16777216 + P2 * z ≤ N * 524288 + os)
    (hos : os + 102 * (oc + 65535 * s0 * 8388608) = 1224979098644774912 + 19 * o3 * 16777216) (dg : Dg = Tr + 19 * o3) (pz : Pi * 2 ^ 41 * z ≤ P2 * z) :
    (U2 + bk) / 2 ^ 50 + Ad ≤ 2 * E := by
  have k2 := mul_le_mul_of_nonneg_right key (by norm_num : (0 : ℝ) ≤ 2 ^ 50)
  have r : (2 * (N * 262144 / 2 ^ 50) + ((34 * 2147483648 - K) / 2 ^ 26 - 34 * (oc / 2 ^ 50 + 65535 * s0 / 2 ^ 27 + (oc / 2 ^ 50 + 65535 * s0 / 2 ^ 27) + (oc / 2 ^ 50 + 65535 * s0 / 2 ^ 27))) -
      2 * Pi * (z / 2 ^ 10) + (-(Tr / 2 ^ 26) + Ad)) * 2 ^ 50 =
      N * 524288 + 1224979098644774912 - K * 16777216 - 102 * (oc + 65535 * s0 * 8388608) - Pi * 2 ^ 41 * z - Tr * 16777216 + Ad * 2 ^ 50 := by ring
  rw [r] at k2
  subst dg
  have : (U2 + bk + Ad * 2 ^ 50) ≤ 2 * E * 2 ^ 50 := by linarith
  have e : (U2 + bk) / 2 ^ 50 + Ad = (U2 + bk + Ad * 2 ^ 50) / 2 ^ 50 := by ring
  rw [e, div_le_iff₀ (by positivity)]
  exact this

theorem cert_energy (h11 : S11) (h15 : S15) (h19 : S19) (h23 : S23) {Y : Config} (hY : minimizes Y) (A : Faceted Y) {h : Hd} (H : HdP h)
    (hσ : ∀ i j, adjacent A.mask (σ i) (σ j) = adjL h i j) {far n' : ℕ} {L : List Nd} {R : List Row} {hats : List ℕ} {p : ℕ → ℝ} {s0 o1 o2 oc : ℕ} {q : Cq}
    (P : CqP leg 180960000 far n' L R hats p s0 o1 o2 oc q) (Q : CqF q s0 o1 o2 oc) (p0 : p 0 ≤ -1) (p1 : conp% ≤ p n') {lo hi : ℕ}
    (box : ∀ e < 51, InR L (l8 lo e) (l8 hi e) (product Y (lb σ (h.E.getD e (0, 0)).1) (lb σ (h.E.getD e (0, 0)).2))) {l : Lq} {Bs : List Bq} {D E F : Bq → ℕ → ℕ → ℕ}
    (hb : ∀ x ∈ (List.zip l.mu Bs), BqP x.2 (D x.2) (E x.2) (F x.2)) (b0 : ∀ x ∈ (List.zip l.mu Bs), ∀ i < 19, D x.2 i i = 0 ∧ E x.2 i i = 0 ∧ F x.2 i i = 0)
    (bs : ∀ x ∈ (List.zip l.mu Bs), ∀ i < 19, ∀ j < 19, D x.2 i j = D x.2 j i ∧ E x.2 i j = E x.2 j i ∧ F x.2 i j = F x.2 j i)
    {s : ℕ → ℕ → ℕ → ℕ} {tr : ℕ → ℕ → ℝ} {tu Ks : ℕ → ℕ} (t : Cert leg 180960000 n' L hats p s0 o1 o2 oc q h lo hi l Bs D E F s tr tu Ks) :
    ((q.U2 : ℝ) + (((List.zip l.mu Bs).map fun p => p.1 * p.2.k).sum : ℕ)) / 2 ^ 50 +
      ∑ i, ∑ j, ∑ k ∈ range 6, (balA D E F (List.zip l.mu Bs) k (nu σ i) (nu σ j) : ℝ) / 2 ^ 26 * Zonal.P (k + 1) ⟪Y i, Y j⟫ ≤ 2 * energy Y := by
  obtain ⟨sv, out, fa, fin⟩ := t
  -- symmetry of the coefficients
  have as : ∀ k, ∀ i < 19, ∀ j < 19, balA D E F (List.zip l.mu Bs) k i j = balA D E F (List.zip l.mu Bs) k j i := fun k i hi j hj => by
    have c : ∀ G : Bq → ℕ → ℕ → ℕ, (∀ x ∈ (List.zip l.mu Bs), G x.2 i j = G x.2 j i) → ((List.zip l.mu Bs).map fun p => p.1 * G p.2 i j) = (List.zip l.mu Bs).map fun p => p.1 * G p.2 j i := fun G hG =>
      List.map_congr_left fun x hx => by rw [hG x hx]
    unfold balA
    rw [c D fun x hx => (bs x hx i hi j hj).1, c E fun x hx => (bs x hx i hi j hj).2.1, c F fun x hx => (bs x hx i hi j hj).2.2]
  have ad : ∀ k, ∀ i < 19, balA D E F (List.zip l.mu Bs) k i i = 0 := fun k i hi => by
    have c : ∀ G : Bq → ℕ → ℕ → ℕ, (∀ x ∈ (List.zip l.mu Bs), G x.2 i i = 0) → ((List.zip l.mu Bs).map fun p => p.1 * G p.2 i i).sum = 0 := fun G hG =>
      List.sum_eq_zero fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; rw [hG y hy, mul_zero]
    unfold balA
    rw [c D fun x hx => (b0 x hx i hi).1, c E fun x hx => (b0 x hx i hi).2.1, c F fun x hx => (b0 x hx i hi).2.2]
    split_ifs <;> simp
  have gs : ∀ (l : List ℕ) (i j : ℕ), gmF l i j = gmF l j i := fun l i j => by unfold gmF; exact congrArg List.sum (List.map_congr_left fun C _ => mul_comm _ _)
  let He : ℕ → ℕ → List ℕ := fun y z => hh o1 o2 fun k => s k y z
  have pair : ∀ (y z : ℕ) (t : ℝ), y < 19 → z < 19 → ser leg (He y z) t = ∑ k ∈ range 6, ((gmF (colsF l k) y z + balA D E F (List.zip l.mu Bs) k y z : ℤ) : ℝ) / 2 ^ 26 * Zonal.P (k + 1) t :=
    fun y z t hy hz => ser_hh (g := fun k => gmF (colsF l k) y z + balA D E F (List.zip l.mu Bs) k y z) (fun k hk => by rw [sv k hk y hy z hz]; ring) t
  have HS : ∀ (y z : ℕ) (t : ℝ), y < 19 → z < 19 → ser leg (He y z) t = ser leg (He z y) t := fun y z t hy hz => by
    rw [pair y z t hy hz, pair z y t hz hy]
    exact sum_congr rfl fun k _ => by rw [gs, as k y hy z hz]
  -- the triangulation in lists
  have l1 : (lfOf l tu Ks).kn.length = h.N.length := by rw [H.lN]; simp [lfOf]
  have l2 : (lfOf l tu Ks).tu.length = h.F.length := by rw [H.lF]; simp [lfOf]
  have l3 : (lfOf l tu Ks).kf.length = h.F.length := by rw [H.lF]; simp [lfOf]
  have cb := comb H (lo := lo) (hi := hi) l1 l2 l3
  have nN : ∀ i (hi' : i < (pcOf h lo hi (lfOf l tu Ks)).Ns.length), (pcOf h lo hi (lfOf l tu Ks)).Ns[i] = ((h.N.getD i (0, 0)).1, (h.N.getD i (0, 0)).2, ln l.ks i * 262144) := fun i hi' => by
    have i1 : i < 120 := by rw [← cb.nN]; exact hi'
    have i2 : i < h.N.length := by rw [H.lN]; exact i1
    have : (pcOf h lo hi (lfOf l tu Ks)).Ns[i] = (h.N[i].1, h.N[i].2, ((List.range 120).map fun k => ln l.ks k * 262144)[i]'(by simpa using i1)) :=
      zw_get (f := fun (p : ℕ × ℕ) (k : ℕ) => (p.1, p.2, k)) hi' i2 (by rw [l1, H.lN]; exact i1)
    rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i2]; simp
  have nF : ∀ i (hi' : i < (pcOf h lo hi (lfOf l tu Ks)).F.length), (pcOf h lo hi (lfOf l tu Ks)).F[i] = turn (h.F.getD i fd0) (tu i) (2147483648 - Ks i) := fun i hi' => by
    have i1 : i < 34 := by rw [← cb.nT]; exact hi'
    have i2 : i < h.F.length := by rw [H.lF]; exact i1
    have lz : i < (List.zip (lfOf l tu Ks).tu (lfOf l tu Ks).kf).length := by rw [List.length_zip, l2, l3]; omega
    have := zw_get (f := fun (f : Fd) (p : ℕ × ℕ) => turn f p.1 p.2) (l := h.F) (m := List.zip (lfOf l tu Ks).tu (lfOf l tu Ks).kf) hi' i2 lz
    refine this.trans ?_
    rw [List.getElem_zip, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i2]
    simp [lfOf]
  have gE : ∀ e < 51, (edAt (pcOf h lo hi (lfOf l tu Ks)).E e).y = (h.E.getD e (0, 0)).1 ∧ (edAt (pcOf h lo hi (lfOf l tu Ks)).E e).z = (h.E.getD e (0, 0)).2 ∧
      (edAt (pcOf h lo hi (lfOf l tu Ks)).E e).lo = l8 lo e ∧ (edAt (pcOf h lo hi (lfOf l tu Ks)).E e).hi = l8 hi e := fun e he => by
    have := edsK_get (lo := lo) (hi := hi) (i := 0) (s := []) (t := []) (E := h.E) (e := e) (by rw [H.lE]; exact he)
    rwa [zero_add] at this
  have key := energy_of (He := He) (tr := tr) (Z := -(∑ i, ∑ l' ∈ range 6, (gmF (colsF l l') (nu σ i) (nu σ i) : ℝ) / 2 ^ 26) +
      ∑ i, ∑ j, ∑ l' ∈ range 6, (balA D E F (List.zip l.mu Bs) l' (nu σ i) (nu σ j) : ℝ) / 2 ^ 26 * Zonal.P (l' + 1) ⟪Y i, Y j⟫)
    h11 h15 h19 h23 hY A (r := graphWord (adjL h)) (fun i j => by rw [adjacent_graphWord]; exact hσ i j) p0 p1 (L := L) (U := uL 50 (nuL l) hats) (m := l.m) (d := l.d)
    (o := (oc : ℝ) / 2 ^ 50 + 65535 * s0 / 2 ^ 27) cb HS (fun x hx t t0 t1 => ?_) (fun a ha => ?_) (fun e he => ?_) ?_
  · -- the final test
    rw [cb.nT] at key
    have sN : ((pcOf h lo hi (lfOf l tu Ks)).Ns.map fun x => x.2.2).sum = (∑ k ∈ range 120, ln l.ks k) * 262144 := by
      have : (pcOf h lo hi (lfOf l tu Ks)).Ns.map (fun x => x.2.2) = (List.range 120).map fun k => ln l.ks k * 262144 := by
        refine List.ext_getElem (by rw [List.length_map, cb.nN]; simp) fun i h1 h2 => ?_
        rw [List.getElem_map, nN i (by simpa using h1)]; simp
      rw [this, sum_range_list, sum_mul]
    have sF : ((pcOf h lo hi (lfOf l tu Ks)).F.map fun a => a.k).sum = ∑ k ∈ range 34, (2147483648 - Ks k) := by
      have : (pcOf h lo hi (lfOf l tu Ks)).F.map (fun a => a.k) = (List.range 34).map fun k => 2147483648 - Ks k := by
        refine List.ext_getElem (by rw [List.length_map, cb.nT]; simp) fun i h1 h2 => ?_
        rw [List.getElem_map, nF i (by simpa using h1)]
        simp only [List.getElem_map, List.getElem_range]
        match tu i with
        | 0 => rfl
        | 1 => rfl
        | _ + 2 => rfl
      rw [this, sum_range_list]
    have sF' : ((∑ k ∈ range 34, (2147483648 - Ks k) : ℕ) : ℝ) = 34 * 2147483648 - ((∑ k ∈ range 34, Ks k : ℕ) : ℝ) := by
      have kc : ∀ k ∈ range 34, ((2147483648 - Ks k : ℕ) : ℝ) = 2147483648 - Ks k := fun k hk => by
        have := (fa k (by rw [H.lF]; exact mem_range.mp hk)).1
        generalize Ks k = v at this
        have e : (2147483648 - v) + v = 2147483648 := by omega
        have := congrArg (Nat.cast (R := ℝ)) e
        push_cast at this
        linarith
      rw [Nat.cast_sum, sum_congr rfl kc, sum_sub_distrib, sum_const, card_range, Nat.cast_sum]
      simp
    -- the diagonal
    have dg : ((∑ i ∈ range 19, ht fun k => s k i i : ℕ) : ℝ) = (∑ i, ∑ l' ∈ range 6, (gmF (colsF l l') (nu σ i) (nu σ i) : ℝ)) + 19 * (o1 + 5 * o2) := by
      rw [sum_nu (σ := σ) (fun i => ∑ l' ∈ range 6, (gmF (colsF l l') i i : ℝ)), Nat.cast_sum]
      have : ∀ i ∈ range 19, ((ht fun k => s k i i : ℕ) : ℝ) = (∑ l' ∈ range 6, (gmF (colsF l l') i i : ℝ)) + (o1 + 5 * o2) := fun i hi => by
        have hi := mem_range.mp hi
        have c : ∀ k < 6, (s k i i : ℝ) = gmF (colsF l k) i i + offF o1 o2 k := fun k hk => by
          have := sv k hk i hi i hi
          rw [ad k i hi, add_zero] at this
          exact_mod_cast this
        unfold ht
        push_cast
        rw [c 0 (by norm_num), c 1 (by norm_num), c 2 (by norm_num), c 3 (by norm_num), c 4 (by norm_num), c 5 (by norm_num)]
        simp only [sum_range_succ, range_zero, sum_empty, offF]
        norm_num; ring
      rw [sum_congr rfl this, sum_add_distrib, sum_const, card_range]
      push_cast; ring
    rw [sN, sF, sF'] at key
    rw [H.lN] at fin
    have fin := (Nat.cast_le (α := ℝ)).mpr fin
    have os := congrArg (Nat.cast (R := ℝ)) Q.os
    rw [show (∑ i, ∑ l' ∈ range 6, (gmF (colsF l l') (nu σ i) (nu σ i) : ℝ) / 2 ^ 26) = (∑ i, ∑ l' ∈ range 6, (gmF (colsF l l') (nu σ i) (nu σ i) : ℝ)) / 2 ^ 26 by
      simp only [sum_div]] at key
    push_cast at fin os dg key
    push_cast
    generalize (∑ i, ∑ l' ∈ range 6, (gmF (colsF l l') (nu σ i) (nu σ i) : ℝ)) = Tr at *
    generalize (∑ i, ∑ j, ∑ l' ∈ range 6, (balA D E F (List.zip l.mu Bs) l' (nu σ i) (nu σ j) : ℝ) / 2 ^ 26 * Zonal.P (l' + 1) ⟪Y i, Y j⟫) = Ad at *
    generalize (∑ i ∈ range 19, ((ht fun k => s k i i : ℕ) : ℝ)) = Dg at *
    have z0 : (0 : ℝ) ≤ 19 * l.m + ∑ i ∈ range 19, (ln l.d i : ℝ) :=
      add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (sum_nonneg fun i _ => Nat.cast_nonneg _)
    have pz := mul_le_mul_of_nonneg_right Q.P2 z0
    generalize (19 * (l.m : ℝ) + ∑ i ∈ range 19, (ln l.d i : ℝ)) = z at *
    generalize (∑ k ∈ range 34, (Ks k : ℝ)) = K' at *
    generalize (∑ k ∈ range 120, (ln l.ks k : ℝ)) = N' at *
    generalize ((((List.zip l.mu Bs).map fun p => p.1 * p.2.k).sum : ℕ) : ℝ) = bk at *
    exact fin_real2 key fin os dg pz
  · -- outer pairs
    obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hx
    rw [nN i hi']
    have i1 : i < h.N.length := by rw [H.lN, ← cb.nN]; exact hi'
    exact out i i1 t t0 t1
  · -- faces
    obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem ha
    have i1 : i < h.F.length := by rw [H.lF, ← cb.nT]; exact hi'
    rw [nF i hi']
    refine ⟨?_, (fa i i1).2⟩
    have mF : h.F.getD i fd0 ∈ h.F := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i1]; exact List.getElem_mem i1
    obtain ⟨-, ⟨f1, f2, f3⟩, g1, g2, g3⟩ := H.F _ mF
    have e1 : ∀ {e a b : ℕ}, e < 51 → h.E.getD e (0, 0) = (a, b) → isE (pcOf h lo hi (lfOf l tu Ks)).E e a b = true ∧ isE (pcOf h lo hi (lfOf l tu Ks)).E e b a = true := fun {e a b} he q => by
      rw [isE_iff, isE_iff, (gE e he).1, (gE e he).2.1, q]; exact ⟨.inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩⟩
    match tu i with
    | 0 => exact ⟨(e1 f1 g1).1, (e1 f2 g2).1, (e1 f3 g3).1⟩
    | 1 => exact ⟨(e1 f2 g2).2, (e1 f3 g3).2, (e1 f1 g1).1⟩
    | _ + 2 => exact ⟨(e1 f3 g3).1, (e1 f1 g1).2, (e1 f2 g2).2⟩
  · -- the box
    have he : e < 51 := by have : (pcOf h lo hi (lfOf l tu Ks)).E.length = h.E.length := edsK_len; rw [this, H.lE] at he; exact he
    obtain ⟨g1, g2, g3, g4⟩ := gE e he
    rw [g1, g2, g3, g4]; exact box e he
  · -- the harmonic part
    refine (harmF hY.1.2 (nu σ) (colsF l) (balA D E F (List.zip l.mu Bs)) fun k i => ad k _ (nu_lt i)).trans (le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_))
    split_ifs
    · rw [pair _ _ _ (nu_lt i) (nu_lt j)]
    · rfl
/-- the ends of the edges and of the other pairs -/
theorem ends_ok {h : Hd} (H : HdP h) : (∀ p ∈ h.E, p.1 < 19 ∧ p.2 < 19 ∧ p.1 ≠ p.2) ∧ ∀ p ∈ h.N, p.1 < 19 ∧ p.2 < 19 ∧ p.1 ≠ p.2 :=
  ⟨fun p hp => by have := H.E p hp; omega, fun p hp => by have := H.N p hp; omega⟩
/-- **The energy of a minimizer in the box of a leaf.** -/
theorem fast_energy (h11 : S11) (h15 : S15) (h19 : S19) (h23 : S23) {Y : Config} (hY : minimizes Y) (A : Faceted Y) {h : Hd} (H : HdP h)
    (hσ : ∀ i j, adjacent A.mask (σ i) (σ j) = adjL h i j) {far n' : ℕ} {L : List Nd} {R : List Row} {hats : List ℕ} {p : ℕ → ℝ} {s0 o1 o2 oc : ℕ} {q : Cq}
    (P : CqP leg 180960000 far n' L R hats p s0 o1 o2 oc q) (Q : CqF q s0 o1 o2 oc) (p0 : p 0 ≤ -1) (p1 : conp% ≤ p n') {lo hi : ℕ}
    (box : ∀ e < 51, InR L (l8 lo e) (l8 hi e) (product Y (lb σ (h.E.getD e (0, 0)).1) (lb σ (h.E.getD e (0, 0)).2))) {l : Lq} {Bs : List Bq} {D E F : Bq → ℕ → ℕ → ℕ}
    (hb : ∀ x ∈ (List.zip l.mu Bs), BqP x.2 (D x.2) (E x.2) (F x.2)) (b0 : ∀ x ∈ (List.zip l.mu Bs), ∀ i < 19, D x.2 i i = 0 ∧ E x.2 i i = 0 ∧ F x.2 i i = 0)
    (bs : ∀ x ∈ (List.zip l.mu Bs), ∀ i < 19, ∀ j < 19, D x.2 i j = D x.2 j i ∧ E x.2 i j = E x.2 j i ∧ F x.2 i j = F x.2 j i)
    (t : leafF q (hqOf h) Bs lo hi l = true) :
    ((q.U2 : ℝ) + (((List.zip l.mu Bs).map fun p => p.1 * p.2.k).sum : ℕ)) / 2 ^ 50 +
      ∑ i, ∑ j, ∑ k ∈ range 6, (balA D E F (List.zip l.mu Bs) k (nu σ i) (nu σ j) : ℝ) / 2 ^ 26 * Zonal.P (k + 1) ⟪Y i, Y j⟫ ≤ 2 * energy Y :=
  let ⟨_, _, _, C, _⟩ := leafF_sound P (ends_ok H).1 (ends_ok H).2 H.lE H.lF (fun f hf => (H.F f hf).2.1) hb t
  cert_energy h11 h15 h19 h23 hY A H hσ P Q p0 p1 box hb b0 bs C
end N19.Hull
