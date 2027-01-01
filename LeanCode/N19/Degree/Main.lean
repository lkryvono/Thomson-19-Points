import N19.Degree.Parts

/-! # No vertex of large degree: from the tests of a certificate -/
noncomputable section
namespace N19.Deg
open Finset CAP.Face CAP.Face.K CaseGeometry N19.Hull N19.Lab CAP.Census
open scoped RealInnerProductSpace
attribute [local irreducible] CAP.Face.pk

/-- the diagonal of the series at a label -/
def dia (l : Lq) (i : ℕ) : ℤ := ∑ k ∈ range 6, gmF (colsF l k) i i
/-- the numbers of the points with the four flags -/
def cnt (d k F : ℕ) : ℕ := if F = 0 then 1 else if F = 1 then k else if F = 2 then d - k else 18 - d
/-- The numbers of the last tests: `σ` for the flags, `lam` for the degrees, `D`: the diagonal at the labels. -/
structure Ln where
  (σ : List ℤ) (lam : ℤ) (D : List ℤ)
/-- **The test of a point** with the label `i` and the degree `g`. -/
def VtP (l : Lq) (n : Dn) (cb : Bool) (al : List Bool) (d P2 : ℕ) (e : Ln) : Prop :=
  ∀ i < 7, ∀ g < d + 1, al.getD i false = false ∨ g < 4 ∨ (i = 0 ∧ g ≠ d) ∨ (cb = true ∧ i = 5 ∧ 5 < g) ∨ (i = 6 ∧ g < 6) ∨
    e.σ.getD (flg i) 0 + e.lam * ((g : ℤ) - 6) ≤ ((g : ℤ) * (n.q0.getD i 0 : ℤ) + (if flg i = 1 ∨ flg i = 2 then 2 * ((n.q1.getD i 0 : ℤ) - (n.q0.getD i 0 : ℤ)) else 0) - e.D.getD i 0) * 16777216 -
      (P2 : ℤ) * ((l.m : ℤ) + (ln l.d i : ℤ))
/-- the test of the points as a Boolean function -/
def vtB (l : Lq) (n : Dn) (cb : Bool) (al : List Bool) (d P2 : ℕ) (e : Ln) : Bool :=
  allN 7 fun i => allN (d + 1) fun g => !(al.getD i false) || (Nat.blt g 4 || ((Nat.beq i 0 && !(Nat.beq g d)) || ((cb && (Nat.beq i 5 && Nat.blt 5 g)) || ((Nat.beq i 6 && Nat.blt g 6) ||
    decide (e.σ.getD (flg i) 0 + e.lam * ((g : ℤ) - 6) ≤ ((g : ℤ) * (n.q0.getD i 0 : ℤ) + (if flg i = 1 ∨ flg i = 2 then 2 * ((n.q1.getD i 0 : ℤ) - (n.q0.getD i 0 : ℤ)) else 0) - e.D.getD i 0) * 16777216 -
      (P2 : ℤ) * ((l.m : ℤ) + (ln l.d i : ℤ)))))))
theorem VtP.of {l : Lq} {n : Dn} {cb : Bool} {al : List Bool} {d P2 : ℕ} {e : Ln} (h : vtB l n cb al d P2 e = true) : VtP l n cb al d P2 e := fun i hi g hg => by
  have t := allN_iff.mp (allN_iff.mp h i hi) g hg
  have lt : ∀ a b : ℕ, Nat.blt a b = true → a < b := fun a b => Nat.le_of_ble_eq_true
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at t
  rcases t with t | t | t | t | t | t
  · exact .inl (by simpa using t)
  · exact .inr (.inl (lt _ _ t))
  · rw [Bool.and_eq_true] at t; exact .inr (.inr (.inl ⟨Nat.eq_of_beq_eq_true t.1, fun q => by rw [q, Nat.beq_refl] at t; simp at t⟩))
  · rw [Bool.and_eq_true, Bool.and_eq_true] at t; exact .inr (.inr (.inr (.inl ⟨t.1, Nat.eq_of_beq_eq_true t.2.1, lt _ _ t.2.2⟩)))
  · rw [Bool.and_eq_true] at t; exact .inr (.inr (.inr (.inr (.inl ⟨Nat.eq_of_beq_eq_true t.1, lt _ _ t.2⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (of_decide_eq_true t)))))
/-- **The last inequality.** -/
def FiP (n : Dn) (d k s0 oc U2 : ℕ) (e : Ln) : Prop :=
  (U2 : ℤ) + 102 * ((oc : ℤ) + 65535 * s0 * 8388608) ≤ ((∑ F ∈ range 4, ∑ H ∈ range 4, (cnt d k F : ℤ) * cnt d k H * hh4 n F H) - ∑ F ∈ range 4, (cnt d k F : ℤ) * hh4 n F F) * 16777216 +
    (∑ F ∈ range 4, (cnt d k F : ℤ) * e.σ.getD F 0) - 12 * e.lam

section
variable {Y : Config} {A : Faceted Y} {T : Tri Label} {L : List Nd} {n0 : ℕ} {cb : Bool} {P : Label}
open Classical in
/-- sums over the points by their flags -/
theorem flag_sum (c : Compat A T) {d k : ℕ} (hd : (A.atlas.nbr P).card = d) (hk : (univ.filter fun v => flg (labP A L n0 cb P v) = 1).card = k) (φ : ℕ → ℝ) :
    ∑ v, φ (flg (labP A L n0 cb P v)) = ∑ F ∈ range 4, (cnt d k F : ℝ) * φ F := by
  have F := labP_flg (A := A) (L := L) (n0 := n0) (cb := cb) (P := P)
  set f : Label → ℕ := fun v => flg (labP A L n0 cb P v) with hf
  have lt : ∀ v ∈ (univ : Finset Label), f v ∈ range 4 := fun v _ => by
    refine mem_range.mpr (flg_lt ?_)
    unfold labP; split_ifs <;> norm_num
  rw [← sum_fiberwise_of_maps_to lt]
  refine sum_congr rfl fun G hG => ?_
  rw [sum_congr rfl fun v hv => show φ (flg (labP A L n0 cb P v)) = φ G by rw [show flg (labP A L n0 cb P v) = G from (mem_filter.mp hv).2], sum_const, nsmul_eq_mul]
  congr 1
  -- the numbers of the points
  have ir : ¬A.Edge P P := fun e => ((A.edge ..).mp e).1 rfl
  have c0 : (univ.filter fun v => f v = 0).card = 1 := by
    rw [show (univ.filter fun v => f v = 0) = {P} by ext v; rw [mem_filter, mem_singleton]; exact ⟨fun h => (F v).1.mp h.2, fun h => ⟨mem_univ _, (F v).1.mpr h⟩⟩, card_singleton]
  have nb : (univ.filter fun v => A.Edge P v).card = d := by
    rw [← hd, A.nbr_eq]; congr 1; ext z
    rw [mem_filter, A.neighbor_iff]; exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  have c12 : (univ.filter fun v => f v = 1).card + (univ.filter fun v => f v = 2).card = d := by
    rw [← nb, ← card_union_of_disjoint (disjoint_filter.mpr fun v _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by norm_num))]
    congr 1; ext v
    rw [mem_union, mem_filter, mem_filter, mem_filter]
    have ne : A.Edge P v → v ≠ P := fun e h => by subst h; exact ir e
    constructor
    · rintro (h | h)
      · exact ⟨mem_univ _, ((F v).2.1.mp h.2).2.1⟩
      · exact ⟨mem_univ _, ((F v).2.2.1.mp h.2).2.1⟩
    · intro h
      by_cases s : Short L n0 P Y v
      · exact .inl ⟨mem_univ _, (F v).2.1.mpr ⟨ne h.2, h.2, s⟩⟩
      · exact .inr ⟨mem_univ _, (F v).2.2.1.mpr ⟨ne h.2, h.2, s⟩⟩
  have tot : ∑ G ∈ range 4, (univ.filter fun v => f v = G).card = 19 := by
    rw [← card_eq_sum_card_fiberwise lt, card_univ, Fintype.card_fin]
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero] at tot
  have hk : (univ.filter fun v => f v = 1).card = k := hk
  have : (univ.filter fun v => f v = G).card = cnt d k G := by
    have := mem_range.mp hG
    unfold cnt
    rcases (by omega : G = 0 ∨ G = 1 ∨ G = 2 ∨ G = 3) with rfl | rfl | rfl | rfl
    · rw [if_pos rfl]; exact c0
    · rw [if_neg (by norm_num), if_pos rfl]; exact hk
    · rw [if_neg (by norm_num), if_neg (by norm_num), if_pos rfl]; omega
    · rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num)]; omega
  rw [this]

variable {far n' : ℕ} {R : List Row} {hats : List ℕ} {p : ℕ → ℝ} {s0 o1 o2 oc : ℕ} {q : Cq}
open Classical in
set_option maxHeartbeats 1000000 in
/-- **A certificate excludes that the largest degree is `d`** with `k` short neighbours. -/
theorem deg_excl (K : Known) (hY : minimizes Y) (c : Compat A T) (P0 : CqP leg 180960000 far n' L R hats p s0 o1 o2 oc q) (Q : CqF q s0 o1 o2 oc) (U2 : U * 2 ^ 51 ≤ q.U2) (p0 : p 0 ≤ -1) (p1 : conp% ≤ p n')
    (x0 : pt L 0 ≤ 2 * cap% ^ 2 - 1) (x1 : (2 - sep% ^ 2) / 2 ≤ pt L 49) {l : Lq} (T0 : TrP l) (C : ColP l) (Z : ZerP s0 l) {lo hi : ℕ} (hn : (0 < n0 ∧ n0 < 49) ∨ n0 = 50) (hr : RgP n0 lo hi) {al : List Bool} {n : Dn}
    (hs : ∀ f < 4, ∀ g < 4, hh4 n f g = hh4 n g f) (h00 : n.q0.getD 0 0 = n.q1.getD 0 0) {cs : List (List Ty × ℕ × ℕ)} (D : Parts q l lo hi al n cs) (hp : PrP l n) {d k : ℕ} {e : Ln}
    (hD : ∀ i < 7, e.D.getD i 0 = dia l i) (vt : VtP l n cb al d q.P2 e) (fi : FiP n d k s0 oc q.U2 e) (a0 : al.getD 0 false = true) (a1 : 0 < k → al.getD 1 false = true) (a3 : k < d → al.getD 3 false = true)
    (a5 : d < 18 → al.getD 5 false = true) (a6 : cb = true → al.getD 6 false = true) (hd : (A.atlas.nbr P).card = d) (hm : ∀ v, (A.atlas.nbr v).card ≤ d)
    (hk : (univ.filter fun v => flg (labP A L n0 cb P v) = 1).card = k) : False := by
  have len := P0.len
  have un := hY.1.2
  have cap : ∀ n : V, ‖n‖ = 1 → ∃ i, cap% < inner ℝ n (Y i) := K.h19 Y hY
  have fac := K.h15 Y hY A
  have d4 := fun v => A.lower_degree hY.1 (by norm_num) cap fac v
  have ds : (∑ v, ((A.atlas.nbr v).card : ℝ)) = 102 := by exact_mod_cast (A.sphere_counts hY.1 (by norm_num) cap fac d4).2
  have M := labP_ok (n0 := n0) (cb := cb) (P := P) c K hY len x0 x1 hn
  have F := labP_flg (A := A) (L := L) (n0 := n0) (cb := cb) (P := P)
  have FS := flag_sum (L := L) (n0 := n0) (cb := cb) c hd hk
  set lab := labP A L n0 cb P with hlab
  -- the labels that occur
  have c1 : (∑ v, if flg (lab v) = 1 then (1 : ℝ) else 0) = k := by rw [sum_boole]; exact_mod_cast hk
  have hal : ∀ v, al.getD (lab v) false = true := fun v => by
    have vf := F v
    have kpos : flg (lab v) = 1 → 0 < k := fun h => by rw [← hk]; exact card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, h⟩⟩
    have kd : flg (lab v) = 2 → k < d := fun h => by
      have t2 := FS fun G => if G = 2 then 1 else 0
      rw [sum_boole, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero] at t2
      have : 0 < (univ.filter fun v => flg (lab v) = 2).card := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, h⟩⟩
      have : (0 : ℝ) < (univ.filter fun v => flg (lab v) = 2).card := by exact_mod_cast this
      rw [t2] at this
      simp [cnt] at this
      omega
    have k18 : flg (lab v) = 3 → d < 18 := fun h => by
      have t2 := FS fun G => if G = 3 then 1 else 0
      rw [sum_boole, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero] at t2
      have : 0 < (univ.filter fun v => flg (lab v) = 3).card := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, h⟩⟩
      have : (0 : ℝ) < (univ.filter fun v => flg (lab v) = 3).card := by exact_mod_cast this
      rw [t2] at this
      simp [cnt] at this
      omega
    have e : lab v = labP A L n0 cb P v := rfl
    unfold labP at e
    split_ifs at e with h1 h2 h3 h4
    · rw [e]; exact a0
    · rw [e]; exact a1 (kpos (by rw [e]; rfl))
    · rw [e]; exact a3 (kd (by rw [e]; rfl))
    · rw [e]; exact a6 h4.1
    · rw [e]; exact a5 (k18 (by rw [e]; rfl))
  -- pairs that are no edges
  have out : ∀ y z, y ≠ z → ¬A.Edge y z → hR n lab y z ≤ eD Y l lab y z := fun y z yz ed => by
    have nc : ¬Contact Y y z := fun h => ed (K.h11 Y hY A y z h)
    have : con% < chord Y y z := by by_contra! c; exact nc ⟨yz, c⟩
    have qq : chord Y y z ^ 2 = 2 - 2 * product Y y z := chord_sq un y z
    refine D.outer P0 C hp (M.lt y) (M.lt z) ?_ (p0.trans (prod_ge un y z)) (le_trans (by nlinarith) p1)
    have key : ∀ f g : Fin 4, (f.val = 0 ∧ g.val ≠ 3) ∨ (g.val = 0 ∧ f.val ≠ 3) ∨ pk7 f g < 7 := by decide
    rcases key ⟨_, flg_lt (M.lt y)⟩ ⟨_, flg_lt (M.lt z)⟩ with ⟨h, h'⟩ | ⟨h, h'⟩ | h
    · have yP := (F y).1.mp h
      exact absurd ((F z).2.2.2.mpr ⟨fun e => yz (yP.trans e.symm), by rw [← yP]; exact ed⟩) h'
    · have zP := (F z).1.mp h
      exact absurd ((F y).2.2.2.mpr ⟨fun e => yz (e.trans zP.symm), fun e' => ed (by rw [zP]; exact (A.mask_sym ..).trans e')⟩) h'
    · exact h
  have B := deg_bound c K hY len x0 x1 hs h00 C Z M hr hal (D.all P0 T0) out
  -- every point
  have pt1 : ∀ v, (e.σ.getD (flg (lab v)) 0 : ℝ) + e.lam * ((A.atlas.nbr v).card - 6) ≤
      2 ^ 50 * (-(∑ k ∈ range 6, (gmF (colsF l k) (lab v) (lab v) : ℝ) / 2 ^ 26) + ((A.atlas.nbr v).card * aR n lab v + 2 * if A.Edge v P then bR n lab v else 0) - 2 * Real.pi * wL l lab v) := fun v => by
    have t := vt (lab v) (M.lt v) (A.atlas.nbr v).card (Nat.lt_succ_of_le (hm v))
    have e5 : cb = true → lab v = 5 → (A.atlas.nbr v).card ≤ 5 := fun h1 h2 => by
      have e : lab v = labP A L n0 cb P v := rfl
      unfold labP at e
      split_ifs at e with g1 g2 g3 g4
      · omega
      · omega
      · omega
      · omega
      · exact not_lt.mp fun h => g4 ⟨h1, h⟩
    have e6 : lab v = 6 → 5 < (A.atlas.nbr v).card := fun h2 => by
      have e : lab v = labP A L n0 cb P v := rfl
      unfold labP at e
      split_ifs at e with g1 g2 g3 g4
      · omega
      · omega
      · omega
      · exact g4.2
      · omega
    have t := t.resolve_left (by rw [hal v]; exact Bool.noConfusion)
    have t := t.resolve_left (by have := d4 v; omega)
    have t := t.resolve_left (fun t => t.2 (by rw [(M.z v).mp t.1]; exact hd))
    have t := t.resolve_left (fun t => absurd (e5 t.1 t.2.1) (by omega))
    have t := t.resolve_left (fun t => absurd (e6 t.1) (by omega))
    rw [hD _ (M.lt v)] at t
    have t := (Int.cast_le (R := ℝ)).mpr t
    have ed : A.Edge v P ↔ flg (lab v) = 1 ∨ flg (lab v) = 2 := by
      rw [← M.nb v, c.adj]; exact ⟨fun h => (A.mask_sym ..).trans h, fun h => (A.mask_sym ..).trans h⟩
    have w0 : (0 : ℝ) ≤ (l.m : ℝ) + ln l.d (lab v) := by positivity
    have pi := mul_le_mul_of_nonneg_right Q.P2 w0
    have dv : (∑ k ∈ range 6, (gmF (colsF l k) (lab v) (lab v) : ℝ) / 2 ^ 26) = (dia l (lab v) : ℝ) / 2 ^ 26 := by unfold dia; push_cast; rw [sum_div]
    rw [dv]
    unfold aR bR wL
    have ie : (if A.Edge v P then ((n.q1.getD (lab v) 0 : ℝ) - n.q0.getD (lab v) 0) / 2 ^ 26 else 0) = (if flg (lab v) = 1 ∨ flg (lab v) = 2 then ((n.q1.getD (lab v) 0 : ℝ) - n.q0.getD (lab v) 0) else 0) / 2 ^ 26 := by
      by_cases h : A.Edge v P
      · rw [if_pos h, if_pos (ed.mp h)]
      · rw [if_neg h, if_neg fun g => h (ed.mpr g), zero_div]
    rw [ie]
    have ic : (((if flg (lab v) = 1 ∨ flg (lab v) = 2 then 2 * ((n.q1.getD (lab v) 0 : ℤ) - (n.q0.getD (lab v) 0 : ℤ)) else 0 : ℤ)) : ℝ) = 2 * if flg (lab v) = 1 ∨ flg (lab v) = 2 then ((n.q1.getD (lab v) 0 : ℝ) - n.q0.getD (lab v) 0) else 0 := by
      split_ifs <;> push_cast <;> ring
    push_cast at t
    rw [show ((if flg (lab v) = 1 ∨ flg (lab v) = 2 then 2 * ((n.q1.getD (lab v) 0 : ℝ) - (n.q0.getD (lab v) 0 : ℝ)) else 0 : ℝ)) = 2 * if flg (lab v) = 1 ∨ flg (lab v) = 2 then ((n.q1.getD (lab v) 0 : ℝ) - n.q0.getD (lab v) 0) else 0 by
      split_ifs <;> ring] at t
    generalize (if flg (lab v) = 1 ∨ flg (lab v) = 2 then ((n.q1.getD (lab v) 0 : ℝ) - n.q0.getD (lab v) 0) else 0) = X at *
    refine t.trans (le_of_sub_nonneg ?_)
    have : 2 ^ 50 * (-((dia l (lab v) : ℝ) / 2 ^ 26) + (((A.atlas.nbr v).card : ℝ) * ((n.q0.getD (lab v) 0 : ℝ) / 2 ^ 26) + 2 * (X / 2 ^ 26)) - 2 * Real.pi * ((l.m : ℝ) / 2 ^ 10 + (ln l.d (lab v) : ℝ) / 2 ^ 10)) -
        ((((A.atlas.nbr v).card : ℝ) * (n.q0.getD (lab v) 0 : ℝ) + 2 * X - (dia l (lab v) : ℝ)) * 16777216 - (q.P2 : ℝ) * ((l.m : ℝ) + (ln l.d (lab v) : ℝ))) =
        (q.P2 : ℝ) * ((l.m : ℝ) + ln l.d (lab v)) - Real.pi * 2 ^ 41 * ((l.m : ℝ) + ln l.d (lab v)) := by ring
    rw [this]; exact sub_nonneg.mpr pi
  -- the sum over all points
  have S1 := sum_le_sum fun v (_ : v ∈ univ) => pt1 v
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, ds, sum_const, card_univ, Fintype.card_fin, ← mul_sum, sum_sub_distrib, sum_add_distrib, sum_neg_distrib, ← mul_sum] at S1
  have g1 := FS fun G => (e.σ.getD G 0 : ℝ)
  rw [g1] at S1
  -- the pairs
  have H2 : (∑ y, ∑ z, if y ≠ z then hR n lab y z else 0) = ((∑ G ∈ range 4, ∑ H ∈ range 4, (cnt d k G : ℝ) * cnt d k H * hh4 n G H) - ∑ G ∈ range 4, (cnt d k G : ℝ) * hh4 n G G) / 2 ^ 26 := by
    have a1 : (∑ y, ∑ z, if y ≠ z then hR n lab y z else 0) = (∑ y, ∑ z, hR n lab y z) - ∑ y, hR n lab y y := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun y _ => ?_
      rw [← sum_ite_eq' univ y (fun z => hR n lab y z) |>.trans (if_pos (mem_univ _)), ← sum_sub_distrib]
      refine sum_congr rfl fun z _ => ?_
      by_cases h : z = y
      · rw [if_neg (not_not.mpr h.symm), if_pos h, sub_self]
      · rw [if_pos (Ne.symm h), if_neg h, sub_zero]
    have a2 : ∀ y, (∑ z, hR n lab y z) = ∑ H ∈ range 4, (cnt d k H : ℝ) * ((hh4 n (flg (lab y)) H : ℝ) / 2 ^ 26) := fun y => FS fun H => (hh4 n (flg (lab y)) H : ℝ) / 2 ^ 26
    have a3 : (∑ y, hR n lab y y) = ∑ G ∈ range 4, (cnt d k G : ℝ) * ((hh4 n G G : ℝ) / 2 ^ 26) := FS fun G => (hh4 n G G : ℝ) / 2 ^ 26
    rw [a1, a3, sum_congr rfl fun y _ => a2 y, FS fun G => ∑ H ∈ range 4, (cnt d k H : ℝ) * ((hh4 n G H : ℝ) / 2 ^ 26), sub_div, sum_div, sum_div]
    congr 1
    · refine sum_congr rfl fun G _ => ?_
      rw [mul_sum, sum_div]; exact sum_congr rfl fun H _ => by ring
    · exact sum_congr rfl fun G _ => by ring
  rw [H2] at B
  have fi := (Int.cast_le (R := ℝ)).mpr fi
  push_cast at fi
  have lt := (K.h07 Y hY).1
  generalize (∑ G ∈ range 4, ∑ H ∈ range 4, (cnt d k G : ℝ) * cnt d k H * hh4 n G H) = X1 at *
  generalize (∑ G ∈ range 4, (cnt d k G : ℝ) * hh4 n G G) = X2 at *
  generalize (∑ G ∈ range 4, (cnt d k G : ℝ) * (e.σ.getD G 0 : ℝ)) = X3 at *
  generalize (∑ v, ∑ k ∈ range 6, (gmF (colsF l k) (lab v) (lab v) : ℝ) / 2 ^ 26) = X4 at *
  generalize (∑ x, ((A.atlas.nbr x).card * aR n lab x + 2 * if A.Edge x P then bR n lab x else 0)) = X5 at *
  generalize (∑ v, wL l lab v) = X6 at *
  have b1 := mul_le_mul_of_nonneg_left B (by norm_num : (0 : ℝ) ≤ 2 ^ 50)
  have b2 : (2 : ℝ) ^ 50 * (-X4 + (X1 - X2) / 2 ^ 26 + X5 - 34 * ((oc : ℝ) / 2 ^ 50 + 65535 * s0 / 2 ^ 27 + ((oc : ℝ) / 2 ^ 50 + 65535 * s0 / 2 ^ 27) + ((oc : ℝ) / 2 ^ 50 + 65535 * s0 / 2 ^ 27)) - 2 * Real.pi * X6) =
      2 ^ 50 * (-X4 + X5 - 2 * Real.pi * X6) + (X1 - X2) * 16777216 - 102 * (oc + 65535 * s0 * 8388608) := by ring
  rw [b2] at b1
  norm_num at S1 fi b1 U2 lt ⊢
  linarith
end
end N19.Deg

/-! ### The numbers of the short neighbours -/
namespace N19.Deg
open Finset CAP.Face CAP.Face.K CaseGeometry N19.Hull N19.Lab CAP.Census
section
variable {Y : Config} {A : Faceted Y} {L : List Nd} {n0 : ℕ} {cb : Bool} {P : Label}
theorem short_le {d : ℕ} (hd : (A.atlas.nbr P).card = d) : (univ.filter fun v => flg (labP A L n0 cb P v) = 1).card ≤ d := by
  classical
  rw [← hd, A.nbr_eq]
  refine card_le_card fun v hv => ?_
  rw [A.neighbor_iff]
  exact ((labP_flg v).2.1.mp (mem_filter.mp hv).2).2.1
theorem short_zero : (univ.filter fun v => flg (labP A L 50 cb P v) = 1).card = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  exact fun v _ h => absurd ((labP_flg v).2.1.mp h).2.2.1 (by norm_num)
theorem nbr_le (v : Label) : (A.atlas.nbr v).card ≤ 18 := by
  classical
  have : A.atlas.nbr v ⊆ univ.erase v := fun w hw => by
    rw [A.nbr_eq, A.neighbor_iff] at hw
    exact mem_erase.mpr ⟨fun e => ((A.edge ..).mp hw).1 e.symm, mem_univ _⟩
  have := card_le_card this
  rwa [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
end
end N19.Deg
