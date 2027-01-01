import N19.Degree.Sum

/-! # A certificate excludes a vertex of large degree -/
noncomputable section
namespace N19.Deg
open Finset CAP.Face CAP.Face.K CaseGeometry N19.Hull N19.Lab CAP.Census
open scoped RealInnerProductSpace
attribute [local irreducible] CAP.Face.pk

/-! ### The tests of the types -/
/-- the entries of a type are in their ranges, and so are its transfers -/
def okTy (t : Ty) : Bool :=
  and (and (Nat.blt t.i1 7) (and (Nat.blt t.i2 7) (Nat.blt t.i3 7))) (and (and (Nat.blt t.b1 3) (and (Nat.blt t.b2 3) (Nat.blt t.b3 3)))
    (and (Nat.blt (fdD t).e1 51) (and (Nat.blt (fdD t).e2 51) (Nat.blt (fdD t).e3 51))))
/-- A part of a certificate: types, turns and constants. -/
def okD (n : Dn) (c : List Ty × ℕ × ℕ) : Bool := and (Nat.beq c.1.length 34) (and (c.1.all okTy) (phiK n c.2.2 c.1 0))
/-- the tests of all parts -/
structure Parts (q : Cq) (l : Lq) (lo hi : ℕ) (al : List Bool) (n : Dn) (cs : List (List Ty × ℕ × ℕ)) : Prop where
  leaf : ∀ c ∈ cs, leafF q (hqOf (hdD c.1)) [] lo hi (lqT l c.2.1 c.2.2) = true
  ok : ∀ c ∈ cs, okD n c = true
  cov : covT al (tyB (cs.map Prod.fst).flatten) = true
  ne : cs ≠ []

theorem okTy_iff {t : Ty} : okTy t = true ↔ (t.i1 < 7 ∧ t.i2 < 7 ∧ t.i3 < 7) ∧ (t.b1 < 3 ∧ t.b2 < 3 ∧ t.b3 < 3) ∧ (fdD t).e1 < 51 ∧ (fdD t).e2 < 51 ∧ (fdD t).e3 < 51 := by
  have b : ∀ a b : ℕ, Nat.blt a b = true ↔ a < b := fun a b => ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩
  unfold okTy
  simp only [band_iff, b]
theorem tyB_mem : ∀ {ts : List Ty} {m : ℕ}, (tyB ts).testBit m = true → ∃ t ∈ ts, tyN t.i1 t.i2 t.i3 t.b1 t.b2 t.b3 = m := by
  intro ts
  induction ts with
  | nil => intro m h; rw [show tyB [] = 0 from rfl, Nat.zero_testBit] at h; exact absurd h Bool.false_ne_true
  | cons t ts ih =>
    intro m h
    have h : (Nat.lor (Nat.shiftLeft 1 (tyN t.i1 t.i2 t.i3 t.b1 t.b2 t.b3)) (tyB ts)).testBit m = true := h
    have h : (Nat.shiftLeft 1 (tyN t.i1 t.i2 t.i3 t.b1 t.b2 t.b3) ||| tyB ts).testBit m = true := h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [show Nat.shiftLeft 1 (tyN t.i1 t.i2 t.i3 t.b1 t.b2 t.b3) = 2 ^ tyN t.i1 t.i2 t.i3 t.b1 t.b2 t.b3 from Nat.one_shiftLeft _, Nat.testBit_two_pow, decide_eq_true_eq] at h
      exact ⟨t, List.mem_cons_self .., h⟩
    · obtain ⟨t', a, b⟩ := ih h
      exact ⟨t', List.mem_cons_of_mem _ a, b⟩
theorem tyN_inj {t : Ty} (h : okTy t = true) {i1 i2 i3 b1 b2 b3 : ℕ} (h1 : i1 < 7) (h2 : i2 < 7) (h3 : i3 < 7) (h4 : b1 < 3) (h5 : b2 < 3) (h6 : b3 < 3)
    (e : tyN t.i1 t.i2 t.i3 t.b1 t.b2 t.b3 = tyN i1 i2 i3 b1 b2 b3) : t = ⟨i1, i2, i3, b1, b2, b3⟩ := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨a4, a5, a6⟩, -⟩ := okTy_iff.mp h
  obtain ⟨x1, x2, x3, y1, y2, y3⟩ := t
  have e : 27 * (49 * x1 + (7 * x2 + x3)) + (9 * y1 + (3 * y2 + y3)) = 27 * (49 * i1 + (7 * i2 + i3)) + (9 * b1 + (3 * b2 + b3)) := e
  simp only at a1 a2 a3 a4 a5 a6
  have : x1 = i1 ∧ x2 = i2 ∧ x3 = i3 ∧ y1 = b1 ∧ y2 = b2 ∧ y3 = b3 := by omega
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := this; rfl
theorem phiK_sound {n : Dn} {Ks : ℕ} : ∀ {ts : List Ty} {i : ℕ}, phiK n Ks ts (32 * i) = true → ∀ j < ts.length, phi n (ts.getD j ty0) + ln Ks (i + j) ≤ 2147483648 := by
  intro ts
  induction ts with
  | nil => intro i _ j h; exact absurd h (Nat.not_lt_zero _)
  | cons t ts ih =>
    intro i h j hj
    have h : (Nat.ble (phi n t + b32 Ks (32 * i)) 2147483648 && phiK n Ks ts (32 * i + 32)) = true := h
    rw [Bool.and_eq_true] at h
    cases j with
    | zero =>
      have t0 := Nat.le_of_ble_eq_true h.1
      rw [show b32 Ks (32 * i) = ln Ks i from rfl] at t0
      simpa using t0
    | succ j =>
      have := ih (i := i + 1) (by rw [show 32 * (i + 1) = 32 * i + 32 by ring]; exact h.2) j (by simpa using hj)
      rw [show i + (j + 1) = i + 1 + j by ring]; simpa using this

section
variable {far n' : ℕ} {L : List Nd} {R : List Row} {hats : List ℕ} {p : ℕ → ℝ} {s0 o1 o2 oc : ℕ} {q : Cq}
/-- **The parts cover all types.** -/
theorem Parts.all (P : CqP leg 180960000 far n' L R hats p s0 o1 o2 oc q) {l : Lq} (T : TrP l) {lo hi : ℕ} {al : List Bool} {n : Dn} {cs : List (List Ty × ℕ × ℕ)} (D : Parts q l lo hi al n cs) :
    TyA L (uL 50 (nuL l) hats) l (oc / 2 ^ 50 + 65535 * s0 / 2 ^ 27) s0 lo hi al n := by
  intro i1 i2 i3 b1 b2 b3 h12 h23 h3 g1 g2 g3 ok
  have cv := D.cov
  unfold covT allT at cv
  have c1 := allN_iff.mp cv i1 (by omega)
  have c2 := allN_iff.mp c1 i2 (by omega)
  have lt1 : Nat.blt i2 i1 = false := Bool.eq_false_iff.mpr fun h => absurd (Nat.le_of_ble_eq_true h) (by omega)
  have lt2 : Nat.blt i3 i2 = false := Bool.eq_false_iff.mpr fun h => absurd (Nat.le_of_ble_eq_true h) (by omega)
  rw [lt1, Bool.false_or] at c2
  have c3 := allN_iff.mp c2 i3 h3
  rw [lt2, Bool.false_or] at c3
  have c6 := allN_iff.mp (allN_iff.mp (allN_iff.mp c3 b1 g1) b2 g2) b3 g3
  rw [ok, Bool.not_true, Bool.false_or] at c6
  have bit : (tyB (cs.map Prod.fst).flatten).testBit (tyN i1 i2 i3 b1 b2 b3) = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]; exact decide_eq_true (Nat.eq_of_beq_eq_true c6)
  obtain ⟨t, ht, e⟩ := tyB_mem bit
  obtain ⟨ts, hts, ht⟩ := List.mem_flatten.mp ht
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hts
  have o := D.ok c hc
  unfold okD at o
  rw [band_iff, band_iff] at o
  obtain ⟨o1', o2', o3'⟩ := o
  have len := Nat.eq_of_beq_eq_true o1'
  have oa := fun t ht => List.all_eq_true.mp o2' t ht
  have eq := tyN_inj (oa t ht) (by omega) (by omega) h3 g1 g2 g3 e
  subst eq
  obtain ⟨i, hi', ei⟩ := List.getElem_of_mem ht
  have gi : c.1.getD i ty0 = ⟨i1, i2, i3, b1, b2, b3⟩ := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']; exact ei
  have ph := phiK_sound (i := 0) o3' i hi'
  rw [gi, zero_add] at ph
  refine ⟨((2147483648 - ln c.2.2 i : ℕ) : ℝ) / 2 ^ 26, _, rfl, ?_, deg_types P T len (fun t ht => (okTy_iff.mp (oa t ht)).2.2) (D.leaf c hc) i (by omega) _ gi⟩
  exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : phi n ⟨i1, i2, i3, b1, b2, b3⟩ ≤ 2147483648 - ln c.2.2 i)) (by positivity)
/-- the kind of a pair that is no edge -/
def pk7 (f g : ℕ) : ℕ := [7, 7, 7, 0, 7, 1, 2, 4, 7, 2, 3, 5, 0, 4, 5, 6].getD (4 * f + g) 7
/-- the numbers of the pairs are at most the bounds of the test -/
def PrP (l : Lq) (n : Dn) : Prop := ∀ f < 4, ∀ g < 4, pk7 f g < 7 → hh4 n f g * 64 ≤ ln l.ks (pk7 f g)
theorem Parts.outer (P : CqP leg 180960000 far n' L R hats p s0 o1 o2 oc q) {l : Lq} {lo hi : ℕ} {al : List Bool} {n : Dn} {cs : List (List Ty × ℕ × ℕ)} (D : Parts q l lo hi al n cs) (C : ColP l)
    (hp : PrP l n) {i j : ℕ} (hi' : i < 7) (hj : j < 7) (h : pk7 (flg i) (flg j) < 7) {u : ℝ} (h0 : p 0 ≤ u) (h1 : u ≤ p n') :
    (hh4 n (flg i) (flg j) : ℝ) / 2 ^ 26 ≤ (√(2 - 2 * u))⁻¹ - ss l i j u := by
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ D.ne
  have o := D.ok c hc
  unfold okD at o
  rw [band_iff, band_iff] at o
  obtain ⟨o1', o2', o3'⟩ := o
  have oa := fun t ht => List.all_eq_true.mp o2' t ht
  have r := deg_outer P (Nat.eq_of_beq_eq_true o1') (fun t ht => (okTy_iff.mp (oa t ht)).2.2) (D.leaf c hc) _ h u h0 h1
  have key : ∀ f : Fin 4, ∀ g : Fin 4, 7 ≤ pk7 f g ∨ ((degN.getD (pk7 f g) (0, 0)).1 < 7 ∧ (degN.getD (pk7 f g) (0, 0)).2 < 7) ∧
      ((flg (degN.getD (pk7 f g) (0, 0)).1 = f ∧ flg (degN.getD (pk7 f g) (0, 0)).2 = g) ∨ (flg (degN.getD (pk7 f g) (0, 0)).1 = g ∧ flg (degN.getD (pk7 f g) (0, 0)).2 = f)) := by decide
  obtain ⟨⟨k1, k2⟩, k3⟩ := (key ⟨_, flg_lt hi'⟩ ⟨_, flg_lt hj⟩).resolve_left (not_le.mpr h)
  have e : ss l (degN.getD (pk7 (flg i) (flg j)) (0, 0)).1 (degN.getD (pk7 (flg i) (flg j)) (0, 0)).2 u = ss l i j u := by
    rcases k3 with k | k
    · exact ss_flg C k1 k2 hi' hj k.1 k.2 u
    · rw [ss_symm l i j]; exact ss_flg C k1 k2 hj hi' k.1 k.2 u
  rw [e] at r
  refine le_trans ?_ r
  have b := hp _ (flg_lt hi') _ (flg_lt hj) h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (hh4 n (flg i) (flg j) * 2 ^ 50 : ℕ) ≤ (ln l.ks (pk7 (flg i) (flg j)) * 262144) * 2 ^ 26 := by
    calc hh4 n (flg i) (flg j) * 2 ^ 50 = (hh4 n (flg i) (flg j) * 64) * (262144 * 2 ^ 26) := by ring
      _ ≤ ln l.ks (pk7 (flg i) (flg j)) * (262144 * 2 ^ 26) := Nat.mul_le_mul_right _ b
      _ = _ := by ring
  exact_mod_cast this
end

/-! ### The labels by a vertex -/
section lab
variable {Y : Config} (A : Faceted Y) (L : List Nd) (n0 : ℕ) (cb : Bool) (P : Label)
/-- the point `v` is a short neighbour of `P` -/
def Short (Y : Config) (v : Label) : Prop := n0 < 50 ∧ pt L n0 ≤ product Y P v
open Classical in
def labP (v : Label) : ℕ := if v = P then 0 else if A.Edge P v then (if Short L n0 P Y v then 1 else 3) else if cb = true ∧ 5 < (A.atlas.nbr v).card then 6 else 5
variable {A L n0 cb P}
theorem labP_flg (v : Label) : (flg (labP A L n0 cb P v) = 0 ↔ v = P) ∧ (flg (labP A L n0 cb P v) = 1 ↔ v ≠ P ∧ A.Edge P v ∧ Short L n0 P Y v) ∧ (flg (labP A L n0 cb P v) = 2 ↔ v ≠ P ∧ A.Edge P v ∧ ¬Short L n0 P Y v) ∧
    (flg (labP A L n0 cb P v) = 3 ↔ v ≠ P ∧ ¬A.Edge P v) := by
  have e0 : flg 0 = 0 := rfl
  have e1 : flg 1 = 1 := rfl
  have e3 : flg 3 = 2 := rfl
  have e5 : flg 5 = 3 := rfl
  have e6 : flg 6 = 3 := rfl
  unfold labP
  split_ifs with h1 h2 h3 h4 <;> simp_all
/-- a product in a part of the axis -/
theorem inR_part (len : L.length = 50) {a b : ℕ} (ab : a < b) (hb : b ≤ 49) {x : ℝ} (h0 : pt L a ≤ x) (h1 : x ≤ pt L b) : InR L a (b + 1) x := by
  obtain ⟨i, hi, hx⟩ := grid_cell (p := fun i => pt L (a + i)) (n := b - a) (by omega) (by simpa using h0) (by show x ≤ pt L (a + (b - a)); rwa [Nat.add_sub_cancel' ab.le])
  exact ⟨a + i, by omega, by omega, by simpa [add_assoc] using hx⟩
theorem labP_ok {T : Tri Label} (c : Compat A T) (K : Known) (hY : minimizes Y) (len : L.length = 50) (x0 : pt L 0 ≤ 2 * cap% ^ 2 - 1) (x1 : (2 - sep% ^ 2) / 2 ≤ pt L 49) (hn : (0 < n0 ∧ n0 < 49) ∨ n0 = 50) :
    Labd (Y := Y) T L n0 P (labP A L n0 cb P) := by
  have F := labP_flg (A := A) (L := L) (n0 := n0) (cb := cb) (P := P)
  refine ⟨fun v => ?_, fun v => ?_, fun v => ?_, fun v h => ?_, fun v h => ?_⟩
  · unfold labP; split_ifs <;> norm_num
  · constructor
    · intro h; exact (F v).1.mp (by rw [h]; rfl)
    · rintro rfl; unfold labP; rw [if_pos rfl]
  · rw [(F v).2.1, (F v).2.2.1, c.adj]
    constructor
    · intro e
      have ne : v ≠ P := fun h => ((A.edge ..).mp e).1 h.symm
      by_cases s : Short L n0 P Y v
      · exact .inl ⟨ne, e, s⟩
      · exact .inr ⟨ne, e, s⟩
    · rintro (h | h) <;> exact h.2.1
  · obtain ⟨-, e, s1, s2⟩ := (F v).2.1.mp h
    obtain ⟨r0, r1⟩ := edge_range K hY A e
    exact inR_part len (by rcases hn with h | h <;> omega) le_rfl s2 (r1.trans x1)
  · obtain ⟨-, e, s⟩ := (F v).2.2.1.mp h
    obtain ⟨r0, r1⟩ := edge_range K hY A e
    rcases hn with h | h
    · rw [min_eq_left (by omega)]
      refine inR_part len h.1 (by omega) (x0.trans r0) (not_lt.mp fun l => s ⟨by omega, l.le⟩)
    · rw [h, min_eq_right (by norm_num)]
      exact inR_part len (by norm_num) le_rfl (x0.trans r0) (r1.trans x1)
end lab
end N19.Deg
