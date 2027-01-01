import N19.Degree.Bound

/-! # The energy around a vertex of large degree: the bound -/
noncomputable section
namespace N19.Deg
open Finset CAP.Face CAP.Face.K CaseGeometry N19.Hull N19.Lab CAP.Census
open scoped RealInnerProductSpace
attribute [local irreducible] CAP.Face.pk

section labels
variable {Y : Config} {A : Faceted Y} {T : Tri Label} {L : List Nd} {n0 : ℕ} {P : Label} {lab : Label → ℕ}
theorem Labd.f0 (M : Labd (Y := Y) T L n0 P lab) {v : Label} : flg (lab v) = 0 ↔ v = P := by
  have : ∀ i < 7, flg i = 0 ↔ i = 0 := by decide
  rw [this _ (M.lt v), M.z]
/-- the flags of the ends of an edge -/
theorem Labd.ends (M : Labd (Y := Y) T L n0 P lab) {y z : Label} (e : T.adj y z) : flg (lab y) = 0 → flg (lab z) = 1 ∨ flg (lab z) = 2 := fun h => by
  rw [M.f0.mp h] at e; exact (M.nb z).mp e
theorem Labd.side (M : Labd (Y := Y) T L n0 P lab) {y z : Label} (e : T.adj y z) : kOK (flg (lab y)) (flg (lab z)) := by
  have : ∀ f < 4, ∀ g < 4, (f = 0 → g = 1 ∨ g = 2) → (g = 0 → f = 1 ∨ f = 2) → knd f g < 8 := by decide
  exact ⟨flg_lt (M.lt y), flg_lt (M.lt z), this _ (flg_lt (M.lt y)) _ (flg_lt (M.lt z)) (M.ends e) (M.ends (T.symm e))⟩
/-- the ranges of the transfers in the test -/
def RgP (n0 lo hi : ℕ) : Prop := ∀ κ < 8, ∀ r < 4, l8 lo (4 * κ + r) = (if κ = 0 then n0 else 0) ∧ l8 hi (4 * κ + r) = if κ = 1 then min (n0 + 1) 50 else 50
theorem Labd.range (M : Labd (Y := Y) T L n0 P lab) (c : Compat A T) (K : Known) (hY : minimizes Y) (len : L.length = 50) (x0 : pt L 0 ≤ 2 * cap% ^ 2 - 1) (x1 : (2 - sep% ^ 2) / 2 ≤ pt L 49)
    {lo hi : ℕ} (hr : RgP n0 lo hi) {x y z : Label} (t : ({y, z, x} : Finset Label) ∈ A.tiles) : InR L (l8 lo (es T lab x y z)) (l8 hi (es T lab x y z)) (product Y y z) := by
  obtain ⟨n1, -, -⟩ := tile_ne A t
  have ad := tile_adj c t n1
  have kk := M.side ad
  have cl : ∀ x y z, ca lab x y z ≤ 2 := fun x y z => clr_le _ _ _ (flg_lt (M.lt x))
  obtain ⟨r, hr', e⟩ := slo_form (flg (lab y)) (flg (lab z)) (ca lab x y z) (ca lab (beh T y z x) y z) (cl ..) (cl ..)
  unfold es
  rw [e, (hr _ kk.2.2 r hr').1, (hr _ kk.2.2 r hr').2]
  have k0 : ∀ f < 4, ∀ g < 4, knd f g = 0 → (f = 0 ∧ g = 1) ∨ (f = 1 ∧ g = 0) := by decide
  have k1 : ∀ f < 4, ∀ g < 4, knd f g = 1 → (f = 0 ∧ g = 2) ∨ (f = 2 ∧ g = 0) := by decide
  by_cases h0 : knd (flg (lab y)) (flg (lab z)) = 0
  · rw [if_pos h0, if_neg (by omega)]
    rcases k0 _ kk.1 _ kk.2.1 h0 with ⟨a, b⟩ | ⟨a, b⟩
    · rw [M.f0.mp a]; exact M.short z b
    · rw [M.f0.mp b, prod_symm]; exact M.short y a
  · by_cases h1 : knd (flg (lab y)) (flg (lab z)) = 1
    · rw [if_neg h0, if_pos h1]
      rcases k1 _ kk.1 _ kk.2.1 h1 with ⟨a, b⟩ | ⟨a, b⟩
      · rw [M.f0.mp a]; exact M.long z b
      · rw [M.f0.mp b, prod_symm]; exact M.long y a
    · rw [if_neg h0, if_neg h1]
      obtain ⟨r0, r1⟩ := edge_range K hY A ((c.adj y z).mp ad)
      have := inR_all (L := L) (by omega) (x0.trans r0) (by rw [len]; exact r1.trans x1)
      rwa [len] at this
/-- **A triangle with the point behind one of its sides.** -/
theorem Labd.behind (M : Labd (Y := Y) T L n0 P lab) (c : Compat A T) {x y z : Label} (t : ({y, z, x} : Finset Label) ∈ A.tiles) :
    okS (flg (lab y)) (flg (lab z)) (ca lab x y z) (ca lab (beh T y z x) y z) = true := by
  obtain ⟨n1, n2, n3⟩ := tile_ne A t
  have ad := tile_adj c t n1
  have t1 := c.tile y z ad
  have t2 := c.tile z y (T.symm ad)
  have ne := c.ne y z ad
  have w : ({y, z, beh T y z x} : Finset Label) ∈ A.tiles ∧ beh T y z x ≠ x := by
    rcases (beh_tile c n1 n2.symm n3.symm t).1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2]; exact ⟨by rw [insert_comm]; exact t2, fun e => ne (h1.trans e.symm)⟩
    · rw [h2]; exact ⟨t1, fun e => ne (e.trans h1.symm)⟩
  generalize beh T y z x = b at *
  obtain ⟨w1, w2⟩ := w
  obtain ⟨-, m2, m3⟩ := tile_ne A w1
  have e1 : T.adj y b := by
    have : ({y, b, z} : Finset Label) ∈ A.tiles := by rw [show ({y, b, z} : Finset Label) = {y, z, b} by rw [pair_comm]]; exact w1
    exact tile_adj c this m2
  have e2 : T.adj z b := by
    have : ({z, b, y} : Finset Label) ∈ A.tiles := by
      rw [show ({z, b, y} : Finset Label) = {y, z, b} by ext; simp only [mem_insert, mem_singleton]; tauto]; exact w1
    exact tile_adj c this m3
  have key : ∀ f g h k : Fin 4, ((f.val = 0 ∨ g.val = 0) ∧ ¬(k.val = 1 ∨ k.val = 2)) ∨ (k.val = 0 ∧ (¬(f.val = 1 ∨ f.val = 2) ∨ ¬(g.val = 1 ∨ g.val = 2) ∨ h.val = 0)) ∨
      okS f.val g.val (clr f.val g.val h.val) (clr f.val g.val k.val) = true := by decide
  rcases key ⟨_, flg_lt (M.lt y)⟩ ⟨_, flg_lt (M.lt z)⟩ ⟨_, flg_lt (M.lt x)⟩ ⟨_, flg_lt (M.lt b)⟩ with ⟨h | h, n⟩ | ⟨k, h | h | h⟩ | h
  · exact absurd (M.ends e1 h) n
  · exact absurd (M.ends e2 h) n
  · exact absurd (M.ends (T.symm e1) k) h
  · exact absurd (M.ends (T.symm e2) k) h
  · exact absurd ((M.f0.mp k).trans (M.f0.mp h).symm) w2
  · exact h
theorem Labd.type (M : Labd (Y := Y) T L n0 P lab) (c : Compat A T) {al : List Bool} (hal : ∀ v, al.getD (lab v) false = true) {a b d : Label} (ab : a ≠ b) (ad : a ≠ d)
    (t : ({a, b, d} : Finset Label) ∈ A.tiles) : okT al (lab a) (lab b) (lab d) (ca lab (beh T b d a) b d) (ca lab (beh T a d b) a d) (ca lab (beh T a b d) a b) = true := by
  have p1 : ({b, d, a} : Finset Label) = {a, b, d} := by ext; simp only [mem_insert, mem_singleton]; tauto
  have p2 : ({a, d, b} : Finset Label) = {a, b, d} := by ext; simp only [mem_insert, mem_singleton]; tauto
  have h1 := M.behind c (x := a) (y := b) (z := d) (by rw [p1]; exact t)
  have h2 := M.behind c (x := b) (y := a) (z := d) (by rw [p2]; exact t)
  have h3 := M.behind c (x := d) (y := a) (z := b) t
  unfold okT
  have h1' : okS (flg (lab b)) (flg (lab d)) (clr (flg (lab b)) (flg (lab d)) (flg (lab a))) (ca lab (beh T b d a) b d) = true := h1
  have h2' : okS (flg (lab a)) (flg (lab d)) (clr (flg (lab a)) (flg (lab d)) (flg (lab b))) (ca lab (beh T a d b) a d) = true := h2
  have h3' : okS (flg (lab a)) (flg (lab b)) (clr (flg (lab a)) (flg (lab b)) (flg (lab d))) (ca lab (beh T a b d) a b) = true := h3
  rw [hal, hal, hal, h1', h2', h3']
  have q : (Nat.blt 0 (lab a) || (Nat.blt 0 (lab b) && (Nat.ble (flg (lab b)) 2 && Nat.ble (flg (lab d)) 2))) = true := by
    by_cases e : lab a = 0
    · have aP := (M.z a).mp e
      have f0 := M.f0.mpr aP
      have e1 := M.ends (tile_adj c t ab) f0
      have e2 := M.ends (tile_adj c (by rw [p2]; exact t) ad) f0
      have b0 : 0 < lab b := Nat.pos_of_ne_zero fun h => ab (aP.trans ((M.z b).mp h).symm)
      rw [show Nat.blt 0 (lab b) = true from Nat.ble_eq_true_of_le b0, show Nat.ble (flg (lab b)) 2 = true from Nat.ble_eq_true_of_le (by omega),
        show Nat.ble (flg (lab d)) 2 = true from Nat.ble_eq_true_of_le (by omega)]
      simp
    · rw [show Nat.blt 0 (lab a) = true from Nat.ble_eq_true_of_le (Nat.pos_of_ne_zero e)]; rfl
  show ((true && (true && true)) && ((Nat.blt 0 (lab a) || (Nat.blt 0 (lab b) && (Nat.ble (flg (lab b)) 2 && Nat.ble (flg (lab d)) 2))) && (true && (true && true)))) = true
  rw [q]; rfl
end labels

/-! ### The bound -/
/-- the numbers of the corners as real numbers -/
def hR (n : Dn) (lab : Label → ℕ) (y z : Label) : ℝ := (hh4 n (flg (lab y)) (flg (lab z)) : ℝ) / 2 ^ 26
def aR (n : Dn) (lab : Label → ℕ) (x : Label) : ℝ := (n.q0.getD (lab x) 0 : ℝ) / 2 ^ 26
def bR (n : Dn) (lab : Label → ℕ) (x : Label) : ℝ := ((n.q1.getD (lab x) 0 : ℝ) - n.q0.getD (lab x) 0) / 2 ^ 26
/-- **What the tests of the types say.** -/
def TyA (L : List Nd) (U : List ℕ) (l : Lq) (o : ℝ) (s0 lo hi : ℕ) (al : List Bool) (n : Dn) : Prop :=
  ∀ i1 i2 i3 b1 b2 b3, i1 ≤ i2 → i2 ≤ i3 → i3 < 7 → b1 < 3 → b2 < 3 → b3 < 3 → okT al i1 i2 i3 b1 b2 b3 = true → ∃ (k : ℝ) (f : Fd), f = fdD ⟨i1, i2, i3, b1, b2, b3⟩ ∧
    (phi n ⟨i1, i2, i3, b1, b2, b3⟩ : ℝ) / 2 ^ 26 ≤ k ∧ (TyD L U l o s0 lo hi i1 i2 i3 f.e1 f.e2 f.e3 f.s1 f.s2 f.s3 k ∨ TyD L U l o s0 lo hi i2 i3 i1 f.e2 f.e3 f.e1 f.s2 f.s3 f.s1 k ∨
      TyD L U l o s0 lo hi i3 i1 i2 f.e3 f.e1 f.e2 f.s3 f.s1 f.s2 k)

section bound
variable {Y : Config} {A : Faceted Y} {T : Tri Label} (c : Compat A T) {L : List Nd} {U : List ℕ} {s0 : ℕ} {l : Lq} {o : ℝ} {lab : Label → ℕ} {n0 : ℕ} {P : Label}
include c
open Classical in
set_option maxHeartbeats 1000000 in
/-- **The energy around a vertex `P`.** -/
theorem deg_bound (K : Known) (hY : minimizes Y) (len : L.length = 50) (x0 : pt L 0 ≤ 2 * cap% ^ 2 - 1) (x1 : (2 - sep% ^ 2) / 2 ≤ pt L 49) {n : Dn} (hs : ∀ f < 4, ∀ g < 4, hh4 n f g = hh4 n g f)
    (h00 : n.q0.getD 0 0 = n.q1.getD 0 0) (C : ColP l) (Z : ZerP s0 l) (M : Labd (Y := Y) T L n0 P lab) {lo hi : ℕ} (hr : RgP n0 lo hi) {al : List Bool} (hal : ∀ v, al.getD (lab v) false = true)
    (ty : TyA L U l o s0 lo hi al n) (out : ∀ y z, y ≠ z → ¬A.Edge y z → hR n lab y z ≤ eD Y l lab y z) :
    -(∑ v, ∑ k ∈ range 6, (gmF (colsF l k) (lab v) (lab v) : ℝ) / 2 ^ 26) + (∑ y, ∑ z, if y ≠ z then hR n lab y z else 0) +
      (∑ x, ((A.atlas.nbr x).card * aR n lab x + 2 * if A.Edge x P then bR n lab x else 0)) - 34 * (o + o + o) - 2 * Real.pi * ∑ v, wL l lab v ≤ 2 * energy Y := by
  have un := hY.1.2
  obtain ⟨-, -, ct⟩ := counts c K.h15 K.h19 hY
  let Φ : Label → Label → Label → ℝ := fun x y z => hR n lab y z + aR n lab x + bR n lab x * ((if y = P then 1 else 0) + if z = P then 1 else 0)
  have hsy : ∀ y z, hR n lab y z = hR n lab z y := fun y z => by unfold hR; rw [hs _ (flg_lt (M.lt y)) _ (flg_lt (M.lt z))]
  have Φs : ∀ x y z, Φ x y z = Φ x z y := fun x y z => by show hR n lab y z + _ + _ = hR n lab z y + _ + _; rw [hsy y z]; ring
  have cl : ∀ x y z, ca lab x y z < 3 := fun x y z => Nat.lt_succ_of_le (clr_le _ _ _ (flg_lt (M.lt x)))
  have H := hull_abs K.h15 K.h19 hY A (e := eD Y l lab) (t := tD A T L U s0 l lab) (w := wL l lab) (f := fun S => fv Φ S - (o + o + o)) (κ := hR n lab)
    (E0 := -(∑ v, ∑ k ∈ range 6, (gmF (colsF l k) (lab v) (lab v) : ℝ) / 2 ^ 26)) (fun y z => by unfold eD; rw [prod_symm Y y z, ss_symm]) ?_ ?_ ?_ out ?_
  · have s1 : (∑ S ∈ A.tiles, (fv Φ S - (o + o + o))) = (∑ S ∈ A.tiles, fv Φ S) - 34 * (o + o + o) := by
      rw [sum_sub_distrib, sum_const, ct, nsmul_eq_mul]; norm_num
    have s2 := corners (A := A) K.h15 K.h19 hY (hR n lab) (aR n lab) (bR n lab) P
    have s3 : (∑ y, ∑ z, if y ≠ z then hR n lab y z else 0) = (∑ y, ∑ z, if A.Edge y z then hR n lab y z else 0) + ∑ y, ∑ z, if y ≠ z ∧ ¬A.Edge y z then hR n lab y z else 0 := by
      simp only [← sum_add_distrib]
      refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
      by_cases ed : A.Edge y z
      · have ne : y ≠ z := ((A.edge y z).mp ed).1
        rw [if_pos ne, if_pos ed, if_neg fun h => h.2 ed, add_zero]
      · by_cases ne : y ≠ z
        · rw [if_pos ne, if_neg ed, if_pos ⟨ne, ed⟩, zero_add]
        · rw [if_neg ne, if_neg ed, if_neg fun h => ne h.1, add_zero]
    rw [s1, show (∑ S ∈ A.tiles, fv Φ S) = _ from s2] at H
    rw [s3]
    linarith
  · -- symmetry of the transfers
    intro x y z
    unfold tD
    rw [prod_symm Y y z, quo_swap (product Y z y) (product Y x z) (product Y x y)]
    have e : ({y, z, x} : Finset Label) = {z, y, x} := insert_comm ..
    rw [e]
    split_ifs with h
    · obtain ⟨n1, n2, n3⟩ := tile_ne A h
      have := (beh_tile c n1.symm n3.symm n2.symm (e ▸ h)).2
      have cs : ∀ w, ca lab w y z = ca lab w z y := fun w => clr_symm _ _ _
      unfold sg es
      rw [this, cs, cs, slo_symm _ _ _ _ (flg_lt (M.lt y)) (flg_lt (M.lt z))]
    · rfl
  · -- the two transfers of an edge
    intro x x' y z xx t1 t2
    have c23 := (K.h23 Y hY A y z x x' xx t1 t2).1
    rw [corner_quo un, corner_quo un] at c23
    have mq := mul_nonneg (mu_nonneg L U (product Y y z)) c23
    unfold tD
    rw [if_pos t1, if_pos t2]
    have pl := tr_cancel c Z len M.lt (fun y z e => M.side e) xx t1 t2 (product Y y z)
    linarith
  · -- triangles
    intro S hS
    obtain ⟨a, b, d, ab, ad, bd, rfl, i1, i2⟩ := sorted3 lab (A.tile_card hS)
    have p1 : ({b, d, a} : Finset Label) = {a, b, d} := by ext; simp only [mem_insert, mem_singleton]; tauto
    have p2 : ({d, a, b} : Finset Label) = {a, b, d} := by ext; simp only [mem_insert, mem_singleton]; tauto
    obtain ⟨k, f, hf, kb, tt⟩ := ty _ _ _ _ _ _ i1 i2 (M.lt d) (cl ..) (cl ..) (cl ..) (M.type c hal ab ad hS)
    -- the numbers of the corners
    have val : fv Φ {a, b, d} ≤ k := by
      refine le_trans (le_of_eq ?_) kb
      rw [fv_three _ Φs ab bd ad]
      have e0 : ∀ v, lab v = 0 ↔ v = P := M.z
      have q0 : ∀ v, v = P → aR n lab v = (n.q1.getD 0 0 : ℝ) / 2 ^ 26 := fun v h => by unfold aR; rw [(e0 v).mpr h, h00]
      show hR n lab b d + aR n lab a + bR n lab a * ((if b = P then (1 : ℝ) else 0) + if d = P then 1 else 0) + (hR n lab a d + aR n lab b + bR n lab b * ((if a = P then (1 : ℝ) else 0) + if d = P then 1 else 0)) +
        (hR n lab a b + aR n lab d + bR n lab d * ((if a = P then (1 : ℝ) else 0) + if b = P then 1 else 0)) = _
      unfold phi qq
      by_cases aP : a = P
      · have bP : b ≠ P := fun h => ab (aP.trans h.symm)
        have dP : d ≠ P := fun h => ad (aP.trans h.symm)
        have z0 : lab a = 0 := (e0 a).mpr aP
        have bt : Nat.beq (lab a) 0 = true := by rw [z0]; rfl
        rw [if_neg bP, if_neg dP, if_pos aP, q0 a aP]
        simp only [bt, cond_true]
        rw [z0]
        unfold hR aR bR
        rw [z0]
        push_cast [Nat.add_eq]
        ring
      · have a0 : lab a ≠ 0 := fun h => aP ((e0 a).mp h)
        have bP : b ≠ P := fun h => a0 (Nat.le_zero.mp (i1.trans (le_of_eq ((e0 b).mpr h))))
        have dP : d ≠ P := fun h => a0 (Nat.le_zero.mp ((i1.trans i2).trans (le_of_eq ((e0 d).mpr h))))
        have bf : Nat.beq (lab a) 0 = false := Bool.eq_false_iff.mpr fun h => a0 (Nat.eq_of_beq_eq_true h)
        rw [if_neg bP, if_neg dP, if_neg aP]
        simp only [bf, cond_false]
        unfold hR aR bR
        push_cast [Nat.add_eq]
        ring
    have rg := fun x y z (t : ({y, z, x} : Finset Label) ∈ A.tiles) => M.range c K hY len x0 x1 hr t
    have sd := fun y z (e : T.adj y z) => M.side e
    have f1 : f.e1 = es T lab a b d ∧ f.e2 = es T lab b a d ∧ f.e3 = es T lab d a b ∧ f.s1 = sg T lab a b d ∧ f.s2 = sg T lab b a d ∧ f.s3 = sg T lab d a b := by rw [hf]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := f1
    rw [g1, g2, g3, g4, g5, g6] at tt
    refine ⟨a, b, d, rfl, (sub_le_sub_right val _).trans ?_⟩
    have bsym : ∀ x y z, ({y, z, x} : Finset Label) ∈ A.tiles → es T lab x y z = es T lab x z y ∧ sg T lab x y z = sg T lab x z y := fun x y z h => by
      obtain ⟨n1, n2, n3⟩ := tile_ne A h
      have := (beh_tile c n1 n2.symm n3.symm h).2
      have cs : ∀ w, ca lab w y z = ca lab w z y := fun w => clr_symm _ _ _
      unfold sg es
      rw [this, cs, cs, slo_symm _ _ _ _ (flg_lt (M.lt y)) (flg_lt (M.lt z))]; exact ⟨rfl, rfl⟩
    have Gs : ∀ x y z, ({y, z, x} : Finset Label) ∈ A.tiles → G Y (eD Y l lab) (tD A T L U s0 l lab) (wL l lab) x y z = G Y (eD Y l lab) (tD A T L U s0 l lab) (wL l lab) x z y := fun x y z h => by
      have e : ({y, z, x} : Finset Label) = {z, y, x} := insert_comm ..
      obtain ⟨b1, b2⟩ := bsym x y z h
      unfold G tD eD
      rw [if_pos h, if_pos (e ▸ h), b1, b2, prod_symm Y y z, ss_symm l (lab y), quo_swap (product Y z y) (product Y x z) (product Y x y)]
      unfold ang
      rw [CAP.Face.angle_swap]
    rcases tt with h | h | h
    · exact tile_bdD c K hY C M.lt sd rg ab ad bd hS h
    · have t' : ({b, d, a} : Finset Label) ∈ A.tiles := by rw [p1]; exact hS
      have := tile_bdD c K hY C M.lt sd rg bd ab.symm ad.symm t' (by
        have h1 := bsym b a d (by rw [show ({a, d, b} : Finset Label) = {a, b, d} by ext; simp only [mem_insert, mem_singleton]; tauto]; exact hS)
        have h2 := bsym d a b hS
        rw [← h1.1, ← h1.2, ← h2.1, ← h2.2]; exact h)
      rw [Gs b d a (by rw [show ({d, a, b} : Finset Label) = {a, b, d} from p2]; exact hS), Gs d b a (by rw [show ({b, a, d} : Finset Label) = {a, b, d} from insert_comm ..]; exact hS)] at this
      linarith
    · have t' : ({d, a, b} : Finset Label) ∈ A.tiles := by rw [p2]; exact hS
      have := tile_bdD c K hY C M.lt sd rg ad.symm bd.symm ab t' (by
        have h1 := bsym a b d (by rw [p1]; exact hS)
        have h2 := bsym b a d (by rw [show ({a, d, b} : Finset Label) = {a, b, d} by ext; simp only [mem_insert, mem_singleton]; tauto]; exact hS)
        rw [← h1.1, ← h1.2, ← h2.1, ← h2.2]; exact h)
      rw [Gs a d b (by rw [show ({d, b, a} : Finset Label) = {a, b, d} by ext; simp only [mem_insert, mem_singleton]; tauto]; exact hS),
        Gs b d a (by rw [show ({d, a, b} : Finset Label) = {a, b, d} from p2]; exact hS)] at this
      linarith
  · -- the harmonic part
    have h := harmF un lab (colsF l) (fun _ _ _ => 0) (fun _ _ => rfl)
    simp only [Int.cast_zero, zero_div, zero_mul, sum_const_zero, add_zero] at h
    refine h.trans (le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_))
    have dist : ‖Y i - Y j‖ = √(2 - 2 * product Y i j) := by
      rw [← show chord Y i j ^ 2 = 2 - 2 * product Y i j from chord_sq un i j]; exact (Real.sqrt_sq (norm_nonneg _)).symm
    split_ifs
    · unfold eD; rw [dist, sub_sub_cancel]; rfl
    · rfl
end bound
end N19.Deg
