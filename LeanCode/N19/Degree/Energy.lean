import N19.Table.Energy
import CAP.Face.DegKernel

/-! # The energy around a vertex of large degree

The points are divided by a vertex `P` of largest degree: its short and long neighbours and the other points (`CAP/Face/DegKernel.lean`). The series of a pair and the transfers at an edge depend on
these flags, the weights on the labels. As for a table of labelled triangulations the test of a type of triangles is a leaf of a fictitious triangulation. -/
noncomputable section
namespace N19.Deg
open Finset CAP.Face CAP.Face.K CaseGeometry N19.Hull N19.Lab CAP.Census
open scoped RealInnerProductSpace
local notation "B" => (4294967296 : ℕ)
attribute [local irreducible] CAP.Face.pk

/-! ### The types of a part -/
/-- the series of the labels `i, j` -/
def ss (l : Lq) (i j : ℕ) (u : ℝ) : ℝ := ∑ k ∈ range 6, (gmF (colsF l k) i j : ℝ) / 2 ^ 26 * Zonal.P (k + 1) u
theorem ss_symm (l : Lq) (i j : ℕ) (u : ℝ) : ss l i j u = ss l j i u := by
  unfold ss gmF
  exact sum_congr rfl fun k _ => by rw [List.map_congr_left fun C _ => mul_comm (lamF C i) (lamF C j)]
/-- the labels of a transfer -/
def eS (e : ℕ) : ℕ × ℕ := degE.getD e (0, 0)
/-- What the test says about a type: the weights of the labels `x1, x2, x3`, the numbers and the signs of the transfers of the opposite sides, the bound `k`. -/
def TyD (L : List Nd) (U : List ℕ) (l : Lq) (o : ℝ) (s0 lo hi x1 x2 x3 e1 e2 e3 : ℕ) (s1 s2 s3 : Bool) (k : ℝ) : Prop :=
  ∀ x y z : ℝ, InR L (l8 lo e1) (l8 hi e1) x → InR L (l8 lo e2) (l8 hi e2) y → InR L (l8 lo e3) (l8 hi e3) z → x < 1 → y < 1 → z < 1 →
    Circ ((180960000 : ℕ) / 100000000) (2 - 2 * x) ((2 - 2 * y) + (2 - 2 * z)) → Circ ((180960000 : ℕ) / 100000000) (2 - 2 * y) ((2 - 2 * x) + (2 - 2 * z)) →
    Circ ((180960000 : ℕ) / 100000000) (2 - 2 * z) ((2 - 2 * x) + (2 - 2 * y)) →
    k - (o + o + o) ≤ ((√(2 - 2 * x))⁻¹ - ss l (eS e1).1 (eS e1).2 x - 4 * mu L U x + plf L (CAP.Face.st s1 (trQ s0 l e1)) x) +
      ((√(2 - 2 * y))⁻¹ - ss l (eS e2).1 (eS e2).2 y - 4 * mu L U y + plf L (CAP.Face.st s2 (trQ s0 l e2)) y) +
      ((√(2 - 2 * z))⁻¹ - ss l (eS e3).1 (eS e3).2 z - 4 * mu L U z + plf L (CAP.Face.st s3 (trQ s0 l e3)) z) + (qp L U x y z + qp L U y x z + qp L U z x y) +
      ((l.m / 2 ^ 10 + ln l.d x1 / 2 ^ 10) * CAP.Face.angle x y z + (l.m / 2 ^ 10 + ln l.d x2 / 2 ^ 10) * CAP.Face.angle y x z + (l.m / 2 ^ 10 + ln l.d x3 / 2 ^ 10) * CAP.Face.angle z x y)

section
variable {far n' : ℕ} {L : List Nd} {R : List Row} {hats : List ℕ} {p : ℕ → ℝ} {s0 o1 o2 oc : ℕ} {q : Cq}
theorem ends_E : ∀ p ∈ degE, p.1 < 19 ∧ p.2 < 19 ∧ p.1 ≠ p.2 := by decide
set_option maxRecDepth 20000 in
theorem ends_N : ∀ p ∈ degN, p.1 < 19 ∧ p.2 < 19 ∧ p.1 ≠ p.2 := by decide
/-- the tests of the transfers of a certificate -/
structure TrP (l : Lq) : Prop where
  tl : ∀ e < 51, tv l.kn l.tr 0 e < B ^ 50
  td : ∀ e < 51, ∀ j < 50, dg B (tv l.kn l.tr 0 e) j < 268435456
theorem ser_ss {l : Lq} {tu Ks : ℕ} {σ : ℕ → ℕ → ℕ → ℕ} (sv : ∀ k < 6, ∀ i < 19, ∀ j < 19, (σ k i j : ℤ) = gmF (colsF (lqT l tu Ks) k) i j + offF o1 o2 k +
    balA (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0) (List.zip (lqT l tu Ks).mu []) k i j) {i j : ℕ} (hi : i < 19) (hj : j < 19) (u : ℝ) :
    ser leg (hh o1 o2 fun k => σ k i j) u = ss l i j u :=
  ser_hh (g := fun k => gmF (colsF l k) i j) (fun k hk => by
    rw [sv k hk i hi j hj, show colsF (lqT l tu Ks) k = colsF l k by unfold colsF lqT; rfl]
    have : balA (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0) (List.zip (lqT l tu Ks).mu []) k i j = 0 := by unfold balA lqT; simp
    rw [this, add_zero]) u
def ty0 : Ty := ⟨0, 0, 0, 0, 0, 0⟩
set_option maxHeartbeats 1000000 in
/-- **The types of a part.** Every type has its bound in one of the turns. -/
theorem deg_types (P : CqP leg 180960000 far n' L R hats p s0 o1 o2 oc q) {l : Lq} (T : TrP l) {ts : List Ty} (hl : ts.length = 34)
    (hs : ∀ t ∈ ts, (fdD t).e1 < 51 ∧ (fdD t).e2 < 51 ∧ (fdD t).e3 < 51) {tu Ks lo hi : ℕ} (t : leafF q (hqOf (hdD ts)) [] lo hi (lqT l tu Ks) = true) : ∀ i < 34, ∀ τ, ts.getD i ty0 = τ →
      TyD L (uL 50 (nuL l) hats) l (oc / 2 ^ 50 + 65535 * s0 / 2 ^ 27) s0 lo hi τ.i1 τ.i2 τ.i3 (fdD τ).e1 (fdD τ).e2 (fdD τ).e3 (fdD τ).s1 (fdD τ).s2 (fdD τ).s3 (((2147483648 - ln Ks i : ℕ) : ℝ) / 2 ^ 26) ∨
      TyD L (uL 50 (nuL l) hats) l (oc / 2 ^ 50 + 65535 * s0 / 2 ^ 27) s0 lo hi τ.i2 τ.i3 τ.i1 (fdD τ).e2 (fdD τ).e3 (fdD τ).e1 (fdD τ).s2 (fdD τ).s3 (fdD τ).s1 (((2147483648 - ln Ks i : ℕ) : ℝ) / 2 ^ 26) ∨
      TyD L (uL 50 (nuL l) hats) l (oc / 2 ^ 50 + 65535 * s0 / 2 ^ 27) s0 lo hi τ.i3 τ.i1 τ.i2 (fdD τ).e3 (fdD τ).e1 (fdD τ).e2 (fdD τ).s3 (fdD τ).s1 (fdD τ).s2 (((2147483648 - ln Ks i : ℕ) : ℝ) / 2 ^ 26) := by
  obtain ⟨σ, tr, tu', ⟨sv, -, fa, -⟩, tr0⟩ := leafF_sound (D := fun _ _ _ => 0) (E := fun _ _ _ => 0) (F := fun _ _ _ => 0) P ends_E ends_N (h := hdD ts) rfl
    (by show (ts.map fdD).length = 34; rw [List.length_map, hl]) (fun f hf => by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hf; exact hs t ht) (fun x hx => by simp [lqT] at hx) t
  have trE : ∀ e < 51, ∀ j < 50, tr e j = trQ s0 l e j := fun e he j hj => by
    have := tr0 e he (dg B (tv l.kn l.tr 0 e)) (pk_dg (T.tl e he)).symm (T.td e he) j hj
    rw [this]; rfl
  have len := P.len
  have stE : ∀ e < 51, ∀ (s : Bool) (u : ℝ), plf L (CAP.Face.st s (tr e)) u = plf L (CAP.Face.st s (trQ s0 l e)) u := fun e he s u => by
    refine plf_congr (fun j hj => ?_) u
    unfold CAP.Face.st
    rw [trE _ he j (by omega)]
  have e19 : ∀ e < 51, (eS e).1 < 19 ∧ (eS e).2 < 19 := by decide
  have edE := edsK_all (h := hdD ts) rfl lo hi
  intro i hi' τ hv
  obtain ⟨-, fp⟩ := fa i (by show i < (ts.map fdD).length; rw [List.length_map, hl]; exact hi')
  have gF : (hdD ts).F.getD i fd0 = fdD τ := by
    show (ts.map fdD).getD i fd0 = _
    rw [← hv, List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  rw [gF] at fp
  beta_reduce at fp
  have mt : τ ∈ ts := by rw [← hv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
  obtain ⟨h1, h2, h3⟩ := hs τ mt
  have key : ∀ x1 x2 x3 e1 e2 e3 s1 s2 s3, e1 < 51 → e2 < 51 → e3 < 51 → FaceP leg L (uL 50 (nuL (lqT l tu Ks)) hats) ((180960000 : ℕ) / 100000000) (lqT l tu Ks).m (lqT l tu Ks).d
      (oc / 2 ^ 50 + 65535 * s0 / 2 ^ 27) (fun e => hh o1 o2 fun j => σ j (edAt (edsK lo hi (hdD ts).E 0 [] []) e).y (edAt (edsK lo hi (hdD ts).E 0 [] []) e).z) tr (edsK lo hi (hdD ts).E 0 [] [])
      ⟨x1, x2, x3, e1, e2, e3, s1, s2, s3, 2147483648 - ln Ks i⟩ →
      TyD L (uL 50 (nuL l) hats) l (oc / 2 ^ 50 + 65535 * s0 / 2 ^ 27) s0 lo hi x1 x2 x3 e1 e2 e3 s1 s2 s3 (((2147483648 - ln Ks i : ℕ) : ℝ) / 2 ^ 26) := by
    intro x1 x2 x3 e1 e2 e3 s1 s2 s3 k1 k2 k3 fp x y z hx hy hz x1' y1' z1' c1 c2 c3
    obtain ⟨a1, a2, a3, a4⟩ := edE _ k1
    obtain ⟨b1, b2, b3, b4⟩ := edE _ k2
    obtain ⟨d1, d2, d3, d4⟩ := edE _ k3
    have := fp x y z (by simp only [a3, a4]; exact hx) (by simp only [b3, b4]; exact hy) (by simp only [d3, d4]; exact hz) x1' y1' z1' c1 c2 c3
    simp only [a1, a2, b1, b2, d1, d2] at this
    unfold CAP.Face.side at this
    rw [stE _ k1, stE _ k2, stE _ k3] at this
    have q1 := ser_ss sv (e19 _ k1).1 (e19 _ k1).2 x
    have q2 := ser_ss sv (e19 _ k2).1 (e19 _ k2).2 y
    have q3 := ser_ss sv (e19 _ k3).1 (e19 _ k3).2 z
    unfold eS at q1 q2 q3
    have dE : (hdD ts).E = degE := rfl
    rw [dE, q1, q2, q3] at this
    exact this
  have kk : ln (lqT l tu Ks).Ks i = ln Ks i := rfl
  rw [kk] at fp
  match tu' i, fp with
  | 0, fp => exact .inl (key _ _ _ _ _ _ _ _ _ h1 h2 h3 fp)
  | 1, fp => exact .inr (.inl (key _ _ _ _ _ _ _ _ _ h2 h3 h1 fp))
  | _ + 2, fp => exact .inr (.inr (key _ _ _ _ _ _ _ _ _ h3 h1 h2 fp))
set_option maxRecDepth 20000 in
/-- the pairs that are no edges -/
theorem deg_outer (P : CqP leg 180960000 far n' L R hats p s0 o1 o2 oc q) {l : Lq} {ts : List Ty} (hl : ts.length = 34)
    (hs : ∀ t ∈ ts, (fdD t).e1 < 51 ∧ (fdD t).e2 < 51 ∧ (fdD t).e3 < 51) {tu Ks lo hi : ℕ} (t : leafF q (hqOf (hdD ts)) [] lo hi (lqT l tu Ks) = true) : ∀ k < 7, ∀ u : ℝ, p 0 ≤ u → u ≤ p n' →
      ((ln l.ks k * 262144 : ℕ) : ℝ) / 2 ^ 50 ≤ (√(2 - 2 * u))⁻¹ - ss l (degN.getD k (0, 0)).1 (degN.getD k (0, 0)).2 u := by
  obtain ⟨σ, tr, tu', ⟨sv, out, -⟩, -⟩ := leafF_sound (D := fun _ _ _ => 0) (E := fun _ _ _ => 0) (F := fun _ _ _ => 0) P ends_E ends_N (h := hdD ts) rfl
    (by show (ts.map fdD).length = 34; rw [List.length_map, hl]) (fun f hf => by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hf; exact hs t ht) (fun x hx => by simp [lqT] at hx) t
  intro k hk u h0 h1
  have n19 : ∀ k < 7, (degN.getD k (0, 0)).1 < 19 ∧ (degN.getD k (0, 0)).2 < 19 := by decide
  have := out k (by show k < degN.length; exact lt_of_lt_of_le hk (by decide)) u h0 h1
  rw [show (hdD ts).N = degN from rfl, ser_ss sv (n19 k hk).1 (n19 k hk).2] at this
  exact this
end

/-! ### The labels of the points -/
/-- the series is constant on the flags -/
def ColP (l : Lq) : Prop := ∀ k < 6, ∀ C ∈ colsF l k, ∀ i < 7, lamF C i = lamF C (2 * flg i - 1)
theorem flg_lt {i : ℕ} (h : i < 7) : flg i < 4 := by have : ∀ i < 7, flg i < 4 := by decide
                                                     exact this i h
theorem ss_flg {l : Lq} (C : ColP l) {i j i' j' : ℕ} (hi : i < 7) (hj : j < 7) (hi' : i' < 7) (hj' : j' < 7) (ei : flg i = flg i') (ej : flg j = flg j') (u : ℝ) : ss l i j u = ss l i' j' u := by
  unfold ss gmF
  refine sum_congr rfl fun k hk => ?_
  rw [List.map_congr_left fun c hc => by rw [C k (mem_range.mp hk) c hc i hi, C k (mem_range.mp hk) c hc j hj, ei, ej, ← C k (mem_range.mp hk) c hc i' hi', ← C k (mem_range.mp hk) c hc j' hj']]
/-- the kinds of the sides that occur -/
def kOK (f g : ℕ) : Prop := f < 4 ∧ g < 4 ∧ knd f g < 8
instance (f g : ℕ) : Decidable (kOK f g) := by unfold kOK; infer_instance
theorem slo_form (f g a b : ℕ) (ha : a ≤ 2) (hb : b ≤ 2) : ∃ r < 4, slo f g a b = 4 * knd f g + r := by
  have : ∀ a ≤ 2, ∀ b ≤ 2, cond (Nat.beq a b) 0 (Nat.add a b) < 4 := by decide
  exact ⟨_, this a ha b hb, rfl⟩
theorem slo_lt {f g a b : ℕ} (h : kOK f g) (ha : a ≤ 2) (hb : b ≤ 2) : slo f g a b < 51 := by
  obtain ⟨r, hr, e⟩ := slo_form f g a b ha hb
  rw [e]; have := h.2.2; omega
theorem slo_symm (f g a b : ℕ) (hf : f < 4) (hg : g < 4) : slo f g a b = slo g f a b := by
  have : ∀ f < 4, ∀ g < 4, knd f g = knd g f := by decide
  unfold slo; rw [this f hf g hg]
theorem slo_swap (f g a b : ℕ) (ha : a ≤ 2) (hb : b ≤ 2) : slo f g a b = slo f g b a := by
  have : ∀ a ≤ 2, ∀ b ≤ 2, cond (Nat.beq a b) 0 (Nat.add a b) = cond (Nat.beq b a) 0 (Nat.add b a) := by decide
  unfold slo; rw [this a ha b hb]
theorem clr_le (f g h : ℕ) (hh : h < 4) : clr f g h ≤ 2 := by
  have : ∀ h < 4, ∀ c : Bool, cond c (Nat.sub h 1) (cond (Nat.beq h 0) 0 (cond (Nat.beq h 3) 2 1)) ≤ 2 := by decide
  exact this h hh _
theorem clr_symm (f g h : ℕ) : clr f g h = clr g f h := by unfold clr; rw [Bool.or_comm]
/-- **The series of a side.** -/
theorem ss_slot {l : Lq} (C : ColP l) {i j a b : ℕ} (hi : i < 7) (hj : j < 7) (ha : a ≤ 2) (hb : b ≤ 2) (k : kOK (flg i) (flg j)) (u : ℝ) :
    ss l (eS (slo (flg i) (flg j) a b)).1 (eS (slo (flg i) (flg j) a b)).2 u = ss l i j u := by
  obtain ⟨r, hr, e⟩ := slo_form (flg i) (flg j) a b ha hb
  rw [e]
  have key : ∀ f < 4, ∀ g < 4, ∀ r < 4, 8 ≤ knd f g ∨ ((eS (4 * knd f g + r)).1 < 7 ∧ (eS (4 * knd f g + r)).2 < 7) ∧
      ((flg (eS (4 * knd f g + r)).1 = f ∧ flg (eS (4 * knd f g + r)).2 = g) ∨ (flg (eS (4 * knd f g + r)).1 = g ∧ flg (eS (4 * knd f g + r)).2 = f)) := by decide
  obtain ⟨⟨h1, h2⟩, h | h⟩ := (key _ k.1 _ k.2.1 r hr).resolve_left (not_le.mpr k.2.2)
  · exact ss_flg C h1 h2 hi hj h.1 h.2 u
  · rw [ss_symm l i j]; exact ss_flg C h1 h2 hj hi h.1 h.2 u

section tile
variable {Y : Config} {A : Faceted Y} {T : Tri Label} (c : Compat A T) {L : List Nd} {U : List ℕ} {s0 : ℕ} {l : Lq} {o : ℝ} {lab : Label → ℕ}
/-- the colours of the two points at the side `y z` of the triangle with the third point `x` -/
def ca (lab : Label → ℕ) (x y z : Label) : ℕ := clr (flg (lab y)) (flg (lab z)) (flg (lab x))
/-- number and sign of the transfer to the triangle `x y z` over the side `y z` -/
def es (T : Tri Label) (lab : Label → ℕ) (x y z : Label) : ℕ := slo (flg (lab y)) (flg (lab z)) (ca lab x y z) (ca lab (beh T y z x) y z)
def sg (T : Tri Label) (lab : Label → ℕ) (x y z : Label) : Bool := Nat.ble (ca lab x y z) (ca lab (beh T y z x) y z)
def eD (Y : Config) (l : Lq) (lab : Label → ℕ) (y z : Label) : ℝ := (√(2 - 2 * product Y y z))⁻¹ - ss l (lab y) (lab z) (product Y y z)
open Classical in
def tD (A : Faceted Y) (T : Tri Label) (L : List Nd) (U : List ℕ) (s0 : ℕ) (l : Lq) (lab : Label → ℕ) (x y z : Label) : ℝ :=
  (if {y, z, x} ∈ A.tiles then plf L (CAP.Face.st (sg T lab x y z) (trQ s0 l (es T lab x y z))) (product Y y z) else 0) - mu L U (product Y y z) * quo (product Y y z) (product Y x y) (product Y x z)
include c
/-- the bound of a type for a tile -/
theorem tile_bdD (K : Known) (hY : minimizes Y) (C : ColP l) (hl : ∀ v, lab v < 7) (kk : ∀ y z, T.adj y z → kOK (flg (lab y)) (flg (lab z))) {lo hi : ℕ}
    (rg : ∀ x y z, ({y, z, x} : Finset Label) ∈ A.tiles → InR L (l8 lo (es T lab x y z)) (l8 hi (es T lab x y z)) (product Y y z)) {a b d : Label} (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d)
    (t : {a, b, d} ∈ A.tiles) {k : ℝ} (ty : TyD L U l o s0 lo hi (lab a) (lab b) (lab d) (es T lab a b d) (es T lab b a d) (es T lab d a b) (sg T lab a b d) (sg T lab b a d) (sg T lab d a b) k) :
    k - (o + o + o) ≤ G Y (eD Y l lab) (tD A T L U s0 l lab) (wL l lab) a b d + G Y (eD Y l lab) (tD A T L U s0 l lab) (wL l lab) b a d + G Y (eD Y l lab) (tD A T L U s0 l lab) (wL l lab) d a b := by
  have hy := hY.1
  have cap := K.h19 Y hY
  have p1 : ({b, d, a} : Finset Label) = {a, b, d} := by ext; simp only [mem_insert, mem_singleton]; tauto
  have p2 : ({a, d, b} : Finset Label) = {a, b, d} := by ext; simp only [mem_insert, mem_singleton]; tauto
  have r1 := rg a b d (p1 ▸ t)
  have r2 := rg b a d (p2 ▸ t)
  have r3 := rg d a b t
  have p12 := prod_lt hy ab
  have p13 := prod_lt hy ad
  have p23 := prod_lt hy bd
  have M1 : a ∈ ({a, b, d} : Finset Label) := by simp
  have M2 : b ∈ ({a, b, d} : Finset Label) := by simp
  have M3 : d ∈ ({a, b, d} : Finset Label) := by simp
  have s21 := prod_symm Y b a
  have s31 := prod_symm Y d a
  have s32 := prod_symm Y d b
  have c1 := circ_tile hy.2 cap t M1 M2 M3 p12 p13
  have c2 := circ_tile hy.2 cap t M2 M1 M3 (s21 ▸ p12) p23
  have c3 := circ_tile hy.2 cap t M3 M1 M2 (s31 ▸ p13) (s32 ▸ p23)
  rw [s21] at c2
  rw [s31, s32] at c3
  have fin := ty _ _ _ r1 r2 r3 p23 p13 p12 c1 c2 c3
  have cl : ∀ x y z, ca lab x y z ≤ 2 := fun x y z => clr_le _ _ _ (flg_lt (hl x))
  have s1 : ∀ x y z : Label, T.adj y z → ∀ u, ss l (eS (es T lab x y z)).1 (eS (es T lab x y z)).2 u = ss l (lab y) (lab z) u := fun x y z e u => ss_slot C (hl y) (hl z) (cl ..) (cl ..) (kk y z e) u
  rw [s1 a b d (tile_adj c (p1 ▸ t) bd), s1 b a d (tile_adj c (p2 ▸ t) ad), s1 d a b (tile_adj c t ab)] at fin
  refine fin.trans (le_of_eq ?_)
  unfold G eD tD wL qp
  rw [if_pos (p1 ▸ t), if_pos (p2 ▸ t), if_pos t, s21, s31, s32]
  clear fin c1 c2 c3 r1 r2 r3 ty s1
  generalize product Y a b = u
  generalize product Y a d = v
  generalize product Y b d = w
  unfold ang
  rw [quo_swap w, quo_swap v, quo_swap u, CAP.Face.angle_swap w, CAP.Face.angle_swap v, CAP.Face.angle_swap u]
  ring
/-- the transfers between equal colours are at most zero -/
def ZerP (s0 : ℕ) (l : Lq) : Prop := ∀ κ < 8, ∀ j < 50, 2 * dg B (tv l.kn l.tr 0 (4 * κ)) j ≤ 65535 * s0
/-- **The two transfers of an edge.** -/
theorem tr_cancel (Z : ZerP s0 l) (len : L.length = 50) (hl : ∀ v, lab v < 7) (kk : ∀ y z, T.adj y z → kOK (flg (lab y)) (flg (lab z))) {x x' y z : Label} (xx : x ≠ x')
    (t1 : ({y, z, x} : Finset Label) ∈ A.tiles) (t2 : ({y, z, x'} : Finset Label) ∈ A.tiles) (u : ℝ) :
    plf L (CAP.Face.st (sg T lab x y z) (trQ s0 l (es T lab x y z))) u + plf L (CAP.Face.st (sg T lab x' y z) (trQ s0 l (es T lab x' y z))) u ≤ 0 := by
  obtain ⟨n1, n2, n3⟩ := tile_ne A t1
  obtain ⟨-, m2, m3⟩ := tile_ne A t2
  have b1 := beh_other c n1 n2.symm n3.symm m2.symm m3.symm xx t1 t2
  have b2 := beh_other c n1 m2.symm m3.symm n2.symm n3.symm xx.symm t2 t1
  have cl : ∀ x y z, ca lab x y z ≤ 2 := fun x y z => clr_le _ _ _ (flg_lt (hl x))
  have kd := (kk y z (tile_adj c t1 n1)).2.2
  unfold sg es
  rw [b1, b2, slo_swap _ _ (ca lab x' y z) (ca lab x y z) (cl ..) (cl ..)]
  have ha := cl x y z
  have hb := cl x' y z
  generalize ca lab x y z = a at *
  generalize ca lab x' y z = b at *
  by_cases e : a = b
  · subst e
    have np : ∀ v, plf L (CAP.Face.st (Nat.ble a a) (trQ s0 l (slo (flg (lab y)) (flg (lab z)) a a))) v ≤ 0 := fun v => by
      refine plf_nonpos (fun j hj => ?_) _
      have es : Nat.ble a a = true := Nat.ble_eq_true_of_le le_rfl
      have e4 : slo (flg (lab y)) (flg (lab z)) a a = 4 * knd (flg (lab y)) (flg (lab z)) := by unfold slo; rw [show Nat.beq a a = true from Nat.beq_refl a]; rfl
      rw [es, e4]
      show trQ s0 l _ j ≤ 0
      unfold trQ
      have := Z _ kd j (by omega)
      have : (2 * dg B (tv l.kn l.tr 0 (4 * knd (flg (lab y)) (flg (lab z)))) j : ℝ) ≤ 65535 * s0 := by exact_mod_cast this
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    linarith [np u]
  · have k : Nat.ble a b ≠ Nat.ble b a := by
      have : ∀ a ≤ 2, ∀ b ≤ 2, a ≠ b → Nat.ble a b ≠ Nat.ble b a := by decide
      exact this a ha b hb e
    refine le_of_eq ?_
    generalize trQ s0 l (slo (flg (lab y)) (flg (lab z)) a b) = v
    cases h1 : Nat.ble a b <;> cases h2 : Nat.ble b a
    · exact absurd (h1.trans h2.symm) k
    · show plf L (fun a => -v a) u + plf L v u = 0; rw [plf_neg]; ring
    · show plf L v u + plf L (fun a => -v a) u = 0; rw [plf_neg]; ring
    · exact absurd (h1.trans h2.symm) k
end tile
end N19.Deg
