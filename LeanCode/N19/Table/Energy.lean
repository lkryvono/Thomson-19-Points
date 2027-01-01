import N19.Bound.Tree
import N19.Table.Triangulation

/-! # A table of face values bounds the energy of every labelled triangulation

The points have labels below 16; the colour of a label is its rest modulo 4. A corner of a triangle has the *key* `label + 16 · colour of the point behind the opposite side`. The transfer
between the two triangles at an edge depends only on the colours of their third points. So the lower bound of a triangle is a function of three keys, and the tests of the types of triangles are
leaves of a fictitious triangulation, whose points are the labels and whose edges are the pairs of colours. -/
noncomputable section
namespace N19.Lab
open Finset CAP.Face CAP.Face.K CaseGeometry N19.Hull CAP.Census
open scoped RealInnerProductSpace
local notation "B" => (4294967296 : ℕ)
attribute [local irreducible] CAP.Face.pk

/-! ### The numbers of a table -/
/-- the number of the transfer for two colours -/
def eix (a b : ℕ) : ℕ := [6, 0, 1, 2, 0, 6, 3, 4, 1, 3, 6, 5, 2, 4, 5, 6].getD (4 * a + b) 6
theorem eix_symm : ∀ a < 4, ∀ b < 4, eix a b = eix b a := by decide
theorem eix_lt (a b : ℕ) : eix a b < 7 := by
  have : ∀ i < 16, [6, 0, 1, 2, 0, 6, 3, 4, 1, 3, 6, 5, 2, 4, 5, 6].getD i 6 < 7 := by decide
  unfold eix
  by_cases h : 4 * a + b < 16
  · exact this _ h
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using h)]; decide
/-- the transfer of a key, and its sign -/
def kE (κ : ℕ) : ℕ := eix (κ % 16 % 4) (κ / 16)
def kS (κ : ℕ) : Bool := Nat.ble (κ % 16 % 4) (κ / 16)
/-- a type of triangles as a face of the fictitious triangulation -/
def fdT (t : ℕ × ℕ × ℕ × ℕ) : Fd := ⟨t.1 % 16, t.2.1 % 16, t.2.2.1 % 16, kE t.1, kE t.2.1, kE t.2.2.1, kS t.1, kS t.2.1, kS t.2.2.1⟩
def hdT (ts : List (ℕ × ℕ × ℕ × ℕ)) : Hd := ⟨List.replicate 51 (0, 1), ts.map fdT, List.replicate 130 (0, 1)⟩
/-- the numbers of a table with the turns and the constants of a part of the types -/
def lqT (l : Lq) (tu Ks : ℕ) : Lq := ⟨l.m, l.n0, l.n1, l.n2, l.n3, l.n4, l.n5, l.d, l.L1, l.L2, l.L3, l.L4, l.L5, l.L6, l.l, l.l', l.kn, l.tr, l.ks, tu, Ks, []⟩
/-- the transfer with the number `e` at the node `j` -/
def trQ (s0 : ℕ) (l : Lq) (e j : ℕ) : ℝ := (2 * (dg B (tv l.kn l.tr 0 e) j : ℝ) - 65535 * s0) / 2 ^ 27
def tf (s0 : ℕ) (l : Lq) (κ : ℕ) : ℕ → ℝ := CAP.Face.st (kS κ) (trQ s0 l (kE κ))
/-- the coefficients of the series that all pairs share -/
def gk (l : Lq) (k : ℕ) : ℤ := gmF (colsF l k) 0 0
def serR (l : Lq) (u : ℝ) : ℝ := ∑ k ∈ range 6, (gk l k : ℝ) / 2 ^ 26 * Zonal.P (k + 1) u

/-- What the test says about a type: the weights of the labels `x1, x2, x3`, the transfers `v1, v2, v3` of the opposite sides, the bound `k`. -/
def TyP (L : List Nd) (U : List ℕ) (l : Lq) (o : ℝ) (x1 x2 x3 : ℕ) (v1 v2 v3 : ℕ → ℝ) (k : ℝ) : Prop :=
  ∀ x y z : ℝ, InR L 0 50 x → InR L 0 50 y → InR L 0 50 z → x < 1 → y < 1 → z < 1 →
    Circ ((180960000 : ℕ) / 100000000) (2 - 2 * x) ((2 - 2 * y) + (2 - 2 * z)) → Circ ((180960000 : ℕ) / 100000000) (2 - 2 * y) ((2 - 2 * x) + (2 - 2 * z)) →
    Circ ((180960000 : ℕ) / 100000000) (2 - 2 * z) ((2 - 2 * x) + (2 - 2 * y)) →
    k - (o + o + o) ≤ ((√(2 - 2 * x))⁻¹ - serR l x - 4 * mu L U x + plf L v1 x) + ((√(2 - 2 * y))⁻¹ - serR l y - 4 * mu L U y + plf L v2 y) +
      ((√(2 - 2 * z))⁻¹ - serR l z - 4 * mu L U z + plf L v3 z) + (qp L U x y z + qp L U y x z + qp L U z x y) +
      ((l.m / 2 ^ 10 + ln l.d x1 / 2 ^ 10) * CAP.Face.angle x y z + (l.m / 2 ^ 10 + ln l.d x2 / 2 ^ 10) * CAP.Face.angle y x z + (l.m / 2 ^ 10 + ln l.d x3 / 2 ^ 10) * CAP.Face.angle z x y)

theorem plf_congr {L : List Nd} {v w : ℕ → ℝ} (h : ∀ j < L.length, v j = w j) (u : ℝ) : plf L v u = plf L w u := by
  unfold plf
  split_ifs with c
  · have s := (Nat.find_spec c).1
    rw [h _ (by omega), h _ s]
  · rfl
theorem plf_nonpos {L : List Nd} {v : ℕ → ℝ} (h : ∀ j < L.length, v j ≤ 0) (u : ℝ) : plf L v u ≤ 0 := by
  unfold plf
  split_ifs with c
  · have s := (Nat.find_spec c).2
    have s1 := (Nat.find_spec c).1
    have : pos (pt L (Nat.find c)) (pt L (Nat.find c + 1)) u ∈ Set.Icc (0 : ℝ) 1 := by
      unfold pos
      rcases s.1.trans s.2 |>.eq_or_lt with e | l
      · rw [e]; simp
      · exact ⟨div_nonneg (by linarith [s.1]) (by linarith), (div_le_one (by linarith)).mpr (by linarith [s.2])⟩
    unfold lerp
    have a := this.1; have b := this.2
    have q : (0 : ℝ) ≤ 1 - pos (pt L (Nat.find c)) (pt L (Nat.find c + 1)) u := by linarith
    have h1 := mul_nonpos_of_nonneg_of_nonpos q (h _ (by omega : Nat.find c < L.length))
    have h2 := mul_nonpos_of_nonneg_of_nonpos a (h _ s1)
    linarith
  · exact le_rfl

/-- the tests of the numbers of a table: all columns are constant, the transfers have small digits, the transfer between equal colours is constant and at most zero -/
structure TabP (s0 : ℕ) (l : Lq) : Prop where
  c : ∀ k < 6, ∀ C ∈ colsF l k, lamF C 0 = lamF C 1
  tl : ∀ e < 51, tv l.kn l.tr 0 e < B ^ 50
  td : ∀ e < 51, ∀ j < 50, dg B (tv l.kn l.tr 0 e) j < 268435456
  t6 : ∀ j < 50, 2 * dg B (tv l.kn l.tr 0 6) j ≤ 65535 * s0

section
variable {far n' : ℕ} {L : List Nd} {R : List Row} {hats : List ℕ} {p : ℕ → ℝ} {s0 o1 o2 oc : ℕ} {q : Cq}
theorem gk_eq {l : Lq} {s0 : ℕ} (T : TabP s0 l) {k : ℕ} (hk : k < 6) : gmF (colsF l k) 0 1 = gk l k := by
  unfold gk gmF
  exact congrArg List.sum (List.map_congr_left fun C hC => by rw [T.c k hk C hC])
set_option maxHeartbeats 1000000 in
/-- **The types of a part.** Every type has its bound in one of the turns. -/
theorem part_types (P : CqP leg 180960000 far n' L R hats p s0 o1 o2 oc q) {l : Lq} (T : TabP s0 l) {ts : List (ℕ × ℕ × ℕ × ℕ)} (hl : ts.length = 34) {tu Ks hi : ℕ} (h50 : ∀ e < 51, l8 hi e = 50)
    (t : leafF q (hqOf (hdT ts)) [] 0 hi (lqT l tu Ks) = true) : ∀ i < 34, ∀ κ1 κ2 κ3 v, ts.getD i (0, 0, 0, 0) = (κ1, κ2, κ3, v) →
      TyP L (uL 50 (nuL l) hats) l (oc / 2 ^ 50 + 65535 * s0 / 2 ^ 27) (κ1 % 16) (κ2 % 16) (κ3 % 16) (tf s0 l κ1) (tf s0 l κ2) (tf s0 l κ3) (((2147483648 - ln Ks i : ℕ) : ℝ) / 2 ^ 26) ∨
      TyP L (uL 50 (nuL l) hats) l (oc / 2 ^ 50 + 65535 * s0 / 2 ^ 27) (κ2 % 16) (κ3 % 16) (κ1 % 16) (tf s0 l κ2) (tf s0 l κ3) (tf s0 l κ1) (((2147483648 - ln Ks i : ℕ) : ℝ) / 2 ^ 26) ∨
      TyP L (uL 50 (nuL l) hats) l (oc / 2 ^ 50 + 65535 * s0 / 2 ^ 27) (κ3 % 16) (κ1 % 16) (κ2 % 16) (tf s0 l κ3) (tf s0 l κ1) (tf s0 l κ2) (((2147483648 - ln Ks i : ℕ) : ℝ) / 2 ^ 26) := by
  have E01 : ∀ e < 51, (hdT ts).E.getD e (0, 0) = (0, 1) := fun e he => by
    show (List.replicate 51 (0, 1)).getD e (0, 0) = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos he]; rfl
  have mrep : ∀ n, ∀ p ∈ List.replicate n ((0, 1) : ℕ × ℕ), p.1 < 19 ∧ p.2 < 19 ∧ p.1 ≠ p.2 := fun n p hp => by rw [(List.mem_replicate.mp hp).2]; decide
  obtain ⟨σ, tr, tu', ⟨sv, -, fa, -⟩, tr0⟩ := leafF_sound (D := fun _ _ _ => 0) (E := fun _ _ _ => 0) (F := fun _ _ _ => 0) P (mrep 51) (mrep 130) (List.length_replicate ..) (by show (ts.map fdT).length = 34; rw [List.length_map, hl]) (fun f hf => by
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hf
    have h7 := fun a b => (eix_lt a b).trans (by norm_num : 7 < 51)
    exact ⟨h7 _ _, h7 _ _, h7 _ _⟩) (fun x hx => by simp [lqT] at hx) t
  -- the series
  have ser0 : ∀ u, ser leg (hh o1 o2 fun j => σ j 0 1) u = serR l u := fun u =>
    ser_hh (g := gk l) (fun k hk => by
      have := sv k hk 0 (by norm_num) 1 (by norm_num)
      rw [this, show colsF (lqT l tu Ks) k = colsF l k by unfold colsF lqT; rfl, gk_eq T hk]
      have : balA (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0) (List.zip (lqT l tu Ks).mu []) k 0 1 = 0 := by unfold balA lqT; simp
      rw [this, add_zero]) u
  -- the transfers
  have trE : ∀ e < 51, ∀ j < 50, tr e j = trQ s0 l e j := fun e he j hj => by
    have := tr0 e he (dg B (tv l.kn l.tr 0 e)) (pk_dg (T.tl e he)).symm (T.td e he) j hj
    rw [this]; rfl
  have len := P.len
  have stE : ∀ κ u, plf L (CAP.Face.st (kS κ) (tr (kE κ))) u = plf L (tf s0 l κ) u := fun κ u => by
    refine plf_congr (fun j hj => ?_) u
    have k7 : kE κ < 51 := (eix_lt _ _).trans (by norm_num)
    unfold tf CAP.Face.st
    rw [trE _ k7 j (by omega)]
  have edE : ∀ e < 51, (edAt (edsK 0 hi (hdT ts).E 0 [] []) e).y = 0 ∧ (edAt (edsK 0 hi (hdT ts).E 0 [] []) e).z = 1 ∧ (edAt (edsK 0 hi (hdT ts).E 0 [] []) e).lo = 0 ∧
      (edAt (edsK 0 hi (hdT ts).E 0 [] []) e).hi = 50 := fun e he => by
    have := edsK_get (lo := 0) (hi := hi) (i := 0) (s := []) (t := []) (E := (hdT ts).E) (e := e) (by show e < (List.replicate 51 _).length; rw [List.length_replicate]; exact he)
    rw [zero_add, E01 e he, h50 e he, show l8 0 e = 0 by unfold l8; simp] at this
    exact this
  intro i hi' κ1 κ2 κ3 v hv
  obtain ⟨-, fp⟩ := fa i (by show i < (ts.map fdT).length; rw [List.length_map, hl]; exact hi')
  have gF : (hdT ts).F.getD i fd0 = fdT (κ1, κ2, κ3, v) := by
    show (ts.map fdT).getD i fd0 = _
    rw [← hv, List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  rw [gF] at fp
  beta_reduce at fp
  have k7 : ∀ κ, kE κ < 51 := fun κ => (eix_lt _ _).trans (by norm_num)
  have key : ∀ x1 x2 x3 κ1 κ2 κ3, FaceP leg L (uL 50 (nuL (lqT l tu Ks)) hats) ((180960000 : ℕ) / 100000000) (lqT l tu Ks).m (lqT l tu Ks).d (oc / 2 ^ 50 + 65535 * s0 / 2 ^ 27)
      (fun e => hh o1 o2 fun j => σ j (edAt (edsK 0 hi (hdT ts).E 0 [] []) e).y (edAt (edsK 0 hi (hdT ts).E 0 [] []) e).z) tr (edsK 0 hi (hdT ts).E 0 [] [])
      ⟨x1, x2, x3, kE κ1, kE κ2, kE κ3, kS κ1, kS κ2, kS κ3, 2147483648 - ln Ks i⟩ →
      TyP L (uL 50 (nuL l) hats) l (oc / 2 ^ 50 + 65535 * s0 / 2 ^ 27) x1 x2 x3 (tf s0 l κ1) (tf s0 l κ2) (tf s0 l κ3) (((2147483648 - ln Ks i : ℕ) : ℝ) / 2 ^ 26) := by
    intro x1 x2 x3 κ1 κ2 κ3 fp x y z hx hy hz x1' y1' z1' c1 c2 c3
    obtain ⟨a1, a2, a3, a4⟩ := edE _ (k7 κ1)
    obtain ⟨b1, b2, b3, b4⟩ := edE _ (k7 κ2)
    obtain ⟨d1, d2, d3, d4⟩ := edE _ (k7 κ3)
    have := fp x y z (by simp only [a3, a4]; exact hx) (by simp only [b3, b4]; exact hy) (by simp only [d3, d4]; exact hz) x1' y1' z1' c1 c2 c3
    simp only [a1, a2, b1, b2, d1, d2, stE] at this
    unfold CAP.Face.side at this
    simp only [ser0] at this
    exact this
  have kk : ln (lqT l tu Ks).Ks i = ln Ks i := rfl
  rw [kk] at fp
  match tu' i, fp with
  | 0, fp => exact .inl (key _ _ _ _ _ _ fp)
  | 1, fp => exact .inr (.inl (key _ _ _ _ _ _ fp))
  | _ + 2, fp => exact .inr (.inr (key _ _ _ _ _ _ fp))
/-- the pairs that are no edges -/
theorem part_outer (P : CqP leg 180960000 far n' L R hats p s0 o1 o2 oc q) {l : Lq} (T : TabP s0 l) {ts : List (ℕ × ℕ × ℕ × ℕ)} (hl : ts.length = 34) {tu Ks hi : ℕ}
    (t : leafF q (hqOf (hdT ts)) [] 0 hi (lqT l tu Ks) = true) (u : ℝ) (h0 : p 0 ≤ u) (h1 : u ≤ p n') : ((ln l.ks 0 * 262144 : ℕ) : ℝ) / 2 ^ 50 ≤ (√(2 - 2 * u))⁻¹ - serR l u := by
  have mrep : ∀ n, ∀ p ∈ List.replicate n ((0, 1) : ℕ × ℕ), p.1 < 19 ∧ p.2 < 19 ∧ p.1 ≠ p.2 := fun n p hp => by rw [(List.mem_replicate.mp hp).2]; decide
  obtain ⟨σ, tr, tu', ⟨sv, out, -⟩, -⟩ := leafF_sound (D := fun _ _ _ => 0) (E := fun _ _ _ => 0) (F := fun _ _ _ => 0) P (mrep 51) (mrep 130) (List.length_replicate ..) (by show (ts.map fdT).length = 34; rw [List.length_map, hl]) (fun f hf => by
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hf
    have h7 := fun a b => (eix_lt a b).trans (by norm_num : 7 < 51)
    exact ⟨h7 _ _, h7 _ _, h7 _ _⟩) (fun x hx => by simp [lqT] at hx) t
  have := out 0 (by show 0 < (List.replicate 130 _).length; rw [List.length_replicate]; norm_num) u h0 h1
  have e : (hdT ts).N.getD 0 (0, 0) = (0, 1) := rfl
  rw [e] at this
  have ser0 : ser leg (hh o1 o2 fun j => σ j 0 1) u = serR l u :=
    ser_hh (g := gk l) (fun k hk => by
      have := sv k hk 0 (by norm_num) 1 (by norm_num)
      rw [this, show colsF (lqT l tu Ks) k = colsF l k by unfold colsF lqT; rfl, gk_eq T hk]
      have : balA (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0) (List.zip (lqT l tu Ks).mu []) k 0 1 = 0 := by unfold balA lqT; simp
      rw [this, add_zero]) u
  rw [ser0] at this
  exact this
end

/-! ### Labelled triangulations -/
/-- the point behind the side `y z` of the triangle with the third point `x` -/
def beh (T : Tri Label) (y z x : Label) : Label := if T.ap y z = x then T.ap z y else T.ap y z
/-- the key of the corner `x` of the triangle `x y z` -/
def ky (T : Tri Label) (lab : Label → ℕ) (x y z : Label) : ℕ := lab x + 16 * (lab (beh T y z x) % 4)

section bound
variable {Y : Config} {A : Faceted Y} {T : Tri Label} (c : Compat A T)
include c
theorem tile_adj {x y z : Label} (t : {x, y, z} ∈ A.tiles) (xy : x ≠ y) : T.adj x y := (c.adj x y).mpr ((A.edge ..).mpr ⟨xy, _, t, by simp, by simp⟩)
theorem beh_tile {x y z : Label} (yz : y ≠ z) (xy : x ≠ y) (xz : x ≠ z) (t : {y, z, x} ∈ A.tiles) :
    ((T.ap y z = x ∧ beh T y z x = T.ap z y) ∨ (T.ap z y = x ∧ beh T y z x = T.ap y z)) ∧ beh T z y x = beh T y z x := by
  have ad := tile_adj c t yz
  have ne := c.ne y z ad
  unfold beh
  rcases c.ap y z x yz xz.symm xy.symm t with h | h
  · have h' : T.ap z y ≠ x := fun e => ne (h.trans e.symm)
    rw [if_pos h, if_neg h']; exact ⟨.inl ⟨h, rfl⟩, rfl⟩
  · have h' : T.ap y z ≠ x := fun e => ne (e.trans h.symm)
    rw [if_neg h', if_pos h]; exact ⟨.inr ⟨h, rfl⟩, rfl⟩
/-- two tiles with a common side lie behind each other -/
theorem beh_other {x x' y z : Label} (yz : y ≠ z) (xy : x ≠ y) (xz : x ≠ z) (xy' : x' ≠ y) (xz' : x' ≠ z) (xx : x ≠ x') (t : {y, z, x} ∈ A.tiles) (t' : {y, z, x'} ∈ A.tiles) : beh T y z x = x' := by
  rcases (beh_tile c yz xy xz t).1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] <;> rcases c.ap y z x' yz xz'.symm xy'.symm t' with h | h
  · exact absurd (h1.symm.trans h) xx
  · exact h
  · exact h
  · exact absurd (h1.symm.trans h) xx

variable {L : List Nd} {U : List ℕ} {s0 : ℕ} {l : Lq} {o : ℝ} {lab : Label → ℕ}
/-- the energy of a pair without the series; the transfer to a triangle, with the multiplier -/
def eL (Y : Config) (l : Lq) (y z : Label) : ℝ := (√(2 - 2 * product Y y z))⁻¹ - serR l (product Y y z)
open Classical in
def tL (A : Faceted Y) (T : Tri Label) (L : List Nd) (U : List ℕ) (s0 : ℕ) (l : Lq) (lab : Label → ℕ) (x y z : Label) : ℝ :=
  (if {y, z, x} ∈ A.tiles then plf L (tf s0 l (ky T lab x y z)) (product Y y z) else 0) - mu L U (product Y y z) * quo (product Y y z) (product Y x y) (product Y x z)
def wL (l : Lq) (lab : Label → ℕ) (v : Label) : ℝ := l.m / 2 ^ 10 + ln l.d (lab v) / 2 ^ 10

/-- the bound of a type for a tile -/
theorem tile_bd (K : Known) (hY : minimizes Y) (len : L.length = 50) (x0 : pt L 0 ≤ 2 * cap% ^ 2 - 1) (x1 : (2 - sep% ^ 2) / 2 ≤ pt L 49) {a b d : Label} (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d)
    (t : {a, b, d} ∈ A.tiles) {k : ℝ} (ty : TyP L U l o (lab a) (lab b) (lab d) (tf s0 l (ky T lab a b d)) (tf s0 l (ky T lab b a d)) (tf s0 l (ky T lab d a b)) k) :
    k - (o + o + o) ≤ G Y (eL Y l) (tL A T L U s0 l lab) (wL l lab) a b d + G Y (eL Y l) (tL A T L U s0 l lab) (wL l lab) b a d + G Y (eL Y l) (tL A T L U s0 l lab) (wL l lab) d a b := by
  have hy := hY.1
  have cap := K.h19 Y hY
  have inr : ∀ {i j : Label}, T.adj i j → InR L 0 50 (product Y i j) := fun {i j} e => by
    obtain ⟨r0, r1⟩ := edge_range K hY A ((c.adj i j).mp e)
    have := inR_all (L := L) (by omega) (x0.trans r0) (by rw [len]; exact r1.trans x1)
    rwa [len] at this
  have p1 : ({b, d, a} : Finset Label) = {a, b, d} := by ext; simp only [mem_insert, mem_singleton]; tauto
  have p2 : ({a, d, b} : Finset Label) = {a, b, d} := by ext; simp only [mem_insert, mem_singleton]; tauto
  have r1 := inr (tile_adj c (p1 ▸ t) bd)
  have r2 := inr (tile_adj c (p2 ▸ t) ad)
  have r3 := inr (tile_adj c t ab)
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
  refine fin.trans (le_of_eq ?_)
  unfold G eL tL wL qp
  rw [if_pos (p1 ▸ t), if_pos (p2 ▸ t), if_pos t, s21, s31, s32]
  clear fin c1 c2 c3 r1 r2 r3 ty
  generalize product Y a b = u
  generalize product Y a d = v
  generalize product Y b d = w
  unfold ang
  rw [quo_swap w, quo_swap v, quo_swap u, CAP.Face.angle_swap w, CAP.Face.angle_swap v, CAP.Face.angle_swap u]
  ring

open Classical in
/-- the directed edges and the triangles of the hull -/
theorem counts (h15 : S15) (h19 : S19) (hY : minimizes Y) : (∑ y, ∑ z, if A.Edge y z then (1 : ℝ) else 0) = 102 ∧ (∑ y, ∑ z, if y ≠ z ∧ ¬A.Edge y z then (1 : ℝ) else 0) = 240 ∧ A.tiles.card = 34 := by
  have hy := hY.1
  have cap : ∀ n : V, ‖n‖ = 1 → ∃ i, cap% < inner ℝ n (Y i) := h19 Y hY
  have fac := h15 Y hY A
  have h0 : (0 : ℝ) ≤ cap% := by norm_num
  have e0 : (∑ y, ∑ z, if A.Edge y z then (1 : ℝ) else 0) = 102 := by
    have d : (∑ v, ((A.atlas.nbr v).card : ℝ)) = 102 := by exact_mod_cast (A.sphere_counts hy h0 cap fac fun i => A.lower_degree hy h0 cap fac i).2
    have q : ∀ y, (∑ z, if A.Edge y z then (1 : ℝ) else 0) = ((A.atlas.nbr y).card : ℝ) := fun y => by
      rw [sum_boole, A.nbr_eq]
      congr 2
      ext z
      rw [mem_filter, A.neighbor_iff]
      exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
    exact (sum_congr rfl fun y _ => q y).trans d
  have t : (∑ y : Label, ∑ z : Label, if y ≠ z then (1 : ℝ) else 0) = 342 := by
    have : ∀ y : Label, (∑ z : Label, if y ≠ z then (1 : ℝ) else 0) = 18 := fun y => by
      rw [show (∑ z : Label, if y ≠ z then (1 : ℝ) else 0) = ∑ z : Label, (1 - if y = z then (1 : ℝ) else 0) from sum_congr rfl fun z _ => by split_ifs <;> simp_all,
        sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, sum_ite_eq, if_pos (mem_univ _)]; norm_num
    simp only [this, sum_const, card_univ, Fintype.card_fin]; norm_num
  have s : (∑ y : Label, ∑ z : Label, if y ≠ z then (1 : ℝ) else 0) = (∑ y, ∑ z, if A.Edge y z then (1 : ℝ) else 0) + ∑ y, ∑ z, if y ≠ z ∧ ¬A.Edge y z then (1 : ℝ) else 0 := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    by_cases ed : A.Edge y z
    · have ne : y ≠ z := ((A.edge y z).mp ed).1
      rw [if_pos ne, if_pos ed, if_neg fun h => h.2 ed, add_zero]
    · by_cases ne : y ≠ z
      · rw [if_pos ne, if_neg ed, if_pos ⟨ne, ed⟩, zero_add]
      · rw [if_neg ne, if_neg ed, if_neg fun h => ne h.1, add_zero]
  refine ⟨e0, by linarith, ?_⟩
  have two : (∑ x, ∑ y, ∑ z, if triangle A.mask x y z then (1 : ℝ) else 0) = 204 := by
    have rot : (∑ x, ∑ y, ∑ z, if triangle A.mask x y z then (1 : ℝ) else 0) = ∑ y, ∑ z, ∑ x, if triangle A.mask x y z then (1 : ℝ) else 0 := by
      rw [sum_comm]; exact sum_congr rfl fun y _ => sum_comm
    rw [rot, show (204 : ℝ) = 2 * 102 by norm_num, ← e0, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    by_cases ed : A.Edge y z
    · obtain ⟨a, b, ab, h⟩ := card_eq_two.mp (A.two_incident hy h0 cap fac y z ed)
      rw [sum_apex (T := fun x y z => triangle A.mask x y z) ab (fun x => ?_) fun _ => (1 : ℝ), if_pos ed]
      · norm_num
      · have : x ∈ (univ.filter fun k => triangle A.mask y z k) ↔ x = a ∨ x = b := by rw [h]; simp
        rw [← this, mem_filter]
        exact ⟨fun t => ⟨mem_univ _, t.2.1, t.2.2.1, t.1, t.2.2.2.2.1, t.2.2.2.2.2, t.2.2.2.1⟩, fun t => ⟨t.2.2.2.1, t.2.1, t.2.2.1, t.2.2.2.2.2.2, t.2.2.2.2.1, t.2.2.2.2.2.1⟩⟩
    · rw [sum_none (T := fun x y z => triangle A.mask x y z) (fun x h => ed h.2.2.2.2.1) fun _ => (1 : ℝ), if_neg ed, mul_zero]
  have three : ∀ t ∈ A.tiles, fv (fun _ _ _ => 1) t = 3 := fun t ht => by
    obtain ⟨x, y, z, xy, xz, yz, rfl⟩ := card_eq_three.mp (A.tile_card ht)
    rw [fv_three _ (fun _ _ _ => rfl) xy yz xz]; norm_num
  have cnt := sum_fv A fac fun _ _ _ => (1 : ℝ)
  rw [sum_congr rfl three, two, sum_const, nsmul_eq_mul] at cnt
  have : (A.tiles.card : ℝ) = 34 := by linarith
  exact_mod_cast this

theorem kS_st {a b : ℕ} (ha : a < 4) (hb : b < 4) (ab : a ≠ b) (x y : ℕ) (hx : x % 16 % 4 = a) (hx' : x / 16 = b) (hy : y % 16 % 4 = b) (hy' : y / 16 = a) (u : ℝ) (L : List Nd) (s0 : ℕ) (l : Lq) :
    plf L (tf s0 l x) u + plf L (tf s0 l y) u = 0 := by
  have e : kE x = kE y := by unfold kE; rw [hx, hx', hy, hy']; exact eix_symm a ha b hb
  unfold tf
  rw [e]
  have k : kS x ≠ kS y := by
    unfold kS; rw [hx, hx', hy, hy']
    have : ∀ a < 4, ∀ b < 4, a ≠ b → Nat.ble a b ≠ Nat.ble b a := by decide
    exact this a ha b hb ab
  generalize trQ s0 l (kE y) = v
  cases h1 : kS x <;> cases h2 : kS y
  · exact absurd (h1.trans h2.symm) k
  · show plf L (fun a => -v a) u + plf L v u = 0; rw [plf_neg]; ring
  · show plf L v u + plf L (fun a => -v a) u = 0; rw [plf_neg]; ring
  · exact absurd (h1.trans h2.symm) k

/-- the sum over the pairs of the part of the energy in the series -/
theorem ser_low (un : ∀ i, ‖Y i‖ = 1) (l : Lq) : -(19 * ∑ k ∈ range 6, (gk l k : ℝ) / 2 ^ 26) ≤ ∑ i, ∑ j, if i ≠ j then ‖Y i - Y j‖⁻¹ - eL Y l i j else 0 := by
  have h := harmF un (fun _ => 0) (colsF l) (fun _ _ _ => 0) (fun _ _ => rfl)
  have e1 : (∑ i : Label, ∑ k ∈ range 6, (gmF (colsF l k) 0 0 : ℝ) / 2 ^ 26) = 19 * ∑ k ∈ range 6, (gk l k : ℝ) / 2 ^ 26 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl
  simp only [Int.cast_zero, zero_div, zero_mul, sum_const_zero, add_zero] at h
  rw [e1] at h
  refine h.trans (le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_))
  have dist : ‖Y i - Y j‖ = √(2 - 2 * product Y i j) := by
    rw [← show chord Y i j ^ 2 = 2 - 2 * product Y i j from chord_sq un i j]; exact (Real.sqrt_sq (norm_nonneg _)).symm
  split_ifs
  · unfold eL; rw [dist, sub_sub_cancel]; rfl
  · rfl

set_option maxHeartbeats 1000000 in
/-- **The energy of a labelled triangulation.** -/
theorem table_bound (K : Known) (hY : minimizes Y) (len : L.length = 50) (x0 : pt L 0 ≤ 2 * cap% ^ 2 - 1) (x1 : (2 - sep% ^ 2) / 2 ≤ pt L 49) (T0 : TabP s0 l) (hl : ∀ v, lab v < 16) {κ0 : ℝ}
    (out : ∀ u : ℝ, -1 ≤ u → u ≤ conp% → κ0 ≤ (√(2 - 2 * u))⁻¹ - serR l u) {F : Fin 34 → Label × Label × Label} (hF : ∀ d, T.adj (F d).1 (F d).2.1 ∧ T.ap (F d).1 (F d).2.1 = (F d).2.2)
    (cov : ∀ x y, T.adj x y → ∃ d, ({(F d).1, (F d).2.1, (F d).2.2} : Finset Label) = {x, y, T.ap x y}) {q : Fin 34 → ℝ}
    (ty : ∀ d, ∃ a b e : Label, ({a, b, e} : Finset Label) = {(F d).1, (F d).2.1, (F d).2.2} ∧ TyP L U l o (lab a) (lab b) (lab e) (tf s0 l (ky T lab a b e)) (tf s0 l (ky T lab b a e)) (tf s0 l (ky T lab e a b)) (q d)) :
    -(19 * ∑ k ∈ range 6, (gk l k : ℝ) / 2 ^ 26) + 240 * κ0 + ∑ d, (q d - (o + o + o)) - 2 * Real.pi * ∑ v, wL l lab v ≤ 2 * energy Y := by
  classical
  have un := hY.1.2
  have cap : Cap Y cap% := K.h19 Y hY
  have fac := K.h15 Y hY A
  obtain ⟨-, cn, ct⟩ := counts c K.h15 K.h19 hY
  let fs : Fin 34 → Finset Label := fun d => {(F d).1, (F d).2.1, (F d).2.2}
  have tl : ∀ d, fs d ∈ A.tiles := fun d => by
    have := c.tile _ _ (hF d).1
    rwa [(hF d).2] at this
  have im : univ.image fs = A.tiles := by
    refine Subset.antisymm (fun S h => ?_) fun S h => ?_
    · obtain ⟨d, -, rfl⟩ := mem_image.mp h; exact tl d
    · obtain ⟨x, y, z, xy, xz, yz, rfl⟩ := card_eq_three.mp (A.tile_card h)
      rcases c.ap x y z xy yz xz h with e | e
      · obtain ⟨d, hd⟩ := cov x y (tile_adj c h xy)
        exact mem_image.mpr ⟨d, mem_univ _, by rw [← e]; exact hd⟩
      · have h' : ({y, x, z} : Finset Label) ∈ A.tiles := by rwa [insert_comm] at h
        obtain ⟨d, hd⟩ := cov y x (tile_adj c h' xy.symm)
        exact mem_image.mpr ⟨d, mem_univ _, by rw [e] at hd; rw [insert_comm]; exact hd⟩
  have inj : ∀ i j, fs i = fs j → i = j := by
    have : (univ.image fs).card = (univ : Finset (Fin 34)).card := by rw [im, ct, card_univ, Fintype.card_fin]
    have := card_image_iff.mp this
    intro i j e; exact this (mem_coe.mpr (mem_univ i)) (mem_coe.mpr (mem_univ j)) e
  have H := hull_abs K.h15 K.h19 hY A (e := eL Y l) (t := tL A T L U s0 l lab) (w := wL l lab) (f := at_ fs fun d => q d - (o + o + o)) (κ := fun _ _ => κ0)
    (E0 := -(19 * ∑ k ∈ range 6, (gk l k : ℝ) / 2 ^ 26)) (fun y z => by unfold eL; rw [prod_symm Y y z]) ?_ ?_ ?_ ?_ (ser_low c un l)
  · have s1 := at_sum (k := fs) (fun d => q d - (o + o + o)) tl
    have s2 : (∑ y, ∑ z, if y ≠ z ∧ ¬A.Edge y z then κ0 else 0) = 240 * κ0 := by
      rw [← cn, sum_mul]
      refine sum_congr rfl fun y _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun z _ => by split_ifs <;> ring
    rw [s1, s2] at H
    exact H
  · -- symmetry of the transfers
    intro x y z
    unfold tL
    rw [prod_symm Y y z, quo_swap (product Y z y) (product Y x z) (product Y x y)]
    have e : ({y, z, x} : Finset Label) = {z, y, x} := insert_comm ..
    rw [e]
    split_ifs with h
    · obtain ⟨n1, n2, n3⟩ := tile_ne A h
      have := (beh_tile c n1.symm n3.symm n2.symm (e ▸ h)).2
      unfold ky; rw [this]
    · rfl
  · -- the two transfers of an edge
    intro x x' y z xx t1 t2
    obtain ⟨n1, n2, n3⟩ := tile_ne A t1
    obtain ⟨-, m2, m3⟩ := tile_ne A t2
    have b1 := beh_other c n1 n2.symm n3.symm m2.symm m3.symm xx t1 t2
    have b2 := beh_other c n1 m2.symm m3.symm n2.symm n3.symm xx.symm t2 t1
    have c23 := (K.h23 Y hY A y z x x' xx t1 t2).1
    rw [corner_quo un, corner_quo un] at c23
    have mq := mul_nonneg (mu_nonneg L U (product Y y z)) c23
    unfold tL
    rw [if_pos t1, if_pos t2]
    have m4 : ∀ n, n % 4 < 4 := fun n => Nat.mod_lt _ (by norm_num)
    have k1 : ky T lab x y z % 16 % 4 = lab x % 4 := by unfold ky; have := hl x; omega
    have k2 : ky T lab x y z / 16 = lab x' % 4 := by unfold ky; rw [b1]; have := hl x; omega
    have k3 : ky T lab x' y z % 16 % 4 = lab x' % 4 := by unfold ky; have := hl x'; omega
    have k4 : ky T lab x' y z / 16 = lab x % 4 := by unfold ky; rw [b2]; have := hl x'; omega
    have pl : plf L (tf s0 l (ky T lab x y z)) (product Y y z) + plf L (tf s0 l (ky T lab x' y z)) (product Y y z) ≤ 0 := by
      by_cases e : lab x % 4 = lab x' % 4
      · have np : ∀ κ, κ % 16 % 4 = κ / 16 → κ / 16 < 4 → plf L (tf s0 l κ) (product Y y z) ≤ 0 := fun κ h h4 => by
          refine plf_nonpos (fun j hj => ?_) _
          have e6 : kE κ = 6 := by
            unfold kE; rw [h]; have : ∀ a < 4, eix a a = 6 := by decide
            exact this _ h4
          have es : kS κ = true := by unfold kS; rw [h]; exact Nat.ble_eq_true_of_le le_rfl
          unfold tf; rw [e6, es]
          show trQ s0 l 6 j ≤ 0
          unfold trQ
          have := T0.t6 j (by omega)
          have : (2 * dg B (tv l.kn l.tr 0 6) j : ℝ) ≤ 65535 * s0 := by exact_mod_cast this
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
        have a1 := np (ky T lab x y z) (by rw [k1, k2, e]) (by rw [k2]; exact m4 _)
        have a2 := np (ky T lab x' y z) (by rw [k3, k4, e]) (by rw [k4]; exact m4 _)
        linarith
      · exact le_of_eq (kS_st c (m4 _) (m4 _) e _ _ k1 k2 k3 k4 _ L s0 l)
    linarith
  · -- triangles
    intro S hS
    rw [← im] at hS
    obtain ⟨d, -, rfl⟩ := mem_image.mp hS
    obtain ⟨a, b, e, hs, h⟩ := ty d
    have t : ({a, b, e} : Finset Label) ∈ A.tiles := by rw [hs]; exact tl d
    obtain ⟨n1, n2, n3⟩ := tile_ne A t
    refine ⟨a, b, e, hs.symm, (le_of_eq (at_eq inj _ d)).trans (tile_bd c K hY len x0 x1 n1 n2 n3 t h)⟩
  · -- pairs that are no edges
    intro y z yz ed
    have nc : ¬Contact Y y z := fun h => ed (K.h11 Y hY A y z h)
    have : con% < chord Y y z := by by_contra! c; exact nc ⟨yz, c⟩
    have q : chord Y y z ^ 2 = 2 - 2 * product Y y z := chord_sq un y z
    exact out _ (prod_ge un y z) (by nlinarith)
end bound
end N19.Lab
