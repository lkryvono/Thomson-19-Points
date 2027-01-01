module

public import CAP.Face.CubeFace

/-! # The inequality of a face in real numbers -/

@[expose] public noncomputable section
namespace CAP.Face
open Real K

local notation "B" => (4294967296 : ℕ)
attribute [local irreducible] pk

/-- `∑ ν_h hat_h (a)`, unit `2^-20` -/
def du (a : ℕ) : List ℕ → List ℕ → ℕ
  | n :: ns, h :: hs => n * ln h a + du a ns hs
  | _, _ => 0
/-- the sums of the quotients with the hats, against the quotients `x, y, z` at the nodes `a, b, c` -/
def HatsAt (t a b c x y z : ℕ) : List ℕ → List ℕ → Prop
  | h :: hs, q :: qs => dg B q t * 16384 ≤ ln h a * x + (ln h b * y + ln h c * z) ∧ HatsAt t a b c x y z hs qs
  | [], [] => True
  | _, _ => False
theorem hats_sum {t a b c x y z : ℕ} : ∀ {hs qs ns : List ℕ}, HatsAt t a b c x y z hs qs →
    dl t ns qs * 16384 ≤ du a ns hs * x + (du b ns hs * y + du c ns hs * z) := by
  intro hs
  induction hs with
  | nil =>
    intro qs ns h
    cases qs with
    | nil => cases ns <;> simp [dl]
    | cons q qs => exact absurd h id
  | cons h hs ih =>
    intro qs ns H
    cases qs with
    | nil => exact absurd H id
    | cons q qs =>
      cases ns with
      | nil => simp [dl]
      | cons n ns =>
        obtain ⟨h1, h2⟩ := H
        have h1 := Nat.mul_le_mul_left n h1
        have h2 := ih (ns := ns) h2
        simp only [dl, du]
        nlinarith

/-- **All facts about the tables.** `tb`: the slabs, `V, A, Q`: tables of the angles, their sums and the quotients. -/
structure CubeP (Kc n X E S T far : ℕ) (L : List Nd) (tb : List Tb) (D V A Q R hats : List ℕ) : Prop where
  ax : AxP Kc n X E S T L
  ang : AngP n X E S T D V A
  quo : QuoP n X E S T Q R
  cr : ∀ i j k, i + 1 < n → j + 1 < n → k + 1 < n → lv S T (i + 1) (j + 1) (k + 1) = true → ∃ e d, credOK (iv L i) (iv L j) (iv L k) e d = true
  far0 : 0 < far
  far1 : ∀ a < n, ln X a + far ≤ 16384
  n60 : n ≤ 50
  len : tb.length = n
  ok : ∀ t ∈ tb, TbP t hats.length
  ea : ∀ a b c, a < n → b < n → c < n → dg B (tb.getD a tb0).a (52 * b + c) = en A a b c
  e1 : ∀ a b c, a < n → b < n → c < n → dg B (tb.getD a tb0).v1 (52 * b + c) = en V a b c
  e2 : ∀ a b c, a < n → b < n → c < n → dg B (tb.getD a tb0).v2 (52 * b + c) = en V b a c
  e3 : ∀ a b c, a < n → b < n → c < n → dg B (tb.getD a tb0).v3 (52 * b + c) = en V c a b
  ed : ∀ a b c, a < n → b < n → c < n → used S T a b c = true → dg B (tb.getD a tb0).d (52 * b + c) = 0
  eq : ∀ a b c, a < n → b < n → c < n → used S T a b c = true →
    HatsAt (52 * b + c) a b c (en Q a b c) (en Q b a c) (en Q c a b) hats (tb.getD a tb0).q

/-- the node values of the multiplier, unit `2^-30` -/
def uL (n : ℕ) (nu hats : List ℕ) : List ℕ := (List.range n).map fun a => 1024 * du a nu hats
theorem uL_get {n : ℕ} {nu hats : List ℕ} {a : ℕ} (h : a < n) : (uL n nu hats).getD a 0 = 1024 * du a nu hats := by
  unfold uL; simp [List.getD_eq_getElem?_getD, h]

/-- `4 μ - μ quo` -/
def qp (L : List Nd) (U : List ℕ) (x y z : ℝ) : ℝ := 4 * mu L U x - mu L U x * quo x y z

section
variable {Kc n X E S T far : ℕ} {L : List Nd} {tb : List Tb} {D V A Q R hats : List ℕ} (C : CubeP Kc n X E S T far L tb D V A Q R hats)
include C

theorem quo_part {U : List ℕ} {i j k : ℕ} (hi : i + 1 < n) (hj : j + 1 < n) (hk : k + 1 < n) (h : lv S T (i + 1) (j + 1) (k + 1) = true) :
    Tri L L L i j k (qp L U) (fun a b c => (U.getD a 0 : ℝ) / 2 ^ 30 * ((en Q a b c : ℕ) / 2 ^ 20)) (quoC L U far i) 0 0 := by
  have l := C.ax.len
  have fp : (0 : ℝ) < far := by exact_mod_cast C.far0
  have rho : ∀ a, a < n → (far : ℝ) / 8192 ≤ 2 - 2 * pt L a := fun a ha => by
    have := C.far1 a ha
    have : ((ln X a : ℕ) : ℝ) + far ≤ 16384 := by exact_mod_cast this
    unfold pt; rw [C.ax.x a ha]; linarith
  have q := quo_cell C.ax C.quo hi hj hk h (m := fun a => (U.getD a 0 : ℝ) / 2 ^ 30) (fun a => by positivity) (ρ := far / 8192)
    (d := ((Nat.sub (U.getD i 0) (U.getD (i+1) 0) : ℕ) : ℝ) / 2 ^ 30) (by positivity) (rho _ hj) (rho _ hk) (by positivity) (by
      have := sub_ge (U.getD i 0) (U.getD (i+1) 0)
      rw [← sub_div]; exact div_le_div_of_nonneg_right this (by positivity))
  have o := One.pl_mul C.ax.ax (fun a => (U.getD a 0 : ℝ) / 2 ^ 30) 4 0 (i := i) (by omega)
  have w := q.add (Tri.fst (L2 := L) (L3 := L) (j := j) (k := k) o)
  intro x hx y hy z hz
  have := w x hx y hy z hz
  have e : (fun a b c => (U.getD a 0 : ℝ) / 2 ^ 30 * (((en Q a b c : ℕ) - 4194304) / 2 ^ 20) + (U.getD a 0 : ℝ) / 2 ^ 30 * (4 + 0 * pt L a)) =
      fun a b c => (U.getD a 0 : ℝ) / 2 ^ 30 * ((en Q a b c : ℕ) / 2 ^ 20) := by
    funext a b c; ring
  rw [e] at this
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
  · unfold quoC; ring
  · unfold qp mu; ring

/-- **The inequality of a face.** The vectors `X1, X2, X3` are tables of functions of the three sides. -/
theorem cube_face {LL : Lay} {H4 : ℕ} (P : LayP LL H4) {m : ℕ} {nu : List ℕ} (hnu : nu.length = hats.length) {l : List Sl} (hl : l.length = tb.length)
    (Sl : ∀ a < l.length, SlP (l.getD a ⟨0, 0, 0, 0⟩) (bv m nu (tb.getD a tb0)) (dg B (tb.getD a tb0).v1) (dg B (tb.getD a tb0).v2) (dg B (tb.getD a tb0).v3))
    {d1 d2 d3 X1 X2 X3 K a0 a1 b0 b1 c0 c1 : ℕ} (h : faceT LL H4 l d1 d2 d3 X1 X2 X3 K a0 a1 b0 b1 c0 c1 = true)
    {f1 f2 f3 : ℝ → ℝ} {o1 o2 o3 : ℝ} {i j k : ℕ} (ha : a0 ≤ i ∧ i + 1 < a1) (hb : b0 ≤ j ∧ j + 1 < b1) (hc : c0 ≤ k ∧ k + 1 < c1)
    (hn : a1 ≤ n ∧ b1 ≤ n ∧ c1 ≤ n) (hv : lv S T (i + 1) (j + 1) (k + 1) = true)
    (S1 : SideP L i f1 (fun a => (dg B X1 a : ℝ) / 2 ^ 26 - o1) (m / 2 ^ 10) (quoC L (uL n nu hats) far i))
    (S2 : SideP L j f2 (fun a => (dg B X2 a : ℝ) / 2 ^ 26 - o2) (m / 2 ^ 10) (quoC L (uL n nu hats) far j))
    (S3 : SideP L k f3 (fun a => (dg B X3 a : ℝ) / 2 ^ 26 - o3) (m / 2 ^ 10) (quoC L (uL n nu hats) far k))
    {x y z : ℝ} (hx : x ∈ Set.Icc (pt L i) (pt L (i+1))) (hy : y ∈ Set.Icc (pt L j) (pt L (j+1))) (hz : z ∈ Set.Icc (pt L k) (pt L (k+1))) :
    (2147483648 - K : ℝ) / 2 ^ 26 - (o1 + o2 + o3) ≤ f1 x + f2 y + f3 z +
      (qp L (uL n nu hats) x y z + qp L (uL n nu hats) y x z + qp L (uL n nu hats) z x y) +
      ((m / 2 ^ 10 + d1 / 2 ^ 10) * angle x y z + (m / 2 ^ 10 + d2 / 2 ^ 10) * angle y x z + (m / 2 ^ 10 + d3 / 2 ^ 10) * angle z x y) := by
  have len := C.ax.len
  have n60 := C.n60
  have G := angGrid C.ax C.ang C.cr
  have q1 := quo_part C (U := uL n nu hats) (i := i) (j := j) (k := k) (by omega) (by omega) (by omega) hv
  have q2 := (quo_part C (U := uL n nu hats) (i := j) (j := i) (k := k) (by omega) (by omega) (by omega) (by rwa [lv_swap12])).swap
  have q3 := (quo_part C (U := uL n nu hats) (i := k) (j := i) (k := j) (by omega) (by omega) (by omega) (by rwa [lv_swap12, lv_swap23])).rot
  have HP := (q1.add q2).add q3
  simp only [zero_add, add_zero] at HP
  refine face_cell G (by positivity) (by positivity) (by positivity) (by positivity) le_rfl (by omega) (by omega) (by omega) hv S1 S2 S3 HP
    (fun a b c ha' hb' hc' => ?_) hx hy hz
  have an : a < n := by omega
  have bn : b < n := by omega
  have cn : c < n := by omega
  have t := face_test P Sl h a b c (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have u : used S T a b c = true := used_iff.mpr ⟨i + 1, j + 1, k + 1, by omega, by omega, by omega, hv⟩
  have hd := C.ed a b c an bn cn u
  have hh := hats_sum (ns := nu) (C.eq a b c an bn cn u)
  unfold bv at t
  rw [C.ea a b c an bn cn, C.e1 a b c an bn cn, C.e2 a b c an bn cn, C.e3 a b c an bn cn, hd] at t
  have t := (Nat.cast_le (α := ℝ)).mpr t
  have hh := (Nat.cast_le (α := ℝ)).mpr hh
  beta_reduce
  rw [uL_get an, uL_get bn, uL_get cn]
  unfold vv
  push_cast at t hh ⊢
  linarith
end
end CAP.Face
