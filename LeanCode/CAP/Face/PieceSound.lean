module

public import CAP.Face.EdgeSound
public import CAP.Face.Outer
public import CAP.Face.CubeLive

/-! # The faces and the outer pairs of a certificate -/

@[expose] public noncomputable section
namespace CAP.Face
open Real K

local notation "B" => (4294967296 : ℕ)
attribute [local irreducible] pk

theorem band_iff {a b : Bool} : (Bool.and a b) = true ↔ a = true ∧ b = true := Bool.and_eq_true_iff

/-- **The pairs that are no edges.** -/
theorem outers_sound {φ : ℕ → ℝ → ℝ} {n N : ℕ} {p : ℕ → ℝ} {T : List Lg} {V Q : ℕ → List ℕ} {iv ic l l' : ℕ → ℕ} {c : Ou}
    (P : OuP φ n N p T V Q iv ic l l' c) (hn : 0 < n) {R : List (List (ℕ × ℕ))} : ∀ {q : List (ℕ × ℕ × ℕ)} {s : ℕ} {f : ℕ → Bool},
    outersK c T R q s f = true → f (s + (q.map fun x => x.2.2).sum) = true ∧ ∀ x ∈ q, ∀ t : ℝ, p 0 ≤ t → t ≤ p n →
      (x.2.2 : ℝ) / 2 ^ 50 ≤ (√(2 - 2 * t))⁻¹ - ser φ (hp T R x.1 x.2.1) t := by
  intro q
  induction q with
  | nil => intro s f h; exact ⟨by simpa [outersK] using h, fun x hx => by simp at hx⟩
  | cons x q ih =>
    intro s f h
    have h : (Bool.and (outerK c T (psK (rowAt R x.1) x.2.1) (qsK (rowAt R x.1) (rowAt R x.2.1)) x.2.2) (frc (s + x.2.2) fun s' => outersK c T R q s' f)) = true := h
    rw [band_iff, frc_eq] at h
    obtain ⟨i1, i2⟩ := ih h.2
    refine ⟨by simpa [add_assoc] using i1, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact fun t h0 h1 => outer_sound P hn h.1 h0 h1
    · exact i2 y hy

/-- the transfer of a face -/
def st (s : Bool) (t : ℕ → ℝ) : ℕ → ℝ := fun a => cond s (t a) (-t a)
/-- `x` lies in a cell between the nodes `lo` and `hi - 1` -/
def InR (L : List Nd) (lo hi : ℕ) (x : ℝ) : Prop := ∃ i, lo ≤ i ∧ i + 1 < hi ∧ x ∈ Set.Icc (pt L i) (pt L (i + 1))

/-- What a certificate says about a face. `tr e`: transfer of the edge `e`, `He e`: its series, `o`: offset. -/
def FaceP (φ : ℕ → ℝ → ℝ) (L : List Nd) (U : List ℕ) (κ : ℝ) (m d : ℕ) (o : ℝ) (He : ℕ → List ℕ) (tr : ℕ → ℕ → ℝ) (E : List Ed) (a : Fa) : Prop :=
  ∀ x y z : ℝ, InR L (edAt E a.e1).lo (edAt E a.e1).hi x → InR L (edAt E a.e2).lo (edAt E a.e2).hi y → InR L (edAt E a.e3).lo (edAt E a.e3).hi z →
    x < 1 → y < 1 → z < 1 → Circ κ (2 - 2 * x) ((2 - 2 * y) + (2 - 2 * z)) → Circ κ (2 - 2 * y) ((2 - 2 * x) + (2 - 2 * z)) →
    Circ κ (2 - 2 * z) ((2 - 2 * x) + (2 - 2 * y)) →
    (a.k : ℝ) / 2 ^ 26 - (o + o + o) ≤ (side φ L (He a.e1) U x + plf L (st a.s1 (tr a.e1)) x) + (side φ L (He a.e2) U y + plf L (st a.s2 (tr a.e2)) y) +
      (side φ L (He a.e3) U z + plf L (st a.s3 (tr a.e3)) z) + (qp L U x y z + qp L U y x z + qp L U z x y) +
      ((m / 2 ^ 10 + ln d a.x1 / 2 ^ 10) * angle x y z + (m / 2 ^ 10 + ln d a.x2 / 2 ^ 10) * angle y x z + (m / 2 ^ 10 + ln d a.x3 / 2 ^ 10) * angle z x y)

theorem faces_sound {φ : ℕ → ℝ → ℝ} {Kc n X Ec S T far : ℕ} {L : List Nd} {tb : List Tb} {D V A Q R hats : List ℕ} (C : CubeP Kc n X Ec S T far L tb D V A Q R hats)
    (hn : n = 50) {LL : Lay} {H4 : ℕ} (P : LayP LL H4) {m d : ℕ} {nu : List ℕ} (hnu : nu.length = hats.length) {l : List Sl} (hl : l.length = tb.length)
    (Slp : ∀ a < l.length, SlP (l.getD a ⟨0, 0, 0, 0⟩) (bv m nu (tb.getD a tb0)) (dg B (tb.getD a tb0).v1) (dg B (tb.getD a tb0).v2) (dg B (tb.getD a tb0).v3))
    {E : List Ed} {XL : List (ℕ × ℕ)} {o : ℝ} {He : ℕ → List ℕ} {tr : ℕ → ℕ → ℝ}
    (hE : ∀ e < E.length, ∀ i, i + 1 < L.length →
      SideP L i (fun u => side φ L (He e) (uL n nu hats) u + plf L (tr e) u) (fun a => (dg B (XL.getD e (0, 0)).1 a : ℝ) / 2 ^ 26 - o) (m / 2 ^ 10) (quoC L (uL n nu hats) far i) ∧
      SideP L i (fun u => side φ L (He e) (uL n nu hats) u + plf L (fun a => -tr e a) u) (fun a => (dg B (XL.getD e (0, 0)).2 a : ℝ) / 2 ^ 26 - o) (m / 2 ^ 10) (quoC L (uL n nu hats) far i)) :
    ∀ {F : List Fa} {s : ℕ} {f : ℕ → Bool}, facesK LL H4 l d XL E F s f = true → f (s + (F.map fun a => a.k).sum) = true ∧
      ∀ a ∈ F, (isE E a.e1 a.x2 a.x3 = true ∧ isE E a.e2 a.x1 a.x3 = true ∧ isE E a.e3 a.x1 a.x2 = true) ∧
        FaceP φ L (uL n nu hats) ((Kc : ℝ) / 100000000) m d o He tr E a := by
  -- an edge that is used exists: its range is not empty
  have ex : ∀ {e : ℕ}, (edAt E e).lo < (edAt E e).hi → e < E.length := fun {e} h => by
    by_contra c
    have : edAt E e = ⟨0, 0, 0, 0, 0, 0⟩ := by unfold edAt; simp [List.getD_eq_getElem?_getD, Nat.not_lt.mp c]
    rw [this] at h; exact absurd h (lt_irrefl _)
  have sd : ∀ (e : ℕ) (s : Bool) (i : ℕ), e < E.length → i + 1 < L.length →
      SideP L i (fun u => side φ L (He e) (uL n nu hats) u + plf L (st s (tr e)) u) (fun a => (dg B (pick XL e s) a : ℝ) / 2 ^ 26 - o) (m / 2 ^ 10) (quoC L (uL n nu hats) far i) := by
    intro e s i he hi
    cases s
    · exact (hE e he i hi).2
    · exact (hE e he i hi).1
  intro F
  induction F with
  | nil => intro s f h; exact ⟨by simpa [facesK] using h, fun x hx => by simp at hx⟩
  | cons a F ih =>
    intro s f h
    have h : (Bool.and (Bool.and (isE E a.e1 a.x2 a.x3) (Bool.and (isE E a.e2 a.x1 a.x3) (Bool.and (isE E a.e3 a.x1 a.x2) (Nat.ble a.k 2147483648))))
      (Bool.and (faceT LL H4 l (ln d a.x1) (ln d a.x2) (ln d a.x3) (pick XL a.e1 a.s1) (pick XL a.e2 a.s2) (pick XL a.e3 a.s3) (2147483648 - a.k)
        (edAt E a.e1).lo (edAt E a.e1).hi (edAt E a.e2).lo (edAt E a.e2).hi (edAt E a.e3).lo (edAt E a.e3).hi)
        (frc (s + a.k) fun s' => facesK LL H4 l d XL E F s' f))) = true := h
    rw [band_iff, band_iff, band_iff, band_iff, band_iff, frc_eq] at h
    obtain ⟨⟨g1, g2, g3, gk⟩, ft, h⟩ := h
    obtain ⟨i1, i2⟩ := ih h
    refine ⟨by simpa [add_assoc] using i1, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    swap
    · exact i2 y hy
    refine ⟨⟨g1, g2, g3⟩, fun x' y' z' hx hy hz x1 y1 z1 c1 c2 c3 => ?_⟩
    obtain ⟨i, i0, ih1, ix⟩ := hx
    obtain ⟨j, j0, jh1, jy⟩ := hy
    obtain ⟨k, k0, kh1, kz⟩ := hz
    -- the ranges are within the axis
    have rg := ft
    unfold faceT at rg
    simp only [band_iff] at rg
    obtain ⟨-, ⟨r1, r2, r3, r4, r5, r6⟩, -⟩ := rg
    have r1 : (edAt E y.e1).lo < (edAt E y.e1).hi := Nat.le_of_ble_eq_true r1
    have r2 := Nat.le_of_ble_eq_true r2
    have r3 : (edAt E y.e2).lo < (edAt E y.e2).hi := Nat.le_of_ble_eq_true r3
    have r4 := Nat.le_of_ble_eq_true r4
    have r5 : (edAt E y.e3).lo < (edAt E y.e3).hi := Nat.le_of_ble_eq_true r5
    have r6 := Nat.le_of_ble_eq_true r6
    have len := C.ax.len
    have lv := C.ax.live (i := i) (j := j) (k := k) (by omega) (by omega) (by omega) ix jy kz x1 y1 z1 c1 c2 c3
    have r := cube_face C P hnu hl Slp ft (i := i) (j := j) (k := k) ⟨i0, ih1⟩ ⟨j0, jh1⟩ ⟨k0, kh1⟩ (by omega) lv
      (sd y.e1 y.s1 i (ex r1) (by omega)) (sd y.e2 y.s2 j (ex r3) (by omega)) (sd y.e3 y.s3 k (ex r5) (by omega)) ix jy kz
    have kk : ((2147483648 - y.k : ℕ) : ℝ) = 2147483648 - y.k := by rw [Nat.cast_sub (Nat.le_of_ble_eq_true gk)]; norm_num
    rw [kk] at r
    refine le_trans (le_of_eq ?_) r
    ring
end CAP.Face
