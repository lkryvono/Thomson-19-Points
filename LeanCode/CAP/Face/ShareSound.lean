module

public import CAP.Face.PieceKernel
public import CAP.Face.CubeReal
public import CAP.Face.SideMain
public import CAP.Face.Harm

/-! # The vectors that all sides share: soundness of their test -/

@[expose] public noncomputable section
namespace CAP.Face
open Real K

local notation "W" => (18446744073709551616 : ℕ)
attribute [local irreducible] pk

theorem nlK_eq (a : ℕ) : nlK a = nl a := rfl

/-- the rows in lanes against the list of the rows; the hats of the multiplier, unit `2^-20` -/
structure RtP (n : ℕ) (R : List Row) (hats : List ℕ) (t : Rt) (HU : List ℕ) : Prop where
  I : ∀ a < n, lw t.I a = (R.getD a r0).I
  C : ∀ a < n, lw t.C a = (R.getD a r0).C
  e : ∀ a < n, lw t.e a = (R.getD a r0).e
  x : ∀ a < n, lw t.x a = (R.getD a r0).x
  len : HU.length = hats.length
  lt : ∀ q ∈ HU, q < W ^ 50
  U : ∀ h < hats.length, ∀ a < n, dg W (HU.getD h 0) a = 1024 * ln (hats.getD h 0) a
  small : ∀ h < hats.length, ∀ a < 50, dg W (HU.getD h 0) a ≤ 1048576

/-- the combination of the hats in a lane -/
def dw (t : ℕ) : List ℕ → List ℕ → ℕ
  | n :: ns, q :: qs => n * dg W q t + dw t ns qs
  | _, _ => 0
theorem dw_pk : ∀ {ns qs : List ℕ}, (∀ q ∈ qs, q < W ^ 50) → dn ns qs = pk W 50 fun t => dw t ns qs := by
  intro ns
  induction ns with
  | nil => intro qs _; simp only [dn, dw, pk_zero]
  | cons n ns ih =>
    intro qs h
    cases qs with
    | nil => simp only [dn, dw, pk_zero]
    | cons q qs =>
      simp only [dn, dw]
      rw [ih fun x hx => h x (by simp [hx]), ← pk_add, ← pk_mul, pk_dg (h q (by simp))]
theorem dw_du {a : ℕ} : ∀ {ns hs qs : List ℕ}, qs.length = hs.length → (∀ h < hs.length, dg W (qs.getD h 0) a = 1024 * ln (hs.getD h 0) a) →
    dw a ns qs = 1024 * du a ns hs := by
  intro ns
  induction ns with
  | nil => intro hs qs _ _; simp [dw, du]
  | cons n ns ih =>
    intro hs qs l h
    cases hs with
    | nil => cases qs with
      | nil => simp [dw, du]
      | cons q qs => simp at l
    | cons k hs => cases qs with
      | nil => simp at l
      | cons q qs =>
        have h0 := h 0 (by simp)
        simp only [List.getD_cons_zero] at h0
        simp only [dw, du]
        rw [h0, ih (by simpa using l) fun x hx => by simpa using h (x + 1) (by simpa using hx)]
        ring
theorem dw_le {a : ℕ} : ∀ {ns qs : List ℕ}, (∀ h < qs.length, dg W (qs.getD h 0) a ≤ 1048576) → dw a ns qs ≤ ns.sum * 1048576 := by
  intro ns
  induction ns with
  | nil => intro qs _; simp [dw]
  | cons n ns ih =>
    intro qs h
    cases qs with
    | nil => simp [dw]
    | cons q qs =>
      have h0 := h 0 (by simp)
      simp only [List.getD_cons_zero] at h0
      have := ih (qs := qs) fun x hx => by simpa using h (x + 1) (by simpa using hx)
      have m := Nat.mul_le_mul_left n h0
      simp only [dw, List.sum_cons]; rw [add_mul]; omega

theorem shT_sound {n far m off : ℕ} {R : List Row} {hats nu HU : List ℕ} {t : Rt} (P : RtP n R hats t HU) (hn : n ≤ 50) (hs : nu.sum ≤ 1024) {sh : Sh}
    (b0 : sh.bas < W ^ 50) (l0 : sh.lc < W ^ 50) (h : shT n far m off t sh (dotN nu HU 0) = true) :
    ShP n far m off R (uL n nu hats) sh (losN off sh t (dotN nu HU 0)) (losI far sh t (dotN nu HU 0)) := by
  have Uv : ∀ a < n, lw (dotN nu HU 0) a = (uL n nu hats).getD a 0 := fun a ha => by
    rw [uL_get ha, lw_eq, dotN_eq, zero_add, dw_pk P.lt, dg_pk (fun j hj => ?_) (by omega), dw_du P.len fun h hh => P.U h hh a ha]
    have := dw_le (ns := nu) (qs := HU) fun h hh => P.small h (by rwa [← P.len]) j hj
    have := Nat.mul_le_mul_right 1048576 hs
    omega
  unfold shT at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h1 := allN_iff.mp h1
  have h2 := allN_iff.mp h2
  have h3 := allN_iff.mp h3
  simp only [Bool.and_eq_true] at h1
  have one : ∀ i, i + 1 < n → 1024 * m * lw t.e i ≤ losI far sh t (dotN nu HU 0) i ∧ losI far sh t (dotN nu HU 0) i ≤ losN off sh t (dotN nu HU 0) i ∧
      losI far sh t (dotN nu HU 0) i ≤ losN off sh t (dotN nu HU 0) (i + 1) := fun i hi => by
    have := h3 i (by show i < n - 1; omega)
    rw [frc_eq, Bool.and_eq_true, Bool.and_eq_true] at this
    exact ⟨Nat.le_of_ble_eq_true this.1, Nat.le_of_ble_eq_true this.2.1, Nat.le_of_ble_eq_true this.2.2⟩
  refine ⟨b0, l0, fun a ha => ?_, fun a ha => ?_, fun i hi => ?_, fun a ha => ?_, fun i hi => ?_, fun i hi => (one i hi).2⟩
  · have g : lw sh.bas (nlK a) + lw (dotN nu HU 0) a * 4194304 ≤ lw t.I a + off := Nat.le_of_ble_eq_true (h2 a ha)
    rw [← Uv a ha, ← P.I a ha, ← lw_eq, ← nlK_eq]
    have e : losN off sh t (dotN nu HU 0) a = lw t.I a + off - (lw sh.bas (nlK a) + lw (dotN nu HU 0) a * 4194304) := rfl
    rw [e]
    generalize lw (dotN nu HU 0) a * 4194304 = u at *
    generalize lw sh.bas (nlK a) = b at *
    generalize lw t.I a = v at *
    omega
  · rw [← lw_eq]; exact Nat.le_of_ble_eq_true (h1 a ha).1
  · rw [← Uv i (by omega), ← Uv (i + 1) hi, ← P.C i (by omega), ← P.x (i + 1) hi, ← P.x i (by omega), ← lw_eq, ← nlK_eq]
    have e : losI far sh t (dotN nu HU 0) i = lw t.C i + (Nat.div ((Nat.sub (lw (dotN nu HU 0) i) (lw (dotN nu HU 0) (i + 1)) *
      Nat.sub (lw t.x (i + 1)) (lw t.x i)) * 262144) far + 1) + lw sh.lc (nlK i) - 9223372036854775808 := rfl
    rw [e]
    generalize Nat.div _ far = q at *
    generalize lw sh.lc (nlK i) = b at *
    generalize lw t.C i = v at *
    omega
  · rw [← lw_eq]; exact ⟨Nat.le_of_ble_eq_true (h1 a ha).2.1, Nat.le_of_ble_eq_true (h1 a ha).2.2⟩
  · rw [← P.e i (by omega)]; exact (one i hi).1
end CAP.Face
