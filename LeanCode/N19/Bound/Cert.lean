import N19.Local.Near
import N19.Bound.Tight

/-! # The certificates of a tree

A certificate names its balls by numbers. The ball `z0` without weights stands for a number that does not exist; it contains no configuration. -/
noncomputable section
namespace N19.Hull
open Finset CAP.Face CAP.Face.K CaseGeometry N19.Near
open scoped RealInnerProductSpace
attribute [local irreducible] CAP.Face.pk

/-- the ball without weights -/
def z0 : Bq := ⟨0, 0, 0, 0⟩
theorem rd0 (i j : ℕ) : rdM 0 i j = 0 := by unfold rdM dg; split_ifs <;> simp
theorem mt0 : (0 : ℕ) = CAP.Face.mt fun _ _ => 0 := by unfold CAP.Face.mt; exact (CAP.Face.pk_zero _ _).symm
theorem z0_ok : BallP z0 (dB z0) (eB z0) (fB z0) (rB z0) ∧ ∀ (Y : Config) (σ : Equiv.Perm Label), ¬dst (dB z0) (eB z0) (fB z0) Y σ < rB z0 := by
  have D : dB z0 = fun _ _ => 0 := by funext i j; exact rd0 i j
  have E : eB z0 = fun _ _ => 0 := by funext i j; exact rd0 i j
  have F : fB z0 = fun _ _ => 0 := by funext i j; exact rd0 i j
  have R : rB z0 = 0 := by unfold rB; rw [F]; simp [z0]
  rw [R, D, E, F]
  refine ⟨⟨⟨mt0, mt0, mt0, fun _ _ => by norm_num, fun _ _ => by norm_num, fun _ _ => by norm_num, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, fun _ _ => ⟨rfl, rfl, rfl⟩,
    fun _ _ _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ _ _ => ⟨rfl, fun _ => rfl⟩, by simp [show z0.k = 0 from rfl]⟩, fun Y σ => ?_⟩
  unfold dst; simp
theorem pick_cases {Bs : List Bq} {b : Bq} {I : List ℕ} : ∀ x ∈ pickB Bs b I, x ∈ Bs ∨ x = b := by
  induction I with
  | nil => intro x hx; exact absurd hx List.not_mem_nil
  | cons k I ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [List.getD_eq_getElem?_getD]
      rcases lt_or_ge k Bs.length with l | l
      · rw [List.getElem?_eq_getElem l]; exact .inl (List.getElem_mem l)
      · rw [List.getElem?_eq_none l]; exact .inr rfl
    · exact ih x hx

/-- **A certificate that passes its test treats its box**: a configuration of the box has the property `N`, or it lies in the box that remains. -/
theorem cert_red (K : Known) {T : List Nd} {far n' : ℕ} {R : List Row} {hats : List ℕ} {p : ℕ → ℝ} {s0 o1 o2 oc : ℕ} {q : Cq} (P : CqP leg 180960000 far n' T R hats p s0 o1 o2 oc q)
    (Q : CqF q s0 o1 o2 oc) (U2 : U * 2 ^ 51 ≤ q.U2) (p0 : p 0 ≤ -1) (p1 : conp% ≤ p n') {h : Hd} (H : HdP h) {Bs : List Bq} {N : Config → Equiv.Perm Label → Prop}
    (hb : ∀ b ∈ Bs, BallP b (dB b) (eB b) (fB b) (rB b) ∧ ∀ (Y : Config) (σ : Equiv.Perm Label), dst (dB b) (eB b) (fB b) Y σ < rB b → N Y σ) {x : Ce} (t : ceK q (hqOf h) Bs z0 x = true) :
    Red T h N (bxC x).1 (bxC x).2.1 (bxC x).2.2.1 (bxC x).2.2.2 := by
  have g : ∀ b ∈ pickB Bs z0 x.bs, BallP b (dB b) (eB b) (fB b) (rB b) ∧ ∀ (Y : Config) (σ : Equiv.Perm Label), dst (dB b) (eB b) (fB b) Y σ < rB b → N Y σ := fun b m => by
    rcases pick_cases b m with m | rfl
    · exact hb b m
    · exact ⟨z0_ok.1, fun Y σ l => (z0_ok.2 Y σ l).elim⟩
  obtain ⟨lo, hi, bs, n, l⟩ := x
  cases n with
  | none => exact fun Y hY A σ hσ b => .inl (leaf K P Q U2 p0 p1 H (fun b m => (g b m).1) (fun b m => (g b m).2) t Y hY A σ hσ b)
  | some n => exact tight K P Q U2 p0 p1 H (fun b m => (g b m).1) (fun b m => (g b m).2) t
end N19.Hull
