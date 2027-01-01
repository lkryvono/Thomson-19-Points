import N19.Bound.Cert
import N19.Table.Left
import CAP.Face.SmallKernel

/-! # A small tree in one test -/
noncomputable section
namespace N19.Hull
open Finset CAP.Face CAP.Face.K CaseGeometry N19.Lab

theorem allC_iff {α : Type} {p : α → Bool} : ∀ {l : List α}, allC p l = true ↔ ∀ a ∈ l, p a = true := by
  intro l
  induction l with
  | nil => exact ⟨fun _ a h => absurd h List.not_mem_nil, fun _ => rfl⟩
  | cons a l ih =>
    have e : allC p (a :: l) = (p a && allC p l) := rfl
    rw [e, Bool.and_eq_true, ih, List.forall_mem_cons]
theorem mapC_eq {α β : Type} (f : α → β) (l : List α) : mapC f l = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => show f a :: mapC f l = _; rw [ih]; rfl

/-- **A small tree that passes its test excludes its triangulation.** -/
theorem small_excl (K : Known) {T : List Nd} {far n' : ℕ} {R : List Row} {hats : List ℕ} {p : ℕ → ℝ} {s0 o1 o2 oc : ℕ} {q : Cq} (P : CqP leg 180960000 far n' T R hats p s0 o1 o2 oc q)
    (Q : CqF q s0 o1 o2 oc) (U2 : U * 2 ^ 51 ≤ q.U2) (p0 : p 0 ≤ -1) (p1 : conp% ≤ p n') (len : T.length = 50) (x0 : pt T 0 ≤ 2 * cap% ^ 2 - 1) (x1 : (2 - sep% ^ 2) / 2 ≤ pt T 49)
    {hi : ℕ} (hhi : allN 51 (fun e => Nat.beq (l8 hi e) 50) = true) {h : Hd} {A : List (List ℕ × List ℕ)} {t : Tr} {xs : List Ce} (k : smallK q z0 hi h A t xs = true) (N : Config → Prop) :
    endsOK h ∧ Treat N h := by
  unfold smallK at k
  rw [band_iff, band_iff, band_iff] at k
  obtain ⟨k1, k2, k3, k4⟩ := k
  have H := hullK_sound k1
  have k2 := allC_iff.mp k2
  have k4 := allC_iff.mp k4
  rw [mapC_eq, mapC_eq] at k3
  let F : Config → Equiv.Perm Label → Prop := fun _ _ => False
  have au : AutsP h F (A.map Prod.snd) := fun g hg => by
    rw [List.length_map] at hg
    obtain ⟨a, e, -⟩ := autK_sound H (k2 A[g] (List.getElem_mem hg))
    refine ⟨a, ?_, fun _ _ w => w⟩
    rw [e, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hg]; rfl
  have red : ∀ b ∈ xs.map bxC, Red T h F b.1 b.2.1 b.2.2.1 b.2.2.2 := fun b hb => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
    exact cert_red K P Q U2 p0 p1 H (fun b hb => absurd hb List.not_mem_nil) (k4 x hx)
  have s := (trK_sound au k3 (fun b hb => absurd hb List.not_mem_nil) red).1
  exact ⟨ends_of H, fun Y hY A σ hσ => (closed_of K len x0 x1 H hhi s Y hY A σ hσ).elim⟩
end N19.Hull
