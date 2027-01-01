import N19.Bound.Small
import CAP.Face.HalfTree
import N19.Bound.SecondTight

/-! # Certificates and small trees with the test of the second order -/
noncomputable section
namespace N19.Hull
open Finset CAP.Face CAP.Face.K CaseGeometry N19.Near N19.Lab
open scoped RealInnerProductSpace
local notation "B" => (4294967296 : ℕ)
attribute [local irreducible] CAP.Face.pk

variable {T : List Nd}
/-- **A leaf certificate that passes the test of the second order closes its box.** `N` holds in every ball of the certificate. -/
theorem leafQ (K : Known) {far n' : ℕ} {R : List Row} {hats : List ℕ} {p : ℕ → ℝ} {s0 o1 o2 oc : ℕ} {q : Cq} (P : CqP leg 180960000 far n' T R hats p s0 o1 o2 oc q)
    {kk : Hk} (Hk : HkP kk) (ee : ∀ i, i + 1 < T.length → dg B q.sc.E i = (iv T i).e)
    (Q : CqF q s0 o1 o2 oc) (U2 : U * 2 ^ 51 ≤ q.U2) (p0 : p 0 ≤ -1) (p1 : conp% ≤ p n') {h : Hd} (H : HdP h) {lo hi : ℕ} {l : Lq} {Bs : List Bq} {D E F : Bq → ℕ → ℕ → ℕ} {ρ : Bq → ℝ}
    (hb : ∀ b ∈ Bs, BallP b (D b) (E b) (F b) (ρ b)) {N : Config → Equiv.Perm Label → Prop}
    (hN : ∀ b ∈ Bs, ∀ Y σ, dst (D b) (E b) (F b) Y σ < ρ b → N Y σ) (t : leafH q kk (hqOf h) Bs lo hi l = true) : Shut T h N lo hi :=
  let ⟨_, _, _, C, _⟩ := leafH_sound P Hk ee (ends_ok H).1 (ends_ok H).2 H.lE H.lF (fun f hf => (H.F f hf).2.1) (fun x hx => (hb x.2 (List.of_mem_zip (a := x.1) (b := x.2) hx).2).P) t
  cert_shut K P Q U2 p0 p1 H hb hN C

/-- **A certificate that passes its test treats its box.** -/
theorem cert_redH (K : Known) {T : List Nd} {far n' : ℕ} {R : List Row} {hats : List ℕ} {p : ℕ → ℝ} {s0 o1 o2 oc : ℕ} {q : Cq} (P : CqP leg 180960000 far n' T R hats p s0 o1 o2 oc q)
    {kk : Hk} (Hk : HkP kk) (ee : ∀ i, i + 1 < T.length → dg B q.sc.E i = (iv T i).e)
    (Q : CqF q s0 o1 o2 oc) (U2 : U * 2 ^ 51 ≤ q.U2) (p0 : p 0 ≤ -1) (p1 : conp% ≤ p n') {h : Hd} (H : HdP h) {Bs : List Bq} {N : Config → Equiv.Perm Label → Prop}
    (hb : ∀ b ∈ Bs, BallP b (dB b) (eB b) (fB b) (rB b) ∧ ∀ (Y : Config) (σ : Equiv.Perm Label), dst (dB b) (eB b) (fB b) Y σ < rB b → N Y σ) {x : Ce} (t : ceH q kk (hqOf h) Bs z0 x = true) :
    Red T h N (bxC x).1 (bxC x).2.1 (bxC x).2.2.1 (bxC x).2.2.2 := by
  have g : ∀ b ∈ pickB Bs z0 x.bs, BallP b (dB b) (eB b) (fB b) (rB b) ∧ ∀ (Y : Config) (σ : Equiv.Perm Label), dst (dB b) (eB b) (fB b) Y σ < rB b → N Y σ := fun b m => by
    rcases pick_cases b m with m | rfl
    · exact hb b m
    · exact ⟨z0_ok.1, fun Y σ l => (z0_ok.2 Y σ l).elim⟩
  obtain ⟨lo, hi, bs, n, l⟩ := x
  cases n with
  | none => exact fun Y hY A σ hσ b => .inl (leafQ K P Hk ee Q U2 p0 p1 H (fun b m => (g b m).1) (fun b m => (g b m).2) t Y hY A σ hσ b)
  | some n => exact tightH K P Hk ee Q U2 p0 p1 H (fun b m => (g b m).1) (fun b m => (g b m).2) t

/-- **A small tree that passes its test excludes its triangulation.** -/
theorem small_exclH (K : Known) {T : List Nd} {far n' : ℕ} {R : List Row} {hats : List ℕ} {p : ℕ → ℝ} {s0 o1 o2 oc : ℕ} {q : Cq} (P : CqP leg 180960000 far n' T R hats p s0 o1 o2 oc q)
    {kk : Hk} (Hk : HkP kk) (ee : ∀ i, i + 1 < T.length → dg B q.sc.E i = (iv T i).e)
    (Q : CqF q s0 o1 o2 oc) (U2 : U * 2 ^ 51 ≤ q.U2) (p0 : p 0 ≤ -1) (p1 : conp% ≤ p n') (len : T.length = 50) (x0 : pt T 0 ≤ 2 * cap% ^ 2 - 1) (x1 : (2 - sep% ^ 2) / 2 ≤ pt T 49)
    {hi : ℕ} (hhi : allN 51 (fun e => Nat.beq (l8 hi e) 50) = true) {h : Hd} {A : List (List ℕ × List ℕ)} {t : Tr} {xs : List Ce} (k : smallH q kk z0 hi h A t xs = true) (N : Config → Prop) :
    endsOK h ∧ Treat N h := by
  unfold smallH at k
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
    exact cert_redH K P Hk ee Q U2 p0 p1 H (fun b hb => absurd hb List.not_mem_nil) (k4 x hx)
  have s := (trK_sound au k3 (fun b hb => absurd hb List.not_mem_nil) red).1
  exact ⟨ends_of H, fun Y hY A σ hσ => (closed_of K len x0 x1 H hhi s Y hY A σ hσ).elim⟩
end N19.Hull
