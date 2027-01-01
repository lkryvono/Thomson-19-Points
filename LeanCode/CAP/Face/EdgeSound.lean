module

public import CAP.Face.ShareSound
public import CAP.Face.Harm

/-! # The sides of all edges with their transfers -/

@[expose] public noncomputable section
namespace CAP.Face
open Real K

local notation "W" => (18446744073709551616 : ℕ)
local notation "B" => (4294967296 : ℕ)
attribute [local irreducible] pk

/-! ### Knots -/
def kn1 : List ℕ → ℕ → ℕ
  | [], _ => 0
  | h :: H, τ => (τ % 65536) * h + kn1 H (τ >>> 16)
def kn2 : List ℕ → ℕ → ℕ
  | [], _ => 0
  | h :: H, τ => (65535 - τ % 65536) * h + kn2 H (τ >>> 16)
def kl1 (a : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | h :: H, τ => (τ % 65536) * dg B h a + kl1 a H (τ >>> 16)
def kl2 (a : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | h :: H, τ => (65535 - τ % 65536) * dg B h a + kl2 a H (τ >>> 16)

theorem knK_sound {f : ℕ → ℕ → Bool} : ∀ {H : List ℕ} {τ s t : ℕ}, knK f H τ s t = true → f (s + kn1 H τ) (t + kn2 H τ) = true := by
  intro H
  induction H with
  | nil => intro τ s t h; exact h
  | cons h H ih =>
    intro τ s t H'
    have H' : frc (τ % 65536) (fun x => frc (s + x * h) fun s' => frc (t + (65535 - x) * h) fun t' => frc (τ >>> 16) fun τ' => knK f H τ' s' t') = true := H'
    simp only [frc_eq] at H'
    have := ih H'
    simp only [kn1, kn2]
    rwa [← add_assoc, ← add_assoc]
theorem kn_pk : ∀ {H : List ℕ} {τ : ℕ}, (∀ h ∈ H, h < B ^ 50) → kn1 H τ = pk B 50 (fun a => kl1 a H τ) ∧ kn2 H τ = pk B 50 fun a => kl2 a H τ := by
  intro H
  induction H with
  | nil => intro τ _; simp only [kn1, kn2, kl1, kl2, pk_zero, and_self]
  | cons h H ih =>
    intro τ hH
    obtain ⟨i1, i2⟩ := ih (τ := τ >>> 16) fun x hx => hH x (by simp [hx])
    have e := pk_dg (hH h (by simp))
    simp only [kn1, kn2, kl1, kl2]
    rw [i1, i2, ← pk_add, ← pk_add, ← pk_mul, ← pk_mul, e]
    exact ⟨rfl, rfl⟩
theorem kl_sum {a : ℕ} : ∀ {H : List ℕ} {τ : ℕ}, kl1 a H τ + kl2 a H τ = 65535 * (H.map fun h => dg B h a).sum := by
  intro H
  induction H with
  | nil => intro τ; simp [kl1, kl2]
  | cons h H ih =>
    intro τ
    have := ih (τ := τ >>> 16)
    have lt : τ % 65536 ≤ 65535 := by omega
    simp only [kl1, kl2, List.map_cons, List.sum_cons]
    have e : τ % 65536 * dg B h a + (65535 - τ % 65536) * dg B h a = 65535 * dg B h a := by rw [← add_mul]; congr 1; omega
    rw [mul_add]; omega

/-- A system of knots: at every node the entries have the sum `s`. -/
def KnotsP (s : ℕ) (H : List ℕ) : Prop := (∀ h ∈ H, h < B ^ 50) ∧ ∀ a < 50, (H.map fun h => dg B h a).sum = s

/-! ### The data of the sides -/
/-- All facts about the tables of the sides that do not depend on a certificate. -/
structure SideTabs (φ : ℕ → ℝ → ℝ) (N far : ℕ) (L : List Nd) (R : List Row) (c : Lo) (TT : List Lg) (Ks : List (List ℕ)) (s : ℕ) : Prop where
  T : TabR φ N far L R
  len : L.length = 50
  P : LoP c
  hN : 2 * TT.length ≤ N
  G : LgP L.length R TT
  kn : ∀ H ∈ Ks, KnotsP s H
  s0 : 0 < s
  s1 : s ≤ 256

/-- **An edge**: functions of its two faces, with opposite transfers. -/
def EdgeP (φ : ℕ → ℝ → ℝ) (L : List Nd) (U : List ℕ) (far m : ℕ) (o : ℝ) (H : List ℕ) (x : ℕ × ℕ) : Prop :=
  ∃ t : ℕ → ℝ, ∀ i, i + 1 < L.length →
    SideP L i (fun u => side φ L H U u + plf L t u) (fun a => (dg B x.1 a : ℝ) / 2 ^ 26 - o) (m / 2 ^ 10) (quoC L U far i) ∧
    SideP L i (fun u => side φ L H U u + plf L (fun a => -t a) u) (fun a => (dg B x.2 a : ℝ) / 2 ^ 26 - o) (m / 2 ^ 10) (quoC L U far i)

theorem edge_one {φ : ℕ → ℝ → ℝ} {N far : ℕ} {L : List Nd} {R : List Row} {c : Lo} {TT : List Lg} {Ks : List (List ℕ)} {s : ℕ}
    (S : SideTabs φ N far L R c TT Ks s) {m off cst : ℕ} (ho : off + cst ≤ 144115188075855872) (hc : cst ≤ 4503599627370496) {U : List ℕ} {sh : Sh} {l l' : ℕ → ℕ}
    (Sh : ShP L.length far m off R U sh l l') {ps qs : List ℕ} {ks τ : ℕ} {f : ℕ → ℕ → Bool}
    (h : sideK c sh cst TT ps qs (fun X => knK (fun s t => frc (X + s) fun a => frc (X + t) fun b => f a b) (Ks.getD ks []) τ 0 0) = true) :
    ∃ a b, f a b = true ∧ EdgeP φ L U far m ((off + cst : ℕ) / 2 ^ 50 + 65535 * s / 2 ^ 27) (hl TT ps qs) (a, b) := by
  obtain ⟨X, h, hX, hx, sp⟩ := side_lane S.T S.len.le S.P S.hN S.G ho hc Sh h
  have h := knK_sound h
  simp only [zero_add, frc_eq] at h
  rcases lt_or_ge ks Ks.length with hk | hk
  swap
  · -- no such system: the tables have the sum zero, which is excluded
    refine ⟨_, _, h, fun _ => 0, fun i hi => ?_⟩
    have e : Ks.getD ks [] = [] := by simp [List.getD_eq_getElem?_getD, hk]
    have sp := sp i hi
    have o0 : (0 : ℝ) ≤ 65535 * s / 2 ^ 27 := by positivity
    have pz : ∀ u, plf L (fun _ => (0 : ℝ)) u = 0 := fun u => by unfold plf; simp [lerp]
    rw [e]
    simp only [kn1, kn2, add_zero, neg_zero, pz]
    exact ⟨sp.anti (by linarith) (by linarith), sp.anti (by linarith) (by linarith)⟩
  · have mem : Ks.getD ks [] ∈ Ks := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem hk
    obtain ⟨k1, k2⟩ := S.kn _ mem
    generalize Ks.getD ks [] = H at *
    obtain ⟨p1, p2⟩ := kn_pk (τ := τ) k1
    have sm : ∀ a < 50, kl1 a H τ + kl2 a H τ = 65535 * s := fun a ha => by rw [kl_sum, k2 a ha]
    have s1 := S.s1
    have eX := pk_dg hX
    have lane : ∀ {g : ℕ → ℕ}, (∀ a < 50, g a ≤ 65535 * s) → ∀ a < 50, dg B (X + pk B 50 g) a = dg B X a + g a := fun {g} hg a ha => by
      nth_rewrite 1 [← eX]
      rw [pk_add, dg_pk (fun j hj => ?_) ha]
      have := hx j hj
      have := hg j hj
      omega
    refine ⟨_, _, h, fun a => (kl1 a H τ : ℝ) / 2 ^ 26 - 65535 * s / 2 ^ 27, fun i hi => ?_⟩
    have i0 : i < 50 := by have := S.len; omega
    have i1 : i + 1 < 50 := by have := S.len; omega
    rw [p1, p2]
    have up : ∀ a, a < 50 → ((kl2 a H τ : ℕ) : ℝ) = 65535 * s - kl1 a H τ := fun a ha => by
      have := congrArg (Nat.cast (R := ℝ)) (sm a ha); push_cast at this; linarith
    constructor
    · refine ((sp i hi).add_pl S.T.ax hi _).anti ?_ ?_
      · simp only; rw [lane (fun a ha => by have := sm a ha; omega) i i0]; push_cast; linarith
      · simp only; rw [lane (fun a ha => by have := sm a ha; omega) (i+1) i1]; push_cast; linarith
    · refine ((sp i hi).add_pl S.T.ax hi _).anti ?_ ?_
      · simp only; rw [lane (fun a ha => by have := sm a ha; omega) i i0]; push_cast; rw [up i i0]; linarith
      · simp only; rw [lane (fun a ha => by have := sm a ha; omega) (i+1) i1]; push_cast; rw [up (i+1) i1]; linarith

/-- the coefficients of a pair as a list -/
def hp (TT : List Lg) (R : List (List (ℕ × ℕ))) (y z : ℕ) : List ℕ := hl TT (psK (rowAt R y) z) (qsK (rowAt R y) (rowAt R z))

theorem edges_sound {φ : ℕ → ℝ → ℝ} {N far : ℕ} {L : List Nd} {R : List Row} {c : Lo} {TT : List Lg} {Ks : List (List ℕ)} {s : ℕ}
    (S : SideTabs φ N far L R c TT Ks s) {m off cst : ℕ} (ho : off + cst ≤ 144115188075855872) (hc : cst ≤ 4503599627370496) {U : List ℕ} {sh : Sh} {l l' : ℕ → ℕ}
    (Sh : ShP L.length far m off R U sh l l') {RR : List (List (ℕ × ℕ))} : ∀ {E : List Ed} {f : List (ℕ × ℕ) → Bool}, edgesK c sh cst TT Ks RR f E = true →
    ∃ XL, f XL = true ∧ XL.length = E.length ∧ ∀ e < E.length,
      EdgeP φ L U far m ((off + cst : ℕ) / 2 ^ 50 + 65535 * s / 2 ^ 27) (hp TT RR (edAt E e).y (edAt E e).z) (XL.getD e (0, 0)) := by
  intro E
  induction E with
  | nil => intro f h; exact ⟨[], h, rfl, fun e he => by simp at he⟩
  | cons e E ih =>
    intro f h
    obtain ⟨a, b, h, p⟩ := edge_one S ho hc Sh (f := fun a b => edgesK c sh cst TT Ks RR (fun r => f ((a, b) :: r)) E) h
    obtain ⟨XL, h1, h2, h3⟩ := ih h
    refine ⟨_, h1, by simp [h2], fun k hk => ?_⟩
    cases k with
    | zero => simpa [edAt, hp] using p
    | succ k => simpa [edAt, hp] using h3 k (by simpa using hk)
end CAP.Face
