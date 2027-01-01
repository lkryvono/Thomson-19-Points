module

public import CAP.Face.Quot
public import CAP.Face.Cube

/-! # The quotients on the cube and their sums with hats -/

@[expose] public noncomputable section
namespace CAP.Face
open Real K

/-- `Tri.quot` with a record for every corner. -/
theorem Tri.quot' {L1 L2 L3 : List Nd} (A1 : Axis L1) (A2 : Axis L2) (A3 : Axis L3) {i j k : ℕ}
    (hi : i + 1 < L1.length) (hj : j + 1 < L2.length) (hk : k + 1 < L3.length) {m : ℕ → ℝ} (hm : ∀ a, 0 ≤ m a)
    {v : ℕ → ℕ → ℕ → ℝ} (h : Corners i j k fun a b c => ∃ r2 r3, Cut L2 j b r2 ∧ Cut L3 k c r3 ∧
      Low (fun _ y z => -quo (pt L1 a) y z) (nd L1 a) r2 r3 (v a b c))
    {ρ d : ℝ} (hρ : 0 < ρ) (h2 : ρ ≤ 2 - 2 * pt L2 (j+1)) (h3 : ρ ≤ 2 - 2 * pt L3 (k+1)) (hd : 0 ≤ d) (hd' : m i - m (i+1) ≤ d) :
    Tri L1 L2 L3 i j k (fun x y z => -(plf L1 m x * quo x y z)) (fun a b c => m a * v a b c)
      (4 * d / ((pt L1 (i+1) - pt L1 i) * ρ)) 0 0 := fun x hx y hy z hz => by
  have Yp : ρ ≤ 2 - 2 * y := by linarith [hy.2]
  have Zp : ρ ≤ 2 - 2 * z := by linarith [hz.2]
  have w := sub_pos.mpr (pt_lt A1 hi)
  have r : ρ ≤ √((2 - 2 * y) * (2 - 2 * z)) :=
    le_sqrt_of_sq_le (by rw [sq]; exact mul_le_mul Yp Zp hρ.le (hρ.le.trans Yp))
  have rp := hρ.trans_le r
  have one := One.pl_mul A1 m (-((2 - 2 * y) + (2 - 2 * z) - 2) / √((2 - 2 * y) * (2 - 2 * z))) (-2 / √((2 - 2 * y) * (2 - 2 * z))) hi x hx
  have q : ∀ t, -quo t y z = -((2 - 2 * y) + (2 - 2 * z) - 2) / √((2 - 2 * y) * (2 - 2 * z)) + -2 / √((2 - 2 * y) * (2 - 2 * z)) * t := by
    intro t; unfold quo; field_simp; ring
  simp only [← q] at one
  have p := pos_mem (pt_lt A1 hi) hx
  have c : 2 * (-2 / √((2 - 2 * y) * (2 - 2 * z))) * (m (i+1) - m i) / (pt L1 (i+1) - pt L1 i) ≤ 4 * d / ((pt L1 (i+1) - pt L1 i) * ρ) := by
    have e : 2 * (-2 / √((2 - 2 * y) * (2 - 2 * z))) * (m (i+1) - m i) / (pt L1 (i+1) - pt L1 i) =
        4 * (m i - m (i+1)) / ((pt L1 (i+1) - pt L1 i) * √((2 - 2 * y) * (2 - 2 * z))) := by field_simp; ring
    rw [e]
    exact div_le_div₀ (by positivity) (by linarith) (by positivity) (mul_le_mul_of_nonneg_left r w.le)
  have c' := mul_le_mul_of_nonneg_right c (bump_nonneg hx)
  have fix : ∀ a, (a = i ∨ a = i + 1) → lerp3 (pos (pt L1 i) (pt L1 (i+1)) x) (pos (pt L2 j) (pt L2 (j+1)) y) (pos (pt L3 k) (pt L3 (k+1)) z)
      (fun _ b c => v a b c) i j k ≤ -quo (pt L1 a) y z := fun a ha => by
    refine Low.cells (f := fun _ y z => -quo (pt L1 a) y z) A1 A2 A3 hi hj hk (v := fun _ b c => v a b c) (fun a' b c ha' hb hc => ?_) hx hy hz
    obtain ⟨r2, r3, c2, c3, A, B, C, h0, h1, h2, h3, h4⟩ := h a b c ha hb hc
    refine ⟨nd L1 a', r2, r3, Cut.self A1 hi ha', c2, c3, 0, B, C, ⟨le_rfl, h0.2.1, h0.2.2⟩, fun y _ z _ s t _ _ _ t' _ => by unfold lerp; linarith,
      fun x _ z hz => h2 (pt L1 a) (cell_mem A1 hi ha ⟨by rcases ha with rfl | rfl; exacts [le_rfl, (pt_lt A1 hi).le],
        by rcases ha with rfl | rfl; exacts [(pt_lt A1 hi).le, le_rfl]⟩) z hz,
      fun x _ y hy => h3 (pt L1 a) (cell_mem A1 hi ha ⟨by rcases ha with rfl | rfl; exacts [le_rfl, (pt_lt A1 hi).le],
        by rcases ha with rfl | rfl; exacts [(pt_lt A1 hi).le, le_rfl]⟩) y hy, ?_⟩
    have := mul_nonneg h0.1 (by positivity : (0 : ℝ) ≤ ((nd L1 a).w / 16384) ^ 2 / 8)
    simp only at h4 ⊢; linarith
  have g1 := mul_le_mul_of_nonneg_left (fix i (.inl rfl)) (hm i)
  have g2 := mul_le_mul_of_nonneg_left (fix (i+1) (.inr rfl)) (hm (i+1))
  have g := lerp_mono p g1 g2
  have e : lerp3 (pos (pt L1 i) (pt L1 (i+1)) x) (pos (pt L2 j) (pt L2 (j+1)) y) (pos (pt L3 k) (pt L3 (k+1)) z)
      (fun a b c => m a * v a b c) i j k =
      lerp (pos (pt L1 i) (pt L1 (i+1)) x) (m i * lerp3 (pos (pt L1 i) (pt L1 (i+1)) x) (pos (pt L2 j) (pt L2 (j+1)) y)
      (pos (pt L3 k) (pt L3 (k+1)) z) (fun _ b c => v i b c) i j k) (m (i+1) * lerp3 (pos (pt L1 i) (pt L1 (i+1)) x)
      (pos (pt L2 j) (pt L2 (j+1)) y) (pos (pt L3 k) (pt L3 (k+1)) z) (fun _ b c => v (i+1) b c) i j k) := by
    simp only [lerp3, lerp]; ring
  rw [e]
  have : plf L1 m x * -quo x y z = -(plf L1 m x * quo x y z) := by ring
  simp only [this] at one
  simp only [zero_mul, sub_zero]
  linarith

/-- The tests of the quotient table. -/
structure QuoP (n X E S T : ℕ) (Q R : List ℕ) : Prop where
  node : ∀ a < n, quosT n X E S T Q R a = true
  sym : eqT n (fun a b c => en Q a b c) (fun a b c => en Q a c b) = true

section
variable {K n X E S T : ℕ} {L : List Nd} (P : AxP K n X E S T L) {Q R : List ℕ} (H : QuoP n X E S T Q R)
include P H
theorem quo_all {a b c : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) (u : used S T a b c = true) :
    Low (fun _ y z => -quo (pt L a) y z) (nd L a) (rr X E S T b a c) (rr X E S T c a b) (((en Q a b c : ℕ) - 4194304) / 2 ^ 20) := by
  have key : ∀ b c, b < n → c ≤ b → used S T a b c = true →
      Low (fun _ y z => -quo (pt L a) y z) (nd L a) (rr X E S T b a c) (rr X E S T c a b) (((en Q a b c : ℕ) - 4194304) / 2 ^ 20) := by
    intro b c hb hc u
    have t := allN_iff.mp (allN_iff.mp (H.node a ha) b hb) c (Nat.lt_succ_of_le hc)
    unfold quoT at t
    rw [u, cond_true] at t
    simp only [recF_eq, frc_eq] at t
    have hc' : c < n := by omega
    have := quo_sound (a := nd L a) (P.sq a ha).2 (P.nice hb ha hc') (P.nice hc' ha hb) t
    rwa [show ((ln X a : ℕ) : ℝ) / 16384 = pt L a by unfold pt; rw [P.x a ha]] at this
  rcases le_total c b with h | h
  · exact key b c hb h u
  · have := (key c b hc h (by rwa [used_swap23])).swap23
    rw [show en Q a b c = en Q a c b from eqT_iff H.sym ha hb hc]
    simpa only [quo_swap] using this

/-- **The part with the quotients on a live cell**: own side `i`. -/
theorem quo_cell {i j k : ℕ} (hi : i + 1 < n) (hj : j + 1 < n) (hk : k + 1 < n) (h : lv S T (i + 1) (j + 1) (k + 1) = true) {m : ℕ → ℝ}
    (hm : ∀ a, 0 ≤ m a) {ρ d : ℝ} (hρ : 0 < ρ) (h2 : ρ ≤ 2 - 2 * pt L (j+1)) (h3 : ρ ≤ 2 - 2 * pt L (k+1)) (hd : 0 ≤ d) (hd' : m i - m (i+1) ≤ d) :
    Tri L L L i j k (fun x y z => -(plf L m x * quo x y z)) (fun a b c => m a * (((en Q a b c : ℕ) - 4194304) / 2 ^ 20))
      (4 * d / ((pt L (i+1) - pt L i) * ρ)) 0 0 := by
  have l := P.len
  refine Tri.quot' P.ax P.ax P.ax (by omega) (by omega) (by omega) hm (fun a b c ha hb hc => ?_) hρ h2 h3 hd hd'
  exact ⟨_, _, P.cut hb ha hc hj hi hk (by rwa [lv_swap12]), P.cut hc ha hb hk hi hj (by rwa [lv_swap12, lv_swap23]),
    quo_all P H (by omega) (by omega) (by omega) (used_iff.mpr ⟨i + 1, j + 1, k + 1, by omega, by omega, by omega, h⟩)⟩
end

/-- the hats -/
structure HatP (n S T : ℕ) (hats : List ℕ) (Q : List ℕ) (M : List (List ℕ)) : Prop where
  ok : ∀ h < hats.length, hatT n S T (hats.getD h 0) Q (M.getD h []) = true
theorem HatP.node {n S T : ℕ} {hats Q : List ℕ} {M : List (List ℕ)} (H : HatP n S T hats Q M) {h : ℕ} (hh : h < hats.length) {a b c : ℕ} (ha : a < n)
    (hb : b < n) (hc : c < n) (u : used S T a b c = true) : en (M.getD h []) a b c * 16384 ≤
      ln (hats.getD h 0) a * en Q a b c + (ln (hats.getD h 0) b * en Q b a c + ln (hats.getD h 0) c * en Q c a b) := by
  have t := allN_iff.mp (allN_iff.mp (allN_iff.mp (H.ok h hh) a ha) b hb) c hc
  simp only [u, Bool.not_true, Bool.false_or] at t
  exact Nat.le_of_ble_eq_true t
end CAP.Face
