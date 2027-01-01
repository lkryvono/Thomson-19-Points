module

public import CAP.Face.Fun

/-! # The angles on the cells of one axis

All three sides of a triangle use the same axis `L`. `AngGrid L P V A` says: `V a b c` is a lower bound of the angle opposite the first
side at the node `(a, b, c)`, lowered such that the interpolation on every cell with the property `P` stays below the angle; `A a b c` is a
bound for the sum of the three angles, raised by the credits of the nodes. -/

@[expose] public noncomputable section
namespace CAP.Face
open Real K

/-- What the test of a node proves, for the angles opposite the three sides and their sum. -/
def NodeP (a b c : Nd) (V1 V2 V3 A : ℕ) : Prop :=
  (∀ x ∈ Dc a, ∀ y ∈ Dc b, ∀ z ∈ Dc c, 0 < Δ x y z) ∧
    Low (fun x y z => angle x y z) a b c (V1 / 2 ^ 30) ∧ Low (fun x y z => angle y x z) a b c (V2 / 2 ^ 30) ∧
    Low (fun x y z => angle z x y) a b c (V3 / 2 ^ 30) ∧
    (A : ℝ) / 2 ^ 30 ≤ asum (a.x / 16384) (b.x / 16384) (c.x / 16384) + (a.e + b.e + c.e) / 2 ^ 30

theorem Δ_12 (x y z : ℝ) : Δ y x z = Δ x y z := by unfold Δ; ring
theorem Δ_132 (x y z : ℝ) : Δ x z y = Δ x y z := by unfold Δ; ring

theorem NodeP.swap12 {a b c : Nd} {V1 V2 V3 A : ℕ} (h : NodeP a b c V1 V2 V3 A) : NodeP b a c V2 V1 V3 A := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  refine ⟨fun x hx y hy z hz => by rw [Δ_12]; exact h0 y hy x hx z hz, h2.swap, h1.swap, ?_, ?_⟩
  · have := h3.swap
    simp only [angle_swap _ _ _] at this ⊢
    exact this
  · rw [asum_swap]; exact h4.trans (le_of_eq (by ring))

theorem Low.swap23 {f : ℝ → ℝ → ℝ → ℝ} {a b c : Nd} {v : ℝ} (h : Low f a b c v) : Low (fun x z y => f x y z) a c b v := by
  obtain ⟨A, B, C, h0, h1, h2, h3, h4⟩ := h
  exact ⟨A, C, B, ⟨h0.1, h0.2.2, h0.2.1⟩, fun z hz y hy => h1 y hy z hz, h3, h2, by linarith⟩

theorem NodeP.swap23 {a b c : Nd} {V1 V2 V3 A : ℕ} (h : NodeP a b c V1 V2 V3 A) : NodeP a c b V1 V3 V2 A := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  refine ⟨fun x hx y hy z hz => by rw [Δ_132]; exact h0 x hx z hz y hy, ?_, h3.swap23, h2.swap23, ?_⟩
  · have := h1.swap23
    refine ⟨this.choose, this.choose_spec.choose, this.choose_spec.choose_spec.choose, ?_⟩
    have s := this.choose_spec.choose_spec.choose_spec
    simpa only [angle_swap _ _ _] using s
  · have e : asum (a.x / 16384) (c.x / 16384) (b.x / 16384) = asum (a.x / 16384) (b.x / 16384) (c.x / 16384) := by
      unfold asum; rw [angle_swap (a.x / 16384 : ℝ)]; ring
    rw [e]; exact h4.trans (le_of_eq (by ring))

/-- The grid on one axis; `P` holds for the cells that are used. -/
structure AngGrid (L : List Nd) (P : ℕ → ℕ → ℕ → Prop) (V A : ℕ → ℕ → ℕ → ℕ) : Prop where
  ax : Axis L
  node : ∀ i j k, i + 1 < L.length → j + 1 < L.length → k + 1 < L.length → P i j k → Corners i j k fun a b c =>
    ∃ r1 r2 r3, Cut L i a r1 ∧ Cut L j b r2 ∧ Cut L k c r3 ∧ NodeP r1 r2 r3 (V a b c) (V b a c) (V c a b) (A a b c)
  cred : ∀ i j k, i + 1 < L.length → j + 1 < L.length → k + 1 < L.length → P i j k →
    ∃ e d, credOK (iv L i) (iv L j) (iv L k) e d = true
  symm : ∀ i j k, P i j k → P j i k ∧ P k i j

/-- Credit of a node, in the unit 1. -/
def cr (L : List Nd) (i : ℕ) : ℝ := (nd L i).e / 2 ^ 30
theorem cr_le (L : List Nd) (i : ℕ) : cr L i ≤ (iv L i).e / 2 ^ 30 ∧ cr L (i+1) ≤ (iv L i).e / 2 ^ 30 := by
  have e : ((iv L i).e : ℝ) = max ((nd L i).e : ℝ) ((nd L (i+1)).e) := by
    show ((mx _ _ : ℕ) : ℝ) = _; rw [mx_eq, Nat.cast_max]
  rw [e]
  exact ⟨div_le_div_of_nonneg_right (le_max_left ..) (by positivity), div_le_div_of_nonneg_right (le_max_right ..) (by positivity)⟩

variable {L : List Nd} {P : ℕ → ℕ → ℕ → Prop} {V A : ℕ → ℕ → ℕ → ℕ}

theorem Tri.of_low {f : ℝ → ℝ → ℝ → ℝ} (AX : Axis L) {i j k : ℕ}
    (hi : i + 1 < L.length) (hj : j + 1 < L.length) (hk : k + 1 < L.length) {v : ℕ → ℕ → ℕ → ℝ}
    (h : Corners i j k fun a b c => ∃ r1 r2 r3, Cut L i a r1 ∧ Cut L j b r2 ∧ Cut L k c r3 ∧ Low f r1 r2 r3 (v a b c)) : Tri L L L i j k f v 0 0 0 :=
  fun x hx y hy z hz => by have := Low.cells AX AX AX hi hj hk h hx hy hz; linarith

/-- The angles on a cell that is used. -/
theorem AngGrid.cell (G : AngGrid L P V A) {i j k : ℕ} (hi : i + 1 < L.length) (hj : j + 1 < L.length)
    (hk : k + 1 < L.length) (hq : P i j k) :
    (∀ x ∈ Set.Icc (pt L i) (pt L (i+1)), ∀ y ∈ Set.Icc (pt L j) (pt L (j+1)), ∀ z ∈ Set.Icc (pt L k) (pt L (k+1)), 0 < Δ x y z) ∧
    Tri L L L i j k (fun x y z => angle x y z) (fun a b c => (V a b c : ℝ) / 2 ^ 30) 0 0 0 ∧
    Tri L L L i j k (fun x y z => angle y x z) (fun a b c => (V b a c : ℝ) / 2 ^ 30) 0 0 0 ∧
    Tri L L L i j k (fun x y z => angle z x y) (fun a b c => (V c a b : ℝ) / 2 ^ 30) 0 0 0 ∧
    ∃ ν1 ν2 ν3 : ℝ, ((iv L i).e : ℝ) / 2 ^ 30 ≤ ν1 * ((pt L (i+1) - pt L i) ^ 2 / 8) ∧
      ((iv L j).e : ℝ) / 2 ^ 30 ≤ ν2 * ((pt L (j+1) - pt L j) ^ 2 / 8) ∧
      ((iv L k).e : ℝ) / 2 ^ 30 ≤ ν3 * ((pt L (k+1) - pt L k) ^ 2 / 8) ∧
      Tri L L L i j k (fun x y z => asum x y z) (fun a b c => (A a b c : ℝ) / 2 ^ 30 - (cr L a + cr L b + cr L c)) (-ν1) (-ν2) (-ν3) := by
  have N := G.node i j k hi hj hk hq
  have D : ∀ x ∈ Set.Icc (pt L i) (pt L (i+1)), ∀ y ∈ Set.Icc (pt L j) (pt L (j+1)), ∀ z ∈ Set.Icc (pt L k) (pt L (k+1)),
      0 < Δ x y z := fun x hx y hy z hz => by
    obtain ⟨r1, r2, r3, c1, c2, c3, h⟩ := N i j k (.inl rfl) (.inl rfl) (.inl rfl)
    exact h.1 x (c1.mem hx) y (c2.mem hy) z (c3.mem hz)
  refine ⟨D, Tri.of_low G.ax hi hj hk fun a b c ha hb hc => by
      obtain ⟨r1, r2, r3, c1, c2, c3, h⟩ := N a b c ha hb hc
      exact ⟨r1, r2, r3, c1, c2, c3, h.2.1⟩,
    Tri.of_low G.ax hi hj hk fun a b c ha hb hc => by
      obtain ⟨r1, r2, r3, c1, c2, c3, h⟩ := N a b c ha hb hc
      exact ⟨r1, r2, r3, c1, c2, c3, h.2.2.1⟩,
    Tri.of_low G.ax hi hj hk fun a b c ha hb hc => by
      obtain ⟨r1, r2, r3, c1, c2, c3, h⟩ := N a b c ha hb hc
      exact ⟨r1, r2, r3, c1, c2, c3, h.2.2.2.1⟩, ?_⟩
  have lt : ∀ {i : ℕ}, i + 1 < L.length → (iv L i).a < (iv L i).b ∧ (iv L i).b < 16384 := fun {i} hi =>
    ⟨(G.ax.step _ hi).2.2.1, lt_of_le_of_lt (G.ax.nice _ hi).2.1 (G.ax.nice _ hi).2.2⟩
  obtain ⟨e1, d1, c1⟩ := G.cred i j k hi hj hk hq
  obtain ⟨e2, d2, c2⟩ := G.cred j i k hj hi hk (G.symm i j k hq).1
  obtain ⟨e3, d3, c3⟩ := G.cred k i j hk hi hj (G.symm i j k hq).2
  obtain ⟨ν1, n1, m1⟩ := cred_sound (lt hi).1 (lt hi).2 (lt hj).2 (lt hk).2 (fun x hx y hy z hz => D x hx y hy z hz) c1
  obtain ⟨ν2, n2, m2⟩ := cred_sound (lt hj).1 (lt hj).2 (lt hi).2 (lt hk).2 (fun y hy x hx z hz => by
    rw [Δ_12 x y z]; exact D x hx y hy z hz) c2
  obtain ⟨ν3, n3, m3⟩ := cred_sound (lt hk).1 (lt hk).2 (lt hi).2 (lt hj).2 (fun z hz x hx y hy => by
    have := D x hx y hy z hz
    have s : Δ z x y = Δ x y z := by unfold Δ; ring
    rwa [s]) c3
  refine ⟨ν1, ν2, ν3, n1, n2, n3, fun x hx y hy z hz => ?_⟩
  have g := curved3 (f := asum) (X := pt L) (Y := pt L) (Z := pt L) hx hy hz (pt_lt G.ax hi) (pt_lt G.ax hj)
    (fun y hy z hz => m1 y hy z hz)
    (fun x hx z hz => by have := m2 x hx z hz; simp only [asum_swap] at this; exact this)
    (fun x hx y hy => by have := m3 x hx y hy; simp only [asum_rot] at this; exact this)
  refine le_trans (sub_le_sub_right (sub_le_sub_right (sub_le_sub_right ?_ _) _) _) g
  refine lerp3_mono (pos_mem (pt_lt G.ax hi) hx) (pos_mem (pt_lt G.ax hj) hy) (pos_mem (pt_lt G.ax hk) hz) fun a b c ha hb hc => ?_
  obtain ⟨r1, r2, r3, c1, c2, c3, h⟩ := N a b c ha hb hc
  have := h.2.2.2.2
  rw [c1.point, c2.point, c3.point, c1.ee, c2.ee, c3.ee] at this
  have r : ((nd L a).e + (nd L b).e + (nd L c).e : ℝ) / 2 ^ 30 = cr L a + cr L b + cr L c := by unfold cr; ring
  rw [r] at this
  show _ ≤ asum (pt L a) (pt L b) (pt L c)
  linarith

end CAP.Face
