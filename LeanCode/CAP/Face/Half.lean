module

public import CAP.Face.Sum

/-! # A test of the second order on the grid

A function `F` of the three products lies above the trilinear interpolation of its node values minus a parabola in every direction (`Tri`). The plain test pays
the maximum of the parabolas at every node. Here a node pays only a quarter of it; in return the means of 2, 4 and 8 neighbouring nodes, that is the values at the midpoints
of the cell, have to lie above the bound by the full maximum in the directions of the means. -/

@[expose] public noncomputable section
namespace CAP.Face
open Real K

/-- twice the distance of a point of `[0, 1]` to the nearer end -/
def tau (p : ℝ) : ℝ := min (2 * p) (2 * (1 - p))
theorem tau_nonneg {p : ℝ} (hp : p ∈ I01) : 0 ≤ tau p := le_min (by linarith [hp.1]) (by linarith [hp.2])

/-- One variable: the interpolation minus `l` times the hat over the midpoint is at least the least of its values at the ends and at the midpoint. -/
theorem half1 {p a b l T : ℝ} (hp : p ∈ I01) (h0 : T ≤ a) (h1 : T ≤ b) (h2 : T + l ≤ (a + b) / 2) : T ≤ lerp p a b - l * tau p := by
  rcases le_total p (1 / 2) with h | h
  · have e : tau p = 2 * p := min_eq_left (by linarith)
    have k : lerp p a b - l * (2 * p) - T = (1 - 2 * p) * (a - T) + 2 * p * ((a + b) / 2 - l - T) := by unfold lerp; ring
    have p1 : 0 ≤ (1 - 2 * p) * (a - T) := mul_nonneg (by linarith) (by linarith)
    have p2 : 0 ≤ 2 * p * ((a + b) / 2 - l - T) := mul_nonneg (by linarith [hp.1]) (by linarith)
    rw [e]; linarith
  · have e : tau p = 2 * (1 - p) := min_eq_right (by linarith)
    have k : lerp p a b - l * (2 * (1 - p)) - T = (2 * p - 1) * (b - T) + 2 * (1 - p) * ((a + b) / 2 - l - T) := by unfold lerp; ring
    have p1 : 0 ≤ (2 * p - 1) * (b - T) := mul_nonneg (by linarith) (by linarith)
    have p2 : 0 ≤ 2 * (1 - p) * ((a + b) / 2 - l - T) := mul_nonneg (by linarith [hp.2]) (by linarith)
    rw [e]; linarith

/-- Two variables. -/
theorem half2 {q r v00 v01 v10 v11 l2 l3 T : ℝ} (hq : q ∈ I01) (hr : r ∈ I01) (h00 : T ≤ v00) (h01 : T ≤ v01) (h10 : T ≤ v10) (h11 : T ≤ v11)
    (b0 : T + l2 ≤ (v00 + v10) / 2) (b1 : T + l2 ≤ (v01 + v11) / 2) (c0 : T + l3 ≤ (v00 + v01) / 2) (c1 : T + l3 ≤ (v10 + v11) / 2)
    (m : T + l2 + l3 ≤ (v00 + v01 + v10 + v11) / 4) : T ≤ lerp q (lerp r v00 v01) (lerp r v10 v11) - l2 * tau q - l3 * tau r := by
  have x0 := half1 hr h00 h01 c0
  have x1 := half1 hr h10 h11 c1
  have x2 := half1 (l := l3) (T := T + l2) hr b0 b1 (by linarith)
  have e : lerp r ((v00 + v10) / 2) ((v01 + v11) / 2) = (lerp r v00 v01 + lerp r v10 v11) / 2 := by unfold lerp; ring
  rw [e] at x2
  have := half1 (T := T + l3 * tau r) (l := l2) hq (by linarith) (by linarith) (by linarith : T + l3 * tau r + l2 ≤ (lerp r v00 v01 + lerp r v10 v11) / 2)
  linarith

/-- **The conditions of the second order** for the node values `N` of the cell `i j k` with the losses `l1`, `l2`, `l3` of its sides. -/
structure HalfP (N : ℕ → ℕ → ℕ → ℝ) (i j k : ℕ) (T l1 l2 l3 : ℝ) : Prop where
  n : Corners i j k fun a b c => T ≤ N a b c
  a : ∀ b c, (b = j ∨ b = j + 1) → (c = k ∨ c = k + 1) → T + l1 ≤ (N i b c + N (i+1) b c) / 2
  b : ∀ a c, (a = i ∨ a = i + 1) → (c = k ∨ c = k + 1) → T + l2 ≤ (N a j c + N a (j+1) c) / 2
  c : ∀ a b, (a = i ∨ a = i + 1) → (b = j ∨ b = j + 1) → T + l3 ≤ (N a b k + N a b (k+1)) / 2
  ab : ∀ c, (c = k ∨ c = k + 1) → T + l1 + l2 ≤ (N i j c + N (i+1) j c + (N i (j+1) c + N (i+1) (j+1) c)) / 4
  ac : ∀ b, (b = j ∨ b = j + 1) → T + l1 + l3 ≤ (N i b k + N (i+1) b k + (N i b (k+1) + N (i+1) b (k+1))) / 4
  bc : ∀ a, (a = i ∨ a = i + 1) → T + l2 + l3 ≤ (N a j k + N a j (k+1) + (N a (j+1) k + N a (j+1) (k+1))) / 4
  abc : T + l1 + l2 + l3 ≤ ((N i j k + N i j (k+1) + (N i (j+1) k + N i (j+1) (k+1))) + (N (i+1) j k + N (i+1) j (k+1) + (N (i+1) (j+1) k + N (i+1) (j+1) (k+1)))) / 8

theorem HalfP.lerp {N : ℕ → ℕ → ℕ → ℝ} {i j k : ℕ} {T l1 l2 l3 p q r : ℝ} (H : HalfP N i j k T l1 l2 l3) (hp : p ∈ I01) (hq : q ∈ I01) (hr : r ∈ I01) :
    T ≤ lerp3 p q r N i j k - l1 * tau p - l2 * tau q - l3 * tau r := by
  have z : ∀ n : ℕ, n = n ∨ n = n + 1 := fun n => .inl rfl
  have o : ∀ n : ℕ, n + 1 = n ∨ n + 1 = n + 1 := fun n => .inr rfl
  have x : ∀ a, (a = i ∨ a = i + 1) → T ≤ CAP.Face.lerp q (CAP.Face.lerp r (N a j k) (N a j (k+1))) (CAP.Face.lerp r (N a (j+1) k) (N a (j+1) (k+1))) - l2 * tau q - l3 * tau r := fun a ha =>
    half2 hq hr (H.n a _ _ ha (z _) (z _)) (H.n a _ _ ha (z _) (o _)) (H.n a _ _ ha (o _) (z _)) (H.n a _ _ ha (o _) (o _)) (H.b a _ ha (z _)) (H.b a _ ha (o _))
      (H.c a _ ha (z _)) (H.c a _ ha (o _)) (by have := H.bc a ha; linarith)
  have m := half2 (T := T + l1) (l2 := l2) (l3 := l3) hq hr (H.a _ _ (z _) (z _)) (H.a _ _ (z _) (o _)) (H.a _ _ (o _) (z _)) (H.a _ _ (o _) (o _))
    (by have := H.ab _ (z _); linarith) (by have := H.ab _ (o _); linarith) (by have := H.ac _ (z _); linarith) (by have := H.ac _ (o _); linarith) (by have := H.abc; linarith)
  have e : CAP.Face.lerp q (CAP.Face.lerp r ((N i j k + N (i+1) j k) / 2) ((N i j (k+1) + N (i+1) j (k+1)) / 2)) (CAP.Face.lerp r ((N i (j+1) k + N (i+1) (j+1) k) / 2) ((N i (j+1) (k+1) + N (i+1) (j+1) (k+1)) / 2)) =
      (CAP.Face.lerp q (CAP.Face.lerp r (N i j k) (N i j (k+1))) (CAP.Face.lerp r (N i (j+1) k) (N i (j+1) (k+1))) +
        CAP.Face.lerp q (CAP.Face.lerp r (N (i+1) j k) (N (i+1) j (k+1))) (CAP.Face.lerp r (N (i+1) (j+1) k) (N (i+1) (j+1) (k+1)))) / 2 := by
    unfold CAP.Face.lerp; ring
  rw [e] at m
  have x0 := x i (z _)
  have x1 := x (i+1) (o _)
  have t := half1 (T := T + l2 * tau q + l3 * tau r) (l := l1) (a := CAP.Face.lerp q (CAP.Face.lerp r (N i j k) (N i j (k+1))) (CAP.Face.lerp r (N i (j+1) k) (N i (j+1) (k+1))))
    (b := CAP.Face.lerp q (CAP.Face.lerp r (N (i+1) j k) (N (i+1) j (k+1))) (CAP.Face.lerp r (N (i+1) (j+1) k) (N (i+1) (j+1) (k+1)))) hp (by linarith) (by linarith) (by linarith)
  unfold lerp3
  linarith

/-- The parabola of an interval, paid by the hat over the midpoint and a quarter of the maximum. -/
theorem bump_half {a b C l t : ℝ} (ab : a < b) (ht : t ∈ Set.Icc a b) (hl : 0 ≤ l) (h : C * ((b - a) ^ 2 / 8) ≤ l) : C * bump a b t ≤ l * (tau (pos a b t) + 1 / 4) := by
  have p := pos_mem ab ht
  have t0 := tau_nonneg p
  have d := (sub_pos.mpr ab).ne'
  have e : bump a b t = (b - a) ^ 2 / 8 * (4 * pos a b t * (1 - pos a b t)) := by unfold bump pos; field_simp; ring
  have q0 : 0 ≤ 4 * pos a b t * (1 - pos a b t) := mul_nonneg (mul_nonneg (by norm_num) p.1) (sub_nonneg.mpr p.2)
  have q1 : 4 * pos a b t * (1 - pos a b t) ≤ tau (pos a b t) + 1 / 4 := by
    unfold tau
    rcases le_total (pos a b t) (1 / 2) with h | h
    · rw [min_eq_left (by linarith)]; nlinarith [sq_nonneg (2 * pos a b t - 1 / 2)]
    · rw [min_eq_right (by linarith)]; nlinarith [sq_nonneg (2 * pos a b t - 3 / 2)]
  rw [e, ← mul_assoc]
  calc C * ((b - a) ^ 2 / 8) * (4 * pos a b t * (1 - pos a b t)) ≤ l * (4 * pos a b t * (1 - pos a b t)) := mul_le_mul_of_nonneg_right h q0
    _ ≤ _ := mul_le_mul_of_nonneg_left q1 hl

/-! ### Sides -/
/-- As `SideP`, for the test of the second order: with the maximum `M` of the correction of the interval, the credit `Λ e` of the angles and the net loss `M - Λ e ≤ ℓ`
the table `β` is lowered by the credit and a quarter of the net loss. -/
def SideQ (L : List Nd) (i : ℕ) (f : ℝ → ℝ) (β : ℕ → ℝ) (Λ d ℓ : ℝ) : Prop :=
  ∃ (v : ℕ → ℝ) (c M : ℝ), One L i f v c ∧ (c + d) * sq8 L i ≤ M ∧ Λ * ((iv L i).e / 2 ^ 30) ≤ M ∧ M - Λ * ((iv L i).e / 2 ^ 30) ≤ ℓ ∧
    β i + (M + 3 * (Λ * ((iv L i).e / 2 ^ 30))) / 4 ≤ v i ∧ β (i+1) + (M + 3 * (Λ * ((iv L i).e / 2 ^ 30))) / 4 ≤ v (i+1)

theorem SideQ.anti {L : List Nd} {i : ℕ} {f : ℝ → ℝ} {β β' : ℕ → ℝ} {Λ d ℓ : ℝ} (h : SideQ L i f β Λ d ℓ) (h0 : β' i ≤ β i) (h1 : β' (i+1) ≤ β (i+1)) :
    SideQ L i f β' Λ d ℓ := by
  obtain ⟨v, c, M, a1, a2, a3, a4, a5, a6⟩ := h
  exact ⟨v, c, M, a1, a2, a3, a4, by linarith, by linarith⟩
theorem SideQ.add_pl {L : List Nd} (AX : Axis L) {i : ℕ} (hi : i + 1 < L.length) {f : ℝ → ℝ} {β : ℕ → ℝ} {Λ d ℓ : ℝ}
    (h : SideQ L i f β Λ d ℓ) (t : ℕ → ℝ) : SideQ L i (fun u => f u + plf L t u) (fun a => β a + t a) Λ d ℓ := by
  obtain ⟨v, c, M, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨_, _, M, h1.add (One.pl AX t hi), by rwa [add_zero], h3, h4, ?_, ?_⟩
  · show β i + t i + _ ≤ v i + t i; linarith
  · show β (i+1) + t (i+1) + _ ≤ v (i+1) + t (i+1); linarith

variable {L : List Nd} {P0 : ℕ → ℕ → ℕ → Prop} {V A : ℕ → ℕ → ℕ → ℕ}

/-- **The function of a face on one cell, from the conditions of the second order.** -/
theorem face_half (G : AngGrid L P0 V A) {m d1 d2 d3 : ℝ} (hm : 0 ≤ m) (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) (h3 : 0 ≤ d3)
    {i j k : ℕ} (hi : i + 1 < L.length) (hj : j + 1 < L.length) (hk : k + 1 < L.length)
    (hq : P0 i j k) {f1 f2 f3 : ℝ → ℝ} {β1 β2 β3 : ℕ → ℝ} {e1 e2 e3 l1 l2 l3 : ℝ}
    (S1 : SideQ L i f1 β1 m e1 l1) (S2 : SideQ L j f2 β2 m e2 l2) (S3 : SideQ L k f3 β3 m e3 l3)
    {P : ℝ → ℝ → ℝ → ℝ} {Pv : ℕ → ℕ → ℕ → ℝ} (HP : Tri L L L i j k P Pv e1 e2 e3) {T : ℝ} {N : ℕ → ℕ → ℕ → ℝ} (H : HalfP N i j k T l1 l2 l3)
    (hV : Corners i j k fun a b c => N a b c ≤ m * (A a b c / 2 ^ 30) + d1 * (V a b c / 2 ^ 30) + d2 * (V b a c / 2 ^ 30)
      + d3 * (V c a b / 2 ^ 30) + β1 a + β2 b + β3 c + Pv a b c)
    {x y z : ℝ} (hx : x ∈ Set.Icc (pt L i) (pt L (i+1))) (hy : y ∈ Set.Icc (pt L j) (pt L (j+1)))
    (hz : z ∈ Set.Icc (pt L k) (pt L (k+1))) :
    T ≤ f1 x + f2 y + f3 z + P x y z + ((m + d1) * angle x y z + (m + d2) * angle y x z + (m + d3) * angle z x y) := by
  obtain ⟨-, t1, t2, t3, ν1, ν2, ν3, n1, n2, n3, ts⟩ := G.cell hi hj hk hq
  obtain ⟨v1, c1, M1, o1, p1, r1, q1, a1, b1⟩ := S1
  obtain ⟨v2, c2, M2, o2, p2, r2, q2, a2, b2⟩ := S2
  obtain ⟨v3, c3, M3, o3, p3, r3, q3, a3, b3⟩ := S3
  have W := ((((((ts.smul hm).add (t1.smul h1)).add (t2.smul h2)).add (t3.smul h3)).add HP).add
    (Tri.fst (L2 := L) (L3 := L) (j := j) (k := k) o1)).add ((Tri.snd (L1 := L) (L3 := L) (i := i) (k := k) o2).add
      (Tri.trd (L1 := L) (L2 := L) (i := i) (j := j) o3))
  have g := W x hx y hy z hz
  have ax := pt_lt G.ax hi
  have ay := pt_lt G.ax hj
  have az := pt_lt G.ax hk
  -- the parabolas
  have w1 := bump_half (C := (c1 + e1) - m * ν1) ax hx (sub_nonneg.mpr r1) (by
    have := mul_le_mul_of_nonneg_left n1 hm; unfold sq8 at p1; linarith)
  have w2 := bump_half (C := (c2 + e2) - m * ν2) ay hy (sub_nonneg.mpr r2) (by
    have := mul_le_mul_of_nonneg_left n2 hm; unfold sq8 at p2; linarith)
  have w3 := bump_half (C := (c3 + e3) - m * ν3) az hz (sub_nonneg.mpr r3) (by
    have := mul_le_mul_of_nonneg_left n3 hm; unfold sq8 at p3; linarith)
  have px := pos_mem ax hx
  have py := pos_mem ay hy
  have pz := pos_mem az hz
  have hh := H.lerp px py pz
  have z1 := mul_le_mul_of_nonneg_right q1 (tau_nonneg px)
  have z2 := mul_le_mul_of_nonneg_right q2 (tau_nonneg py)
  have z3 := mul_le_mul_of_nonneg_right q3 (tau_nonneg pz)
  have w : ∀ {i a : ℕ} {β v : ℕ → ℝ} {M : ℝ}, β i + (M + 3 * (m * ((iv L i).e / 2 ^ 30))) / 4 ≤ v i → β (i+1) + (M + 3 * (m * ((iv L i).e / 2 ^ 30))) / 4 ≤ v (i+1) → (a = i ∨ a = i + 1) →
      β a + (M + 3 * (m * ((iv L i).e / 2 ^ 30))) / 4 ≤ v a ∧ m * cr L a ≤ m * ((iv L i).e / 2 ^ 30) := by
    intro i a β v M h1 h2 ha
    rcases ha with rfl | rfl
    · exact ⟨h1, mul_le_mul_of_nonneg_left (cr_le L a).1 hm⟩
    · exact ⟨h2, mul_le_mul_of_nonneg_left (cr_le L i).2 hm⟩
  -- the interpolation of the node values
  have mono := lerp3_mono px py pz (i := i) (j := j) (k := k) (V := fun a b c => N a b c + ((M1 - m * ((iv L i).e / 2 ^ 30)) / 4 + (M2 - m * ((iv L j).e / 2 ^ 30)) / 4 + (M3 - m * ((iv L k).e / 2 ^ 30)) / 4))
    (W := fun a b c => m * ((A a b c : ℝ) / 2 ^ 30 - (cr L a + cr L b + cr L c)) + d1 * ((V a b c : ℝ) / 2 ^ 30) + d2 * ((V b a c : ℝ) / 2 ^ 30) + d3 * ((V c a b : ℝ) / 2 ^ 30) + Pv a b c + v1 a + (v2 b + v3 c))
    (fun a b c ha hb hc => by
      obtain ⟨g1, g1'⟩ := w a1 b1 ha
      obtain ⟨g2, g2'⟩ := w a2 b2 hb
      obtain ⟨g3, g3'⟩ := w a3 b3 hc
      have := hV a b c ha hb hc
      simp only at this ⊢
      linarith)
  rw [lerp3_add, lerp3_const] at mono
  refine le_trans ?_ (g.trans (le_of_eq (by unfold asum; ring)))
  linarith
end CAP.Face
