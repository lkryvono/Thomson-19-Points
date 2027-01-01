import Certificates.Candidate.Sym

/-! The symmetry group of the critical configuration: the images of the points 10, 0, 11 determine a map, and the
inner products leave four possible images. -/

namespace N19.Ref
open Finset CAP CAP.Interval
open scoped RealInnerProductSpace
noncomputable section
variable {p : PN}

/-- The inner products of the pairs `i, j` and `k, l` differ. -/
def farP (i j k l : ℕ) : Bool :=
  (fun u : Ball => gtQ pr bi u 1 10000 || gtQ pr bi (negB bi u) 1 10000) (ops.sub (bdot ops envNear 0 0 i j).v (bdot ops envNear 0 0 k l).v)

theorem farP_sound (h : Critical p) {i j k l : Fin 19} (e : farP i j k l = true) :
    ⟪conf p i, conf p j⟫ ≠ ⟪conf p k, conf p l⟫ := by
  intro z
  have H := fsub_sound (fenc_inner h i j) (fenc_inner h k l)
  rw [z, sub_self] at H
  rw [farP, Bool.or_eq_true] at e
  rcases e with e | e
  · have := gtQ_sound (by norm_num) e H
    norm_num at this
  · have := gtQ_sound (by norm_num) e (negB_sound H)
    norm_num at this

set_option maxRecDepth 100000 in
theorem frame_complete : ∀ i j : Fin 19, i ≠ j → farP i j 10 0 = false →
    ∀ k : Fin 19, i ≠ k → j ≠ k → farP i k 10 11 = false → farP j k 0 11 = false →
    ∃ q : Key, perm q 10 = i ∧ perm q 0 = j ∧ perm q 11 = k := by decide +kernel

private theorem codes : crd 0 0 = 2 ∧ crd 0 1 = 0 ∧ crd 11 0 = 0 ∧ crd 11 1 = 2 ∧ crd 10 0 = 0 ∧ crd 10 1 = 0 ∧ crd 10 2 = 2 := by decide

/-- The images of the points 10, 0, 11 determine a linear map. -/
theorem landmark_ext (p : PN) (R S : V ≃ₗᵢ[ℝ] V) (h0 : R (conf p 10) = S (conf p 10))
    (h1 : R (conf p 0) = S (conf p 0)) (h2 : R (conf p 11) = S (conf p 11)) : R = S := by
  have r0 : rR p 10 ≠ 0 := (rR_pos p 10).ne'
  have r1 : rR p 0 ≠ 0 := (rR_pos p 0).ne'
  have r2 : rR p 11 ≠ 0 := (rR_pos p 11).ne'
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := codes
  have z0 : cval p 0 = 0 := (one_mul _).trans Nat.cast_zero
  have z2 : cval p 2 = 1 := (one_mul _).trans Nat.cast_one
  have a0 : conf p 0 0 = rR p 0 := (conf_val p 0 0).trans (by rw [zR_cval]; change cval p (crd 0 0) * _ = _; rw [c1, z2, one_mul]; rfl)
  have a1 : conf p 0 1 = 0 := (conf_val p 0 1).trans (by rw [zR_cval]; change cval p (crd 0 1) * _ = _; rw [c2, z0, zero_mul])
  have b0 : conf p 11 0 = 0 := (conf_val p 11 0).trans (by rw [zR_cval]; change cval p (crd 11 0) * _ = _; rw [c3, z0, zero_mul])
  have b1 : conf p 11 1 = rR p 11 := (conf_val p 11 1).trans (by rw [zR_cval]; change cval p (crd 11 1) * _ = _; rw [c4, z2, one_mul]; rfl)
  have d0 : conf p 10 0 = 0 := (conf_val p 10 0).trans (by rw [zR_cval]; change cval p (crd 10 0) * _ = _; rw [c5, z0, zero_mul])
  have d1 : conf p 10 1 = 0 := (conf_val p 10 1).trans (by rw [zR_cval]; change cval p (crd 10 1) * _ = _; rw [c6, z0, zero_mul])
  have d2 : conf p 10 2 = rR p 10 := (conf_val p 10 2).trans (by rw [zR_cval]; change cval p (crd 10 2) * _ = _; rw [c7, z2, one_mul]; rfl)
  apply DFunLike.ext
  intro v
  have dec : v = (v 0 / rR p 0) • conf p 0 + (v 1 / rR p 11) • conf p 11 +
      ((v 2 - v 0 / rR p 0 * conf p 0 2 - v 1 / rR p 11 * conf p 11 2) / rR p 10) • conf p 10 := by
    apply ext3
    · show v 0 = _ * conf p 0 0 + _ * conf p 11 0 + _ * conf p 10 0
      rw [a0, b0, d0, div_mul_cancel₀ _ r1]; ring
    · show v 1 = _ * conf p 0 1 + _ * conf p 11 1 + _ * conf p 10 1
      rw [a1, b1, d1, div_mul_cancel₀ _ r2]; ring
    · show v 2 = _ * conf p 0 2 + _ * conf p 11 2 + _ * conf p 10 2
      rw [d2, div_mul_cancel₀ _ r0]; ring
  rw [dec]
  simp only [map_add, map_smul, h0, h1, h2]

/-- Every symmetry of the critical configuration is one of the four maps. -/
theorem sym_classified (h : Critical p) (R : V ≃ₗᵢ[ℝ] V)
    (hR : Set.range (R ∘ conf p) = Set.range (conf p)) : ∃ k, R = symMap k := by
  have hh (i : Fin 19) : ∃ l, R (conf p i) = conf p l := by
    have hm : R (conf p i) ∈ Set.range (conf p) := by rw [← hR]; exact ⟨i, rfl⟩
    obtain ⟨l, hl⟩ := hm
    exact ⟨l, hl.symm⟩
  choose σ hσ using hh
  have hs : Function.Injective σ := fun i j e =>
    h.admissible.1 (R.injective ((hσ i).trans ((congrArg (conf p) e).trans (hσ j).symm)))
  have g (i j : Fin 19) : farP (σ i) (σ j) i j = false := by
    rw [← Bool.not_eq_true]
    refine fun e => farP_sound h e ?_
    rw [← hσ, ← hσ, R.inner_map_map]
  obtain ⟨q, q0, q1, q2⟩ := frame_complete (σ 10) (σ 0) (hs.ne (by decide)) (g 10 0) (σ 11) (hs.ne (by decide)) (hs.ne (by decide))
    (g 10 11) (g 0 11)
  exact ⟨q, landmark_ext p _ _ ((hσ 10).trans (by rw [← q0]; exact (act p q 10).symm))
    ((hσ 0).trans (by rw [← q1]; exact (act p q 0).symm)) ((hσ 11).trans (by rw [← q2]; exact (act p q 11).symm))⟩

theorem sym_preserves (p : PN) (k : Key) : Set.range (symMap k ∘ conf p) = Set.range (conf p) := by
  have e : symMap k ∘ conf p = conf p ∘ perm k := funext (act p k)
  rw [e]
  exact (Finite.injective_iff_surjective.mp (perm_inj k)).range_comp _

theorem _root_.N19.Critical.symmetries (h : Critical p) (R : V ≃ₗᵢ[ℝ] V) :
    Set.range (R ∘ conf p) = Set.range (conf p) ↔ Symm4 R := by
  constructor
  · intro hR
    obtain ⟨⟨a, b⟩, rfl⟩ := sym_classified h R hR
    refine ⟨sg a, sg b, by cases a <;> simp [sg], by cases b <;> simp [sg], fun v => ⟨rfl, rfl, one_mul _⟩⟩
  · have key (a b : Bool) (hR : ∀ v : V, R v 0 = sg a * v 0 ∧ R v 1 = sg b * v 1 ∧ R v 2 = v 2) : R = symMap (a, b) :=
      DFunLike.ext _ _ fun v => ext3 (hR v).1 (hR v).2.1 ((hR v).2.2.trans (one_mul _).symm)
    rintro ⟨s, t, rfl | rfl, rfl | rfl, hR⟩
    · rw [key false false hR]; exact sym_preserves p _
    · rw [key false true hR]; exact sym_preserves p _
    · rw [key true false hR]; exact sym_preserves p _
    · rw [key true true hR]; exact sym_preserves p _

end
end N19.Ref
