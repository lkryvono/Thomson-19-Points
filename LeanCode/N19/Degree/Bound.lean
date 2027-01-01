import N19.Degree.Energy

/-! # The energy around a vertex of large degree: the sum over all triangles -/
noncomputable section
namespace N19.Deg
open Finset CAP.Face CAP.Face.K CaseGeometry N19.Hull N19.Lab CAP.Census
open scoped RealInnerProductSpace
attribute [local irreducible] CAP.Face.pk

/-- **The labels** by a vertex `P`: `n0` is the node that separates short and long neighbours. -/
structure Labd {Y : Config} (T : Tri Label) (L : List Nd) (n0 : ℕ) (P : Label) (lab : Label → ℕ) (Y' : Config := Y) : Prop where
  lt : ∀ v, lab v < 7
  z : ∀ v, lab v = 0 ↔ v = P
  nb : ∀ v, T.adj P v ↔ flg (lab v) = 1 ∨ flg (lab v) = 2
  short : ∀ v, flg (lab v) = 1 → InR L n0 50 (product Y P v)
  long : ∀ v, flg (lab v) = 2 → InR L 0 (min (n0 + 1) 50) (product Y P v)

/-! ### Counting triangles -/
section count
variable {Y : Config} {A : Faceted Y}
theorem tri_symm {x y z : Label} (t : triangle A.mask x y z) : triangle A.mask x z y :=
  ⟨t.2.2.1.symm, t.2.1.symm, t.1.symm, (A.mask_sym ..).trans t.2.2.2.2.2, (A.mask_sym ..).trans t.2.2.2.2.1, (A.mask_sym ..).trans t.2.2.2.1⟩
theorem tri_iff {x y z : Label} : triangle A.mask x y z ↔ triangle A.mask x z y := ⟨tri_symm, tri_symm⟩
theorem tri_rot {x y z : Label} : triangle A.mask x y z ↔ triangle A.mask y z x :=
  ⟨fun t => ⟨t.2.1, t.2.2.1, t.1, t.2.2.2.2.1, t.2.2.2.2.2, t.2.2.2.1⟩, fun t => ⟨t.2.2.1, t.1, t.2.1, t.2.2.2.2.2, t.2.2.2.1, t.2.2.2.2.1⟩⟩
open Classical in
/-- an edge has two triangles -/
theorem two_tri (h15 : S15) (h19 : S19) (hY : minimizes Y) (x y : Label) (c : ℝ) : (∑ z, if triangle A.mask x y z then c else 0) = if A.Edge x y then 2 * c else 0 := by
  have hy := hY.1
  have cap : ∀ n : V, ‖n‖ = 1 → ∃ i, cap% < inner ℝ n (Y i) := h19 Y hY
  have fac := h15 Y hY A
  have h0 : (0 : ℝ) ≤ cap% := by norm_num
  by_cases ed : A.Edge x y
  · rw [if_pos ed, ← sum_filter, sum_const, nsmul_eq_mul]
    have : (univ.filter fun k => triangle A.mask x y k).card = 2 := A.two_incident hy h0 cap fac x y ed
    rw [this]; norm_num
  · rw [if_neg ed]
    exact sum_eq_zero fun z _ => if_neg fun t => ed t.2.2.2.1
open Classical in
theorem deg_sum1 (x : Label) (c : ℝ) : (∑ y, if A.Edge x y then c else 0) = (A.atlas.nbr x).card * c := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, A.nbr_eq]
  congr 3
  ext z
  rw [mem_filter, A.neighbor_iff]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
open Classical in
/-- **The sum of a function of the corners over all triangles**: `h` for the sides, `a` for every corner, `b` for the triangles that contain `P`. -/
theorem corners (h15 : S15) (h19 : S19) (hY : minimizes Y) (h : Label → Label → ℝ) (a b : Label → ℝ) (P : Label) :
    (∑ t ∈ A.tiles, fv (fun x y z => h y z + a x + b x * ((if y = P then 1 else 0) + if z = P then 1 else 0)) t) =
      (∑ y, ∑ z, if A.Edge y z then h y z else 0) + ∑ x, ((A.atlas.nbr x).card * a x + 2 * if A.Edge x P then b x else 0) := by
  rw [sum_fv A (h15 Y hY A)]
  have e : ∀ x y z : Label, (if triangle A.mask x y z then h y z + a x + b x * ((if y = P then (1 : ℝ) else 0) + if z = P then 1 else 0) else 0) =
      (if triangle A.mask x y z then h y z else 0) + (if triangle A.mask x y z then a x else 0) + ((if y = P then (if triangle A.mask x y z then b x else 0) else 0) +
        if z = P then (if triangle A.mask x y z then b x else 0) else 0) := fun x y z => by split_ifs <;> ring
  simp only [e, sum_add_distrib]
  have s1 : (∑ x, ∑ y, ∑ z, if triangle A.mask x y z then h y z else 0) = 2 * ∑ y, ∑ z, if A.Edge y z then h y z else 0 := by
    have rot : (∑ x, ∑ y, ∑ z, if triangle A.mask x y z then h y z else 0) = ∑ y, ∑ z, ∑ x, if triangle A.mask x y z then h y z else 0 := by
      rw [sum_comm]; exact sum_congr rfl fun y _ => sum_comm
    rw [rot, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    have := two_tri (A := A) h15 h19 hY y z (h y z)
    rw [sum_congr rfl fun x _ => show (if triangle A.mask x y z then h y z else 0) = if triangle A.mask y z x then h y z else 0 from if_congr tri_rot rfl rfl, this]
    split_ifs <;> ring
  have s2 : (∑ x, ∑ y, ∑ z, if triangle A.mask x y z then a x else 0) = 2 * ∑ x, (A.atlas.nbr x).card * a x := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_congr rfl fun y _ => two_tri (A := A) h15 h19 hY x y (a x), deg_sum1]; ring
  have s4 : (∑ x, ∑ y, ∑ z, if z = P then (if triangle A.mask x y z then b x else 0) else 0) = ∑ x, 2 * if A.Edge x P then b x else 0 := by
    refine sum_congr rfl fun x _ => ?_
    rw [sum_congr rfl fun y _ => show (∑ z, if z = P then (if triangle A.mask x y z then b x else 0) else 0) = if triangle A.mask x P y then b x else 0 by
      rw [sum_ite_eq', if_pos (mem_univ _)]; exact if_congr tri_iff rfl rfl, two_tri (A := A) h15 h19 hY x P (b x)]
    split_ifs <;> ring
  have s3 : (∑ x, ∑ y, ∑ z, if y = P then (if triangle A.mask x y z then b x else 0) else 0) = ∑ x, 2 * if A.Edge x P then b x else 0 := by
    refine sum_congr rfl fun x _ => ?_
    have pull : ∀ y, (∑ z, if y = P then (if triangle A.mask x y z then b x else 0) else 0) = if y = P then ∑ z, (if triangle A.mask x y z then b x else 0) else 0 := fun y => by
      split_ifs <;> simp
    rw [sum_congr rfl fun y _ => pull y, sum_ite_eq', if_pos (mem_univ _), two_tri (A := A) h15 h19 hY x P (b x)]
    split_ifs <;> ring
  rw [s1, s2, s3, s4]
  ring
end count

/-- a triangle in the order of the labels -/
theorem sorted3 (lab : Label → ℕ) {S : Finset Label} (h : S.card = 3) : ∃ a b d, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ S = {a, b, d} ∧ lab a ≤ lab b ∧ lab b ≤ lab d := by
  obtain ⟨x, y, z, xy, xz, yz, rfl⟩ := card_eq_three.mp h
  have p1 : ({x, y, z} : Finset Label) = {x, z, y} := by ext; simp only [mem_insert, mem_singleton]; tauto
  have p2 : ({x, y, z} : Finset Label) = {y, x, z} := by ext; simp only [mem_insert, mem_singleton]; tauto
  have p3 : ({x, y, z} : Finset Label) = {y, z, x} := by ext; simp only [mem_insert, mem_singleton]; tauto
  have p4 : ({x, y, z} : Finset Label) = {z, x, y} := by ext; simp only [mem_insert, mem_singleton]; tauto
  have p5 : ({x, y, z} : Finset Label) = {z, y, x} := by ext; simp only [mem_insert, mem_singleton]; tauto
  rcases le_total (lab x) (lab y) with h1 | h1 <;> rcases le_total (lab y) (lab z) with h2 | h2 <;> rcases le_total (lab x) (lab z) with h3 | h3
  · exact ⟨x, y, z, xy, xz, yz, rfl, h1, h2⟩
  · exact ⟨x, y, z, xy, xz, yz, rfl, h1, h2⟩
  · exact ⟨x, z, y, xz, xy, yz.symm, p1, h3, h2⟩
  · exact ⟨z, x, y, xz.symm, yz.symm, xy, p4, h3, h1⟩
  · exact ⟨y, x, z, xy.symm, yz, xz, p2, h1, h3⟩
  · exact ⟨y, z, x, yz, xy.symm, xz.symm, p3, h2, h3⟩
  · exact ⟨z, y, x, yz.symm, xz.symm, xy.symm, p5, h2, h1⟩
  · exact ⟨z, y, x, yz.symm, xz.symm, xy.symm, p5, h2, h1⟩
end N19.Deg
