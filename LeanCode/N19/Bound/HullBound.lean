import N19.Fan.Edge
import N19.Hull.PhysicalAngles
import N19.Interface
import CAP.Face.CubeReal

/-! # The one-hull inequality

Twice the energy of a minimizer is at least the sum of lower bounds for the faces of its hull, for the pairs that are no edges, and for a part that
is a function of all pairs, minus `2 π` times the weights of the angles. All functions are arbitrary; a certificate has to supply them. -/
noncomputable section
namespace N19.Hull
open Finset CaseGeometry
/-- the angle of `CAP.Face`, the same formula as `CaseGeometry.angle` -/
abbrev ang := CAP.Face.angle
open scoped RealInnerProductSpace

section Count
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → ι → ι → Prop} {E : ι → ι → Prop} [∀ x y z, Decidable (T x y z)]
  [∀ x y, Decidable (E x y)] {e : ι → ι → ℝ} {t : ι → ι → ι → ℝ}

/-- Sum over the two faces at an edge. -/
theorem sum_apex {y z a b : ι} (ab : a ≠ b) (h : ∀ x, T x y z ↔ x = a ∨ x = b) (f : ι → ℝ) :
    (∑ x, if T x y z then f x else 0) = f a + f b := by
  have : ∀ x, (if T x y z then f x else 0) = if x ∈ ({a, b} : Finset ι) then f x else 0 := fun x => by
    simp only [h x, mem_insert, mem_singleton]
  rw [sum_congr rfl fun x _ => this x, sum_ite_mem, univ_inter, sum_pair ab]
theorem sum_none {y z : ι} (h : ∀ x, ¬T x y z) (f : ι → ℝ) : (∑ x, if T x y z then f x else 0) = 0 :=
  sum_eq_zero fun x _ => if_neg (h x)

/-- `T x y z`: `x` is the apex over the edge `y z`. Transfers of the two faces at an edge have a sum of at most zero. -/
theorem count (hT : ∀ x y z, T x y z → E y z) (two : ∀ y z, E y z → ∃ a b, a ≠ b ∧ ∀ x, T x y z ↔ x = a ∨ x = b)
    (h1 : ∀ x x' y z, x ≠ x' → T x y z → T x' y z → t x y z + t x' y z ≤ 0) :
    (∑ x, ∑ y, ∑ z, if T x y z then e y z + t x y z else 0) ≤ 2 * ∑ y, ∑ z, if E y z then e y z else 0 := by
  have rot : ∀ f : ι → ι → ι → ℝ, (∑ x, ∑ y, ∑ z, f x y z) = ∑ y, ∑ z, ∑ x, f x y z := fun f => by
    rw [sum_comm]; exact sum_congr rfl fun y _ => sum_comm
  rw [rot, mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun z _ => ?_
  by_cases ed : E y z
  · obtain ⟨a, b, ab, h⟩ := two y z ed
    rw [sum_apex ab h, if_pos ed]
    have := h1 a b y z ab ((h a).mpr (.inl rfl)) ((h b).mpr (.inr rfl)); linarith
  · rw [sum_none fun x h => ed (hT x y z h), if_neg ed, mul_zero]
end Count

/-! ### Faces as sets -/
variable {Y : Config} (A : Faceted Y)

/-- The value of a face, from a function of a corner and the two others. -/
def fv (G : Label → Label → Label → ℝ) (t : Finset Label) : ℝ :=
  1 / 2 * ∑ x, ∑ y, ∑ z, if (x ∈ t ∧ y ∈ t ∧ z ∈ t) ∧ x ≠ y ∧ y ≠ z ∧ z ≠ x then G x y z else 0

theorem fv_three (G : Label → Label → Label → ℝ) (hG : ∀ x y z, G x y z = G x z y) {x y z : Label} (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z) :
    fv G {x, y, z} = G x y z + G y x z + G z x y := by
  have r : ∀ f : Label → ℝ, (∑ w, if w ∈ ({x, y, z} : Finset Label) then f w else 0) = f x + f y + f z := fun f => by
    rw [sum_ite_mem, univ_inter, sum_insert (by simp [xy, xz]), sum_pair yz, add_assoc]
  have s : ∀ a b c : Label, (if (a ∈ ({x, y, z} : Finset Label) ∧ b ∈ ({x, y, z} : Finset Label) ∧ c ∈ ({x, y, z} : Finset Label)) ∧ a ≠ b ∧ b ≠ c ∧ c ≠ a then G a b c else 0) =
      if a ∈ ({x, y, z} : Finset Label) then (if b ∈ ({x, y, z} : Finset Label) then (if c ∈ ({x, y, z} : Finset Label) then
        (if a ≠ b ∧ b ≠ c ∧ c ≠ a then G a b c else 0) else 0) else 0) else 0 := fun a b c => by
    by_cases h1 : a ∈ ({x, y, z} : Finset Label) <;> by_cases h2 : b ∈ ({x, y, z} : Finset Label) <;> by_cases h3 : c ∈ ({x, y, z} : Finset Label) <;>
      simp only [h1, h2, h3, true_and, false_and, and_false, if_true, if_false]
  unfold fv
  simp only [s]
  have pull : ∀ (P : Prop) [Decidable P] (f : Label → ℝ), (∑ w, if P then f w else 0) = if P then ∑ w, f w else 0 := fun P _ f => by
    split_ifs <;> simp
  simp only [pull, r]
  simp only [ne_eq, not_true_eq_false, false_and, and_false, if_false, xy, xy.symm, yz, yz.symm, xz, xz.symm, not_false_eq_true, and_true, if_true, add_zero, zero_add]
  rw [hG x z y, hG y z x, hG z y x]; ring

/-- The sum over all faces is a sum over ordered triples. -/
theorem sum_fv (fac : faces A.mask ⊆ A.tiles) (G : Label → Label → Label → ℝ) :
    ∑ t ∈ A.tiles, fv G t = 1 / 2 * ∑ x, ∑ y, ∑ z, if triangle A.mask x y z then G x y z else 0 := by
  unfold fv
  rw [← mul_sum, sum_comm]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  have key : ∀ t ∈ A.tiles, (x ∈ t ∧ y ∈ t ∧ z ∈ t) → x ≠ y ∧ y ≠ z ∧ z ≠ x → t = {x, y, z} := fun t ht m d => by
    symm
    refine eq_of_subset_of_card_le ?_ ?_
    · intro w hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl | rfl; exacts [m.1, m.2.1, m.2.2]
    · rw [A.tile_card ht, card_eq_three.mpr ⟨x, y, z, d.1, d.2.2.symm, d.2.1, rfl⟩]
  by_cases tr : triangle A.mask x y z
  · rw [if_pos tr]
    have mem := fac (triangle_in_faces A.mask_sym tr)
    have d : x ≠ y ∧ y ≠ z ∧ z ≠ x := ⟨tr.1, tr.2.1, tr.2.2.1⟩
    rw [sum_eq_single_of_mem _ mem fun t ht ne => if_neg fun h => ne (key t ht h.1 h.2)]
    rw [if_pos ⟨by simp, d⟩]
  · rw [if_neg tr]
    refine sum_eq_zero fun t ht => if_neg fun h => tr ?_
    have := key t ht h.1 h.2
    exact A.tile_triangle h.2.1 h.2.2.2.symm h.2.2.1 (this ▸ ht)

/-- The angles at a vertex, over ordered pairs. -/
theorem angle_pairs (hy : admissible Y) {h : ℝ} (hh : 0 ≤ h) (cap : Cap Y h) (fac : faces A.mask ⊆ A.tiles) (x : Label) :
    (∑ y, ∑ z, if triangle A.mask x y z then ang (product Y y z) (product Y x y) (product Y x z) else 0) = 4 * Real.pi := by
  have s : (∑ j, ∑ k, if j < k ∧ triangle A.mask x j k then ang (product Y j k) (product Y x j) (product Y x k) else 0) = 2 * Real.pi :=
    A.angle_sum hy hh cap fac x
  have ts : ∀ y z, triangle A.mask x y z → triangle A.mask x z y := fun y z t =>
    ⟨t.2.2.1.symm, t.2.1.symm, t.1.symm, (A.mask_sym ..).trans t.2.2.2.2.2, (A.mask_sym ..).trans t.2.2.2.2.1, (A.mask_sym ..).trans t.2.2.2.1⟩
  have as : ∀ y z, ang (product Y y z) (product Y x y) (product Y x z) = ang (product Y z y) (product Y x z) (product Y x y) := fun y z => by
    show Real.arccos _ = Real.arccos _
    rw [show product Y y z = product Y z y from real_inner_comm .., mul_comm (product Y x y), mul_comm (1 - product Y x y ^ 2)]
  have s' : (∑ y, ∑ z, if z < y ∧ triangle A.mask x y z then ang (product Y y z) (product Y x y) (product Y x z) else 0) = 2 * Real.pi := by
    rw [sum_comm, ← s]
    refine sum_congr rfl fun z _ => sum_congr rfl fun y _ => ?_
    rw [as y z]
    exact if_congr ⟨fun h => ⟨h.1, ts _ _ h.2⟩, fun h => ⟨h.1, ts _ _ h.2⟩⟩ rfl rfl
  have : (∑ y, ∑ z, if triangle A.mask x y z then ang (product Y y z) (product Y x y) (product Y x z) else 0) =
      (∑ y, ∑ z, if y < z ∧ triangle A.mask x y z then ang (product Y y z) (product Y x y) (product Y x z) else 0) +
      ∑ y, ∑ z, if z < y ∧ triangle A.mask x y z then ang (product Y y z) (product Y x y) (product Y x z) else 0 := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    by_cases t : triangle A.mask x y z
    · rcases lt_or_gt_of_ne t.2.1 with l | l
      · rw [if_pos t, if_pos ⟨l, t⟩, if_neg fun h => (lt_asymm l h.1), add_zero]
      · rw [if_pos t, if_neg fun h => (lt_asymm l h.1), if_pos ⟨l, t⟩, zero_add]
    · rw [if_neg t, if_neg fun h => t h.2, if_neg fun h => t h.2, add_zero]
  rw [this, s, s']; ring

theorem prod_symm (Y : Config) (i j : Label) : product Y i j = product Y j i := real_inner_comm ..

/-- `e y z`: remaining energy of a pair, `t x y z`: transfer from the edge `y z` to the face with the apex `x`, `w`: weights of the angles -/
def G (Y : Config) (e : Label → Label → ℝ) (t : Label → Label → Label → ℝ) (w : Label → ℝ) (x y z : Label) : ℝ :=
  e y z + t x y z + w x * ang (product Y y z) (product Y x y) (product Y x z)

open Classical in
/-- **One-hull inequality.** -/
theorem hull_abs (h15 : S15) (h19 : S19) {Y : Config} (hY : minimizes Y) (A : Faceted Y) {e : Label → Label → ℝ}
    {t : Label → Label → Label → ℝ} {w : Label → ℝ} {f : Finset Label → ℝ} {κ : Label → Label → ℝ} {E0 : ℝ} (es : ∀ y z, e y z = e z y)
    (ts : ∀ x y z, t x y z = t x z y) (ht : ∀ x x' y z, x ≠ x' → {y, z, x} ∈ A.tiles → {y, z, x'} ∈ A.tiles → t x y z + t x' y z ≤ 0)
    (hf : ∀ s ∈ A.tiles, ∃ x y z, s = {x, y, z} ∧ f s ≤ G Y e t w x y z + G Y e t w y x z + G Y e t w z x y)
    (hk : ∀ y z, y ≠ z → ¬A.Edge y z → κ y z ≤ e y z)
    (he : E0 ≤ ∑ i, ∑ j, if i ≠ j then ‖Y i - Y j‖⁻¹ - e i j else 0) :
    E0 + (∑ y, ∑ z, if y ≠ z ∧ ¬A.Edge y z then κ y z else 0) + ∑ s ∈ A.tiles, f s - 2 * Real.pi * ∑ v, w v ≤ 2 * energy Y := by
  have un := hY.1.2
  have cap' : Cap Y cap% := h19 Y hY
  have fac := h15 Y hY A
  have rot : ∀ x y z : Label, ({x, y, z} : Finset Label) = {y, z, x} := fun x y z => by ext; simp; tauto
  have tl : ∀ {x y z}, triangle A.mask x y z → {y, z, x} ∈ A.tiles := fun {x y z} t => rot x y z ▸ fac (triangle_in_faces A.mask_sym t)
  have gsym : ∀ x y z, G Y e t w x y z = G Y e t w x z y := fun x y z => by
    unfold G; rw [prod_symm Y y z, es y z, ts x y z, ang, CAP.Face.angle_swap]
  -- faces
  have F : ∑ s ∈ A.tiles, f s ≤ 1 / 2 * ∑ x, ∑ y, ∑ z, if triangle A.mask x y z then G Y e t w x y z else 0 := by
    rw [← sum_fv A fac]
    refine sum_le_sum fun s hs => ?_
    obtain ⟨x, y, z, rfl, h⟩ := hf s hs
    obtain ⟨a, b, c⟩ := tile_ne A hs
    rw [fv_three _ gsym a c b]
    exact h
  -- edges
  have K := count (T := fun x y z => triangle A.mask x y z) (E := fun y z => A.Edge y z) (e := e) (t := t)
    (fun x y z t => t.2.2.2.2.1)
    (fun y z ed => by
      obtain ⟨a, b, ab, h⟩ := card_eq_two.mp (A.two_incident hY.1 (by norm_num) cap' fac y z ed)
      refine ⟨a, b, ab, fun x => ?_⟩
      have : x ∈ (univ.filter fun k => triangle A.mask y z k) ↔ x = a ∨ x = b := by rw [h]; simp
      rw [← this, mem_filter]
      exact ⟨fun t => ⟨mem_univ _, t.2.1, t.2.2.1, t.1, t.2.2.2.2.1, t.2.2.2.2.2, t.2.2.2.1⟩, fun t => ⟨t.2.2.2.1, t.2.1, t.2.2.1, t.2.2.2.2.2.2, t.2.2.2.2.1, t.2.2.2.2.2.1⟩⟩)
    (fun x x' y z xx t t' => ht x x' y z xx (tl t) (tl t'))
  -- pairs that are no edges
  have N : (∑ y, ∑ z, if A.Edge y z then e y z else 0) + (∑ y, ∑ z, if y ≠ z ∧ ¬A.Edge y z then κ y z else 0) ≤ ∑ y, ∑ z, if y ≠ z then e y z else 0 := by
    simp only [← sum_add_distrib]
    refine sum_le_sum fun y _ => sum_le_sum fun z _ => ?_
    by_cases ed : A.Edge y z
    · have ne : y ≠ z := ((A.edge y z).mp ed).1
      rw [if_pos ed, if_pos ne, if_neg fun h => h.2 ed, add_zero]
    · by_cases n : y ≠ z
      · rw [if_neg ed, if_pos n, if_pos ⟨n, ed⟩, zero_add]; exact hk y z n ed
      · rw [if_neg ed, if_neg n, if_neg fun h => n h.1, zero_add]
  -- angles
  have An : (∑ x, ∑ y, ∑ z, if triangle A.mask x y z then w x * ang (product Y y z) (product Y x y) (product Y x z) else 0) = 4 * Real.pi * ∑ v, w v := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_comm, ← angle_pairs A hY.1 (by norm_num) cap' fac x, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun z _ => by rw [mul_ite, mul_zero]
  have Sp : (∑ x, ∑ y, ∑ z, if triangle A.mask x y z then G Y e t w x y z else 0) =
      (∑ x, ∑ y, ∑ z, if triangle A.mask x y z then e y z + t x y z else 0) +
      ∑ x, ∑ y, ∑ z, if triangle A.mask x y z then w x * ang (product Y y z) (product Y x y) (product Y x z) else 0 := by
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => by
      split_ifs
      · rfl
      · rw [add_zero]
  -- energy
  have En : (∑ y, ∑ z, if y ≠ z then e y z else 0) = 2 * energy Y - ∑ i, ∑ j, if i ≠ j then ‖Y i - Y j‖⁻¹ - e i j else 0 := by
    have d := sum_eq_diag_pairs (fun i j => ‖Y i - Y j‖⁻¹) fun i j => by rw [norm_sub_rev]
    simp only [sub_self, norm_zero, inv_zero, sum_const_zero, zero_add] at d
    rw [energy_eq_pairs, eq_sub_iff_add_eq, ← d]
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split_ifs with h
    · ring
    · rw [not_not.mp h]; simp
  rw [Sp, An] at F
  linarith
end N19.Hull
