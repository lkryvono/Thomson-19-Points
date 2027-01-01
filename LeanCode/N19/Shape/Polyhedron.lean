import N19.Shape.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The polyhedron of the configuration

This file proves that the convex hull of `X(p)` has the 19 points of the configuration as vertices,
the 50 edges of the list `edges` and, as faces, the 32 triangles of the list `triangles` and the
rectangle of the list `rectangles` (`N19.Shape.polyhedron`). The proof uses only that the nine
parameters differ by at most `10⁻⁵` from the decimal numbers `p₁`.

1. The table `Z` contains the coordinates of the 19 points, multiplied by `1000` and rounded. The
   coordinates of `X(p)`, multiplied by `1000`, differ from it by at most `1` (`near`).
2. The orientation of four points `i`, `j`, `k`, `l` is the determinant of the differences
   `j - i`, `k - i`, `l - i`. The integer `lower i j k l` is computed from the table and is a lower
   bound for `10 ^ 9` times this number (`orient_pos`).
3. For each of the 32 triangles all other points lie on one side of its plane, so that it is a face.
   The four corners of the rectangle have the same height, and all other points are higher. Every
   edge and every point is the intersection of two of these 33 faces, and the sum of two supporting
   functions belongs to the intersection of two faces.
4. If `i` and `j` do not form an edge and are not opposite corners of the rectangle, then `j - i` is
   a combination with positive coefficients of three linearly independent differences `p - i`,
   `q - i`, `r - i`; the coefficients are quotients of orientations. So no face contains `i` and `j`.
   A face with two opposite corners of the rectangle contains the other two, since both pairs have
   the same sum, and no further point. Three points of which every two form an edge form one of the
   triangles, and there are no four points of which every two form an edge. So there are no other
   faces.

The facts about the table and about the lists are finite; the kernel evaluates them.
-/

noncomputable section

namespace N19.Shape

namespace Poly

/-! ## The table of the coordinates -/

/-- The coordinates of the 19 points, multiplied by `1000` and rounded. -/
def Z : Fin 19 → Fin 3 → ℤ :=
  ![![0, 0, 1000], ![384, 667, 638], ![384, -667, 638], ![-384, 667, 638], ![-384, -667, 638],
   ![841, 0, 540], ![-841, 0, 540], ![718, 693, -71], ![718, -693, -71], ![-718, 693, -71],
   ![-718, -693, -71], ![0, 980, -197], ![0, -980, -197], ![943, 0, -333], ![-943, 0, -333],
   ![382, 420, -823], ![382, -420, -823], ![-382, 420, -823], ![-382, -420, -823]]

/-- Bounds for `1 / √N`. -/
theorem inv_sqrt_bounds {N lo hi : ℝ} (hN : 0 < N) (hhi : 0 ≤ hi) (h1 : lo ^ 2 * N ≤ 1)
    (h2 : 1 ≤ hi ^ 2 * N) : lo ≤ (√N)⁻¹ ∧ (√N)⁻¹ ≤ hi := by
  rw [← Real.sqrt_inv]
  refine ⟨Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.2 ⟨hhi, ?_⟩⟩
  · rw [← one_div, le_div_iff₀ hN]
    exact h1
  · rw [← one_div, div_le_iff₀ hN]
    exact h2

/-- Bounds for a product of two numbers in intervals of nonnegative numbers. -/
theorem mul_bounds {r t r₀ r₁ t₀ t₁ : ℝ} (hr : r₀ ≤ r ∧ r ≤ r₁) (ht : t₀ ≤ t ∧ t ≤ t₁)
    (r0 : 0 ≤ r₀) (t0 : 0 ≤ t₀) : r₀ * t₀ ≤ r * t ∧ r * t ≤ r₁ * t₁ :=
  ⟨mul_le_mul hr.1 ht.1 t0 (r0.trans hr.1),
    mul_le_mul hr.2 ht.2 (t0.trans ht.1) (r0.trans (hr.1.trans hr.2))⟩

/-- Closes the two inequalities for a coordinate with the bounds `h` for its absolute value. -/
local macro "near_by " h:term : tactic =>
  `(tactic| exact ⟨by linarith only [And.left $h, And.right $h],
    by linarith only [And.left $h, And.right $h]⟩)

set_option maxHeartbeats 1000000 in
/-- The coordinates of `X(p)`, multiplied by `1000`, differ from the table by at most `1`. -/
theorem near {p : Fin 9 → ℝ} (hp : ∀ k, |p k - p₁ k| ≤ 1 / 10 ^ 5) (i : Fin 19) (k : Fin 3) :
    |1000 * X p i k - Z i k| ≤ 1 := by
  -- the absolute values of the nine parameters
  have h0 : 0.575617 ≤ p 0 ∧ p 0 ≤ 0.575637 := by
    have h := abs_le.1 (show |p 0 - 0.575627| ≤ 1 / 10 ^ 5 from hp 0)
    constructor <;> linarith [h.1, h.2]
  have h1 : 0.957047 ≤ p 1 ∧ p 1 ≤ 0.957067 := by
    have h := abs_le.1 (show |p 1 - 0.957057| ≤ 1 / 10 ^ 5 from hp 1)
    constructor <;> linarith [h.1, h.2]
  have h2 : 0.642068 ≤ p 2 ∧ p 2 ≤ 0.642088 := by
    have h := abs_le.1 (show |p 2 - 0.642078| ≤ 1 / 10 ^ 5 from hp 2)
    constructor <;> linarith [h.1, h.2]
  have h3 : 0.965646 ≤ p 3 ∧ p 3 ≤ 0.965666 := by
    have h := abs_le.1 (show |p 3 - 0.965656| ≤ 1 / 10 ^ 5 from hp 3)
    constructor <;> linarith [h.1, h.2]
  have h4 : 0.098576 ≤ -p 4 ∧ -p 4 ≤ 0.098596 := by
    have h := abs_le.1 (show |p 4 - (-0.098586)| ≤ 1 / 10 ^ 5 from hp 4)
    constructor <;> linarith [h.1, h.2]
  have h5 : 0.200607 ≤ -p 5 ∧ -p 5 ≤ 0.200627 := by
    have h := abs_le.1 (show |p 5 - (-0.200617)| ≤ 1 / 10 ^ 5 from hp 5)
    constructor <;> linarith [h.1, h.2]
  have h6 : 0.352828 ≤ -p 6 ∧ -p 6 ≤ 0.352848 := by
    have h := abs_le.1 (show |p 6 - (-0.352838)| ≤ 1 / 10 ^ 5 from hp 6)
    constructor <;> linarith [h.1, h.2]
  have h7 : 0.464047 ≤ p 7 ∧ p 7 ≤ 0.464067 := by
    have h := abs_le.1 (show |p 7 - 0.464057| ≤ 1 / 10 ^ 5 from hp 7)
    constructor <;> linarith [h.1, h.2]
  have h8 : 0.510635 ≤ p 8 ∧ p 8 ≤ 0.510655 := by
    have h := abs_le.1 (show |p 8 - 0.510645| ≤ 1 / 10 ^ 5 from hp 8)
    constructor <;> linarith [h.1, h.2]
  have s0 := mul_bounds h0 h0 (by norm_num) (by norm_num)
  have s1 := mul_bounds h1 h1 (by norm_num) (by norm_num)
  have s2 := mul_bounds h2 h2 (by norm_num) (by norm_num)
  have s3 := mul_bounds h3 h3 (by norm_num) (by norm_num)
  have s4 := mul_bounds h4 h4 (by norm_num) (by norm_num)
  have s5 := mul_bounds h5 h5 (by norm_num) (by norm_num)
  have s6 := mul_bounds h6 h6 (by norm_num) (by norm_num)
  have s7 := mul_bounds h7 h7 (by norm_num) (by norm_num)
  have s8 := mul_bounds h8 h8 (by norm_num) (by norm_num)
  -- the squares of the six lengths that depend on the parameters
  obtain ⟨A, hA⟩ : ∃ A, A = p 0 ^ 2 + 1 + p 1 ^ 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 1 + p 2 ^ 2 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = 1 + p 3 ^ 2 + p 4 ^ 2 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = 1 + p 5 ^ 2 := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = 1 + p 6 ^ 2 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = p 7 ^ 2 + p 8 ^ 2 + 1 := ⟨_, rfl⟩
  have A1 : p 0 ^ 2 + 1 + p 1 ^ 2 = A := hA.symm
  have B1 : 1 + p 2 ^ 2 = B := hB.symm
  have C1 : 1 + p 3 ^ 2 + p 4 ^ 2 = C := hC.symm
  have D1 : 1 + p 5 ^ 2 = D := hD.symm
  have F1 : 1 + p 6 ^ 2 = F := hF.symm
  have G1 : p 7 ^ 2 + p 8 ^ 2 + 1 = G := hG.symm
  have A2 : 2.2472 ≤ A ∧ A ≤ 2.2474 := by
    rw [hA]; constructor <;> linarith [s0.1, s0.2, s1.1, s1.2]
  have B2 : 1.4122 ≤ B ∧ B ≤ 1.4123 := by
    rw [hB]; constructor <;> linarith [s2.1, s2.2]
  have C2 : 1.9421 ≤ C ∧ C ≤ 1.9423 := by
    rw [hC]; constructor <;> linarith [s3.1, s3.2, s4.1, s4.2]
  have D2 : 1.0402 ≤ D ∧ D ≤ 1.0403 := by
    rw [hD]; constructor <;> linarith [s5.1, s5.2]
  have F2 : 1.1244 ≤ F ∧ F ≤ 1.1246 := by
    rw [hF]; constructor <;> linarith [s6.1, s6.2]
  have G2 : 1.4760 ≤ G ∧ G ≤ 1.4762 := by
    rw [hG]; constructor <;> linarith [s7.1, s7.2, s8.1, s8.2]
  -- the reciprocal lengths, and the coordinates that depend on the parameters
  have lA := inv_sqrt_bounds (N := A) (lo := 0.6670) (hi := 0.6671) (by linarith [A2.1])
    (by norm_num) (by linarith [A2.2]) (by linarith [A2.1])
  have lB := inv_sqrt_bounds (N := B) (lo := 0.8414) (hi := 0.8415) (by linarith [B2.1])
    (by norm_num) (by linarith [B2.2]) (by linarith [B2.1])
  have lC := inv_sqrt_bounds (N := C) (lo := 0.7175) (hi := 0.7176) (by linarith [C2.1])
    (by norm_num) (by linarith [C2.2]) (by linarith [C2.1])
  have lD := inv_sqrt_bounds (N := D) (lo := 0.9804) (hi := 0.9805) (by linarith [D2.1])
    (by norm_num) (by linarith [D2.2]) (by linarith [D2.1])
  have lF := inv_sqrt_bounds (N := F) (lo := 0.9429) (hi := 0.9431) (by linarith [F2.1])
    (by norm_num) (by linarith [F2.2]) (by linarith [F2.1])
  have lG := inv_sqrt_bounds (N := G) (lo := 0.8230) (hi := 0.8232) (by linarith [G2.1])
    (by norm_num) (by linarith [G2.2]) (by linarith [G2.1])
  have c0 := mul_bounds lA h0 (by norm_num) (by norm_num)
  have c1 := mul_bounds lA h1 (by norm_num) (by norm_num)
  have c2 := mul_bounds lB h2 (by norm_num) (by norm_num)
  have c3 := mul_bounds lC h3 (by norm_num) (by norm_num)
  have c4 := mul_bounds lC h4 (by norm_num) (by norm_num)
  have c5 := mul_bounds lD h5 (by norm_num) (by norm_num)
  have c6 := mul_bounds lF h6 (by norm_num) (by norm_num)
  have c7 := mul_bounds lG h7 (by norm_num) (by norm_num)
  have c8 := mul_bounds lG h8 (by norm_num) (by norm_num)
  clear s0 s1 s2 s3 s4 s5 s6 s7 s8 hA hB hC hD hF hG A2 B2 C2 D2 F2 G2
    h0 h1 h2 h3 h4 h5 h6 h7 h8 hp
  norm_num at lA lB lC lD lF lG c0 c1 c2 c3 c4 c5 c6 c7 c8
  rw [abs_le]
  fin_cases i <;> fin_cases k <;>
    simp [X, direction, Z, A1, B1, C1, D1, F1, G1]
  -- the coordinates that are not constant, in the order of the points
  iterate 4
    · near_by c0
    · near_by lA
    · near_by c1
  iterate 2
    · near_by lB
    · near_by c2
  iterate 4
    · near_by lC
    · near_by c3
    · near_by c4
  iterate 2
    · near_by lD
    · near_by c5
  iterate 2
    · near_by lF
    · near_by c6
  iterate 4
    · near_by c7
    · near_by c8
    · near_by lG

/-! ## Orientations -/

/-- The determinant of the matrix with the rows `(x₀, x₁, x₂)`, `(y₀, y₁, y₂)`, `(z₀, z₁, z₂)`. -/
def det (x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ z₂ : ℝ) : ℝ :=
  x₀ * y₁ * z₂ + x₁ * y₂ * z₀ + x₂ * y₀ * z₁ +
    -x₀ * y₂ * z₁ + -x₁ * y₀ * z₂ + -x₂ * y₁ * z₀

/-- The orientation of the points `i`, `j`, `k`, `l` of `P`. -/
def orient (P : Fin 19 → Point) (i j k l : Fin 19) : ℝ :=
  det (P j 0 - P i 0) (P j 1 - P i 1) (P j 2 - P i 2) (P k 0 - P i 0) (P k 1 - P i 1)
    (P k 2 - P i 2) (P l 0 - P i 0) (P l 1 - P i 1) (P l 2 - P i 2)

/-- A lower bound for a product of three real numbers that differ from the integers `x`, `y`, `z` by
at most `2`. -/
def lowerProd (x y z : ℤ) : ℤ :=
  x * y * z - ((x.natAbs + 2) * (y.natAbs + 2) * (z.natAbs + 2) - x.natAbs * y.natAbs * z.natAbs)

/-- A lower bound for the determinant of a real matrix whose entries differ from the given integers
by at most `2`. -/
def lowerDet (x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ z₂ : ℤ) : ℤ :=
  lowerProd x₀ y₁ z₂ + lowerProd x₁ y₂ z₀ + lowerProd x₂ y₀ z₁ +
    lowerProd (-x₀) y₂ z₁ + lowerProd (-x₁) y₀ z₂ + lowerProd (-x₂) y₁ z₀

/-- The table `Z` as one natural number, whose digits in base `4096` are the numbers
`Z i k + 1000`. -/
def packed : ℕ :=
  (List.finRange 19).foldr (fun i m => (List.finRange 3).foldr
    (fun k m => 4096 * m + (Z i k + 1000).toNat) m) 0

/-- The entry `Z i k` of the table, read from the number `packed`. -/
def coord (i : Fin 19) (k : Fin 3) : ℤ :=
  ((packed / 2 ^ (12 * (3 * i.val + k.val)) % 4096 : ℕ) : ℤ) - 1000

theorem coord_eq : ∀ i k, coord i k = Z i k := by
  decide +kernel

/-- A lower bound for `10 ^ 9` times the orientation of the points `i`, `j`, `k`, `l`, from the
table. -/
def lower (i j k l : Fin 19) : ℤ :=
  lowerDet (coord j 0 - coord i 0) (coord j 1 - coord i 1) (coord j 2 - coord i 2)
    (coord k 0 - coord i 0) (coord k 1 - coord i 1) (coord k 2 - coord i 2)
    (coord l 0 - coord i 0) (coord l 1 - coord i 1) (coord l 2 - coord i 2)

theorem lowerProd_le {u v w : ℝ} {x y z : ℤ} (hu : |u - x| ≤ 2) (hv : |v - y| ≤ 2)
    (hw : |w - z| ≤ 2) : (lowerProd x y z : ℝ) ≤ u * v * w := by
  have v1 : |v| ≤ |(y : ℝ)| + 2 := by linarith [abs_sub_abs_le_abs_sub v y]
  have w1 : |w| ≤ |(z : ℝ)| + 2 := by linarith [abs_sub_abs_le_abs_sub w z]
  have key : |u * v * w - x * y * z| ≤ (|(x : ℝ)| + 2) * (|(y : ℝ)| + 2) * (|(z : ℝ)| + 2) -
      |(x : ℝ)| * |(y : ℝ)| * |(z : ℝ)| := by
    calc |u * v * w - x * y * z|
        = |(u - x) * v * w + x * (v - y) * w + x * y * (w - z)| := by congr 1; ring
      _ ≤ |(u - x) * v * w| + |x * (v - y) * w| + |x * y * (w - z)| := abs_add_three _ _ _
      _ = |u - x| * |v| * |w| + |(x : ℝ)| * |v - y| * |w| + |(x : ℝ)| * |(y : ℝ)| * |w - z| := by
        simp only [abs_mul]
      _ ≤ 2 * (|(y : ℝ)| + 2) * (|(z : ℝ)| + 2) + |(x : ℝ)| * 2 * (|(z : ℝ)| + 2) +
          |(x : ℝ)| * |(y : ℝ)| * 2 := by gcongr
      _ = _ := by ring
  have h := (abs_le.1 key).1
  simp only [lowerProd, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_ofNat,
    Nat.cast_natAbs, Int.cast_abs, Int.cast_id]
  linarith

/-- If the lower bound from the table is positive, then the orientation is positive. -/
theorem orient_pos {P : Fin 19 → Point} (hP : ∀ i k, |1000 * P i k - Z i k| ≤ 1) {i j k l : Fin 19}
    (h : 0 < lower i j k l) : 0 < orient P i j k l := by
  have e : ∀ p m, |(1000 * P p m - 1000 * P i m) - ((Z p m - Z i m : ℤ) : ℝ)| ≤ 2 := by
    intro p m
    have h1 := abs_le.1 (hP p m)
    have h2 := abs_le.1 (hP i m)
    rw [Int.cast_sub, abs_le]
    constructor <;> linarith
  have e' : ∀ p m, |-(1000 * P p m - 1000 * P i m) - ((-(Z p m - Z i m) : ℤ) : ℝ)| ≤ 2 := by
    intro p m
    rw [Int.cast_neg, ← neg_sub', abs_neg]
    exact e p m
  have h0 : (0 : ℝ) < lower i j k l := by exact_mod_cast h
  have t1 := lowerProd_le (e j 0) (e k 1) (e l 2)
  have t2 := lowerProd_le (e j 1) (e k 2) (e l 0)
  have t3 := lowerProd_le (e j 2) (e k 0) (e l 1)
  have t4 := lowerProd_le (e' j 0) (e k 2) (e l 1)
  have t5 := lowerProd_le (e' j 1) (e k 0) (e l 2)
  have t6 := lowerProd_le (e' j 2) (e k 1) (e l 0)
  simp only [lower, lowerDet, coord_eq] at h0
  push_cast only [Int.cast_add] at h0
  have h1 : 0 < 1000 ^ 3 * orient P i j k l := by
    refine h0.trans_le ?_
    rw [orient, det]
    linarith
  exact (mul_pos_iff_of_pos_left (by norm_num)).1 h1

/-! ## Faces of a general family of 19 points -/

theorem inner_eq (u p : Point) : inner ℝ u p = u 0 * p 0 + u 1 * p 1 + u 2 * p 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

/-- The normal vector `(P k - P i) × (P j - P i)` of the plane of the points `i`, `j`, `k`. -/
def normal (P : Fin 19 → Point) (i j k : Fin 19) : Point :=
  !₂[(P k 1 - P i 1) * (P j 2 - P i 2) - (P k 2 - P i 2) * (P j 1 - P i 1),
    (P k 2 - P i 2) * (P j 0 - P i 0) - (P k 0 - P i 0) * (P j 2 - P i 2),
    (P k 0 - P i 0) * (P j 1 - P i 1) - (P k 1 - P i 1) * (P j 0 - P i 0)]

theorem inner_normal (P : Fin 19 → Point) (i j k l : Fin 19) :
    inner ℝ (normal P i j k) (P l) = inner ℝ (normal P i j k) (P i) - orient P i j k l := by
  rw [inner_eq, inner_eq, orient, det]
  simp only [normal, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- If all other points lie on the positive side of the plane of `i`, `j`, `k`, then `i`, `j`, `k`
form a face. -/
theorem isFace_of_orient {P : Fin 19 → Point} {i j k : Fin 19}
    (h : ∀ l, l = i ∨ l = j ∨ l = k ∨ 0 < orient P i j k l) (ho : ∃ l, 0 < orient P i j k l) :
    IsFace P {i, j, k} := by
  have z1 : orient P i j k i = 0 := by rw [orient, det]; ring
  have z2 : orient P i j k j = 0 := by rw [orient, det]; ring
  have z3 : orient P i j k k = 0 := by rw [orient, det]; ring
  refine ⟨⟨i, by simp⟩, normal P i j k, inner ℝ (normal P i j k) (P i), ?_, fun l => ?_⟩
  · intro hu
    obtain ⟨l, hl⟩ := ho
    have e := inner_normal P i j k l
    rw [hu, inner_zero_left, inner_zero_left] at e
    linarith
  · rw [inner_normal P i j k l]
    have hm : l ∈ ({i, j, k} : Set (Fin 19)) ↔ l = i ∨ l = j ∨ l = k := by simp
    rw [hm]
    rcases h l with rfl | rfl | rfl | hl
    · simp [z1]
    · simp [z2]
    · simp [z3]
    · refine ⟨by linarith, iff_of_false (by linarith) ?_⟩
      rintro (rfl | rfl | rfl) <;> linarith

/-- The intersection of two faces, if it is not empty, is a face: the sum of two supporting
functions supports it. -/
theorem isFace_inter {P : Fin 19 → Point} {S T : Set (Fin 19)} (hS : IsFace P S) (hT : IsFace P T)
    (hne : (S ∩ T).Nonempty) (hu : ∃ i, i ∉ S) : IsFace P (S ∩ T) := by
  obtain ⟨-, u, c, -, h⟩ := hS
  obtain ⟨-, v, d, -, h'⟩ := hT
  refine ⟨hne, u + v, c + d, ?_, fun i => ?_⟩
  · intro h0
    obtain ⟨m, hm, hm'⟩ := hne
    obtain ⟨i, hi⟩ := hu
    have e : ∀ l, inner ℝ u (P l) + inner ℝ v (P l) = 0 := fun l => by
      rw [← inner_add_left, h0, inner_zero_left]
    have e1 := e m
    rw [(h m).2.2 hm, (h' m).2.2 hm'] at e1
    exact hi ((h i).2.1 (le_antisymm (h i).1 (by linarith [e i, (h' i).1])))
  · rw [inner_add_left, Set.mem_inter_iff, ← (h i).2, ← (h' i).2]
    have h1 := (h i).1
    have h2 := (h' i).1
    exact ⟨by linarith, fun e => ⟨by linarith, by linarith⟩, fun e => by rw [e.1, e.2]⟩

/-- If `j - i` is a combination with positive coefficients of the three linearly independent
differences `p - i`, `q - i`, `r - i`, then no face contains `i` and `j`. -/
theorem not_mem_of_orient {P : Fin 19 → Point} {i j p q r : Fin 19} (h0 : 0 < orient P i p q r)
    (h1 : 0 < orient P i j q r) (h2 : 0 < orient P i p j r) (h3 : 0 < orient P i p q j)
    {S : Set (Fin 19)} (hS : IsFace P S) (hi : i ∈ S) (hj : j ∈ S) : False := by
  obtain ⟨-, u, c, hu, h⟩ := hS
  have ei := (h i).2.2 hi
  have ej := (h j).2.2 hj
  have up := (h p).1
  have uq := (h q).1
  have ur := (h r).1
  rw [← ei] at ej up uq ur
  rw [inner_eq, inner_eq] at ej up uq ur
  -- Cramer's rule
  have cr : orient P i j q r * ((u 0 * P i 0 + u 1 * P i 1 + u 2 * P i 2) -
        (u 0 * P p 0 + u 1 * P p 1 + u 2 * P p 2)) +
      orient P i p j r * ((u 0 * P i 0 + u 1 * P i 1 + u 2 * P i 2) -
        (u 0 * P q 0 + u 1 * P q 1 + u 2 * P q 2)) +
      orient P i p q j * ((u 0 * P i 0 + u 1 * P i 1 + u 2 * P i 2) -
        (u 0 * P r 0 + u 1 * P r 1 + u 2 * P r 2)) = 0 := by
    have e : orient P i p q r * ((u 0 * P i 0 + u 1 * P i 1 + u 2 * P i 2) -
        (u 0 * P j 0 + u 1 * P j 1 + u 2 * P j 2)) = 0 := by rw [ej]; ring
    rw [← e]
    simp only [orient, det]
    ring
  have t1 := mul_nonneg h1.le (sub_nonneg.2 up)
  have t2 := mul_nonneg h2.le (sub_nonneg.2 uq)
  have t3 := mul_nonneg h3.le (sub_nonneg.2 ur)
  rw [add_eq_zero_iff_of_nonneg (add_nonneg t1 t2) t3, add_eq_zero_iff_of_nonneg t1 t2] at cr
  have z1 := (mul_eq_zero.1 cr.1.1).resolve_left h1.ne'
  have z2 := (mul_eq_zero.1 cr.1.2).resolve_left h2.ne'
  have z3 := (mul_eq_zero.1 cr.2).resolve_left h3.ne'
  -- the vector `u` is orthogonal to three linearly independent vectors
  refine hu ?_
  have k0 : orient P i p q r * u 0 = 0 := by
    rw [orient, det]
    linear_combination
      -((P q 1 - P i 1) * (P r 2 - P i 2) - (P q 2 - P i 2) * (P r 1 - P i 1)) * z1
      - ((P r 1 - P i 1) * (P p 2 - P i 2) - (P r 2 - P i 2) * (P p 1 - P i 1)) * z2
      - ((P p 1 - P i 1) * (P q 2 - P i 2) - (P p 2 - P i 2) * (P q 1 - P i 1)) * z3
  have k1 : orient P i p q r * u 1 = 0 := by
    rw [orient, det]
    linear_combination
      -((P q 2 - P i 2) * (P r 0 - P i 0) - (P q 0 - P i 0) * (P r 2 - P i 2)) * z1
      - ((P r 2 - P i 2) * (P p 0 - P i 0) - (P r 0 - P i 0) * (P p 2 - P i 2)) * z2
      - ((P p 2 - P i 2) * (P q 0 - P i 0) - (P p 0 - P i 0) * (P q 2 - P i 2)) * z3
  have k2 : orient P i p q r * u 2 = 0 := by
    rw [orient, det]
    linear_combination
      -((P q 0 - P i 0) * (P r 1 - P i 1) - (P q 1 - P i 1) * (P r 0 - P i 0)) * z1
      - ((P r 0 - P i 0) * (P p 1 - P i 1) - (P r 1 - P i 1) * (P p 0 - P i 0)) * z2
      - ((P p 0 - P i 0) * (P q 1 - P i 1) - (P p 1 - P i 1) * (P q 0 - P i 0)) * z3
  ext m
  fin_cases m
  · exact (mul_eq_zero.1 k0).resolve_left h0.ne'
  · exact (mul_eq_zero.1 k1).resolve_left h0.ne'
  · exact (mul_eq_zero.1 k2).resolve_left h0.ne'

/-! ## The finite facts about the table and the lists

The lists `edges` and `triangles` are coded by natural numbers, so that the kernel finds out quickly
whether a pair or a triple belongs to them. -/

/-- The number with the binary digit `1` at the places in the list `w`. -/
def bits (w : List ℕ) : ℕ := w.foldr (fun j m => 2 ^ j ||| m) 0

theorem testBit_bits (w : List ℕ) (j : ℕ) : (bits w).testBit j = true ↔ j ∈ w := by
  induction w with
  | nil => simp [bits]
  | cons i w ih =>
    change (2 ^ i ||| bits w).testBit j = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_iff,
      List.mem_cons, eq_comm]

/-- The list `edges` as a number: the pair `(i, j)` has the place `19 i + j`. -/
def edgeBits : ℕ := bits (edges.map fun e => 19 * e.1.val + e.2.val)

/-- The list `triangles` as a number: the triple `(i, j, k)` has the place `361 i + 19 j + k`. -/
def triangleBits : ℕ := bits (triangles.map fun t => 361 * t.1.val + 19 * t.2.1.val + t.2.2.val)

/-- The pair `(i, j)` belongs to the list `edges`. -/
def isEdge (i j : Fin 19) : Bool := edgeBits.testBit (19 * i.val + j.val)

/-- The triple `(i, j, k)` belongs to the list `triangles`. -/
def isTriangle (i j k : Fin 19) : Bool :=
  triangleBits.testBit (361 * i.val + 19 * j.val + k.val)

theorem isEdge_iff (i j : Fin 19) : isEdge i j = true ↔ (i, j) ∈ edges := by
  rw [isEdge, edgeBits, testBit_bits, List.mem_map]
  constructor
  · rintro ⟨⟨p, q⟩, h, e⟩
    have e' : 19 * p.val + q.val = 19 * i.val + j.val := e
    obtain rfl : p = i := Fin.ext (by omega)
    obtain rfl : q = j := Fin.ext (by omega)
    exact h
  · exact fun h => ⟨_, h, rfl⟩

theorem isTriangle_iff (i j k : Fin 19) : isTriangle i j k = true ↔ (i, j, k) ∈ triangles := by
  rw [isTriangle, triangleBits, testBit_bits, List.mem_map]
  constructor
  · rintro ⟨⟨p, q, r⟩, h, e⟩
    have e' : 361 * p.val + 19 * q.val + r.val = 361 * i.val + 19 * j.val + k.val := e
    obtain rfl : p = i := Fin.ext (by omega)
    obtain rfl : q = j := Fin.ext (by omega)
    obtain rfl : r = k := Fin.ext (by omega)
    exact h
  · exact fun h => ⟨_, h, rfl⟩

/-- The three corners of the triangle `t` as a number. -/
def corners (t : Fin 19 × Fin 19 × Fin 19) : ℕ := bits [t.1.val, t.2.1.val, t.2.2.val]

theorem mem_corners (t : Fin 19 × Fin 19 × Fin 19) (l : Fin 19) :
    (corners t).testBit l.val = true ↔ l = t.1 ∨ l = t.2.1 ∨ l = t.2.2 := by
  rw [corners, testBit_bits]
  simp [Fin.ext_iff]

/-- The integer `z` is positive. -/
def isPositive : ℤ → Bool
  | .ofNat n => Nat.blt 0 n
  | .negSucc _ => false

theorem isPositive_iff (z : ℤ) : isPositive z = true ↔ 0 < z := by
  cases z with
  | ofNat n => simp [isPositive]
  | negSucc n => simp [isPositive]

/-- The labels `0, …, 18`. -/
def labels : List (Fin 19) := List.finRange 19

/-- For each of the 32 triangles all other points lie on one side of its plane. -/
theorem triangle_side : ∀ t ∈ triangles,
    (∀ l : Fin 19, (corners t).testBit l = true ∨ 0 < lower t.1 t.2.1 t.2.2 l) ∨
      (∀ l : Fin 19, (corners t).testBit l = true ∨ 0 < lower t.1 t.2.2 t.2.1 l) := by
  have h : (triangles.all fun t =>
      (labels.all fun l => (corners t).testBit l || isPositive (lower t.1 t.2.1 t.2.2 l)) ||
        labels.all fun l => (corners t).testBit l || isPositive (lower t.1 t.2.2 t.2.1 l)) =
      true := by
    decide +kernel
  simpa only [List.all_eq_true, Bool.or_eq_true, isPositive_iff, labels, List.mem_finRange,
    true_imp_iff] using h

/-- The number of the rectangle: the binary digits at the places of its four corners. -/
def rect : ℕ := bits [15, 16, 17, 18]

/-- The 33 faces with at least three corners, as numbers. -/
def faces : List ℕ := triangles.map corners ++ [rect]

/-- Every one of these faces leaves out one of the points. -/
theorem face_other : ∀ m ∈ faces, ∃ l : Fin 19, m.testBit l = false := by
  have h : (faces.all fun m => labels.any fun l => !m.testBit l) = true := by
    decide +kernel
  simpa only [List.all_eq_true, List.any_eq_true, Bool.not_eq_true', labels, List.mem_finRange,
    true_and] using h

/-- Every triangle leaves out one of the points. -/
theorem triangle_other (t : Fin 19 × Fin 19 × Fin 19) (ht : t ∈ triangles) :
    ∃ l : Fin 19, (corners t).testBit l = false :=
  face_other _ (List.mem_append_left _ (List.mem_map.2 ⟨t, ht, rfl⟩))

/-- Every edge is the intersection of two of the faces. -/
theorem edge_inter : ∀ e ∈ edges, ∃ s ∈ faces, ∃ t ∈ faces,
    s &&& t = bits [e.1.val, e.2.val] := by
  have h : (edges.all fun e => faces.any fun s =>
      Nat.beq (s &&& bits [e.1.val, e.2.val]) (bits [e.1.val, e.2.val]) &&
        faces.any fun t => Nat.beq (s &&& t) (bits [e.1.val, e.2.val])) =
      true := by
    decide +kernel
  simp only [List.all_eq_true, List.any_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
  intro e he
  obtain ⟨s, hs, -, t, ht, h1⟩ := h e he
  exact ⟨s, hs, t, ht, h1⟩

/-- Every point is the intersection of two of the faces. -/
theorem vertex_inter : ∀ i : Fin 19, ∃ s ∈ faces, ∃ t ∈ faces,
    s &&& t = bits [i.val] := by
  have h : (labels.all fun i => faces.any fun s => faces.any fun t =>
      Nat.beq (s &&& t) (bits [i.val])) = true := by
    decide +kernel
  simpa only [List.all_eq_true, List.any_eq_true, Nat.beq_eq, labels, List.mem_finRange,
    true_imp_iff] using h

/-- The points that form an edge with the point `i`, in their cyclic order around `i`. -/
def neighbours : Fin 19 → List (Fin 19) :=
  ![[1, 3, 6, 4, 2, 5], [0, 3, 11, 7, 5], [0, 4, 12, 8, 5], [0, 1, 11, 9, 6], [0, 2, 12, 10, 6],
   [0, 1, 7, 13, 8, 2], [0, 3, 9, 14, 10, 4], [1, 5, 13, 15, 11], [2, 5, 13, 16, 12],
   [3, 6, 14, 17, 11], [4, 6, 14, 18, 12], [1, 3, 9, 17, 15, 7], [2, 4, 10, 18, 16, 8],
   [5, 7, 15, 16, 8], [6, 9, 17, 18, 10], [7, 11, 17, 16, 13], [8, 12, 18, 15, 13],
   [9, 11, 15, 18, 14], [10, 12, 16, 17, 14]]

/-- `i < j` are opposite corners of the rectangle. -/
def isDiagonal (i j : Fin 19) : Bool :=
  (Nat.beq i.val 15 && Nat.beq j.val 18) || (Nat.beq i.val 16 && Nat.beq j.val 17)

/-- If `i < j` do not form an edge and are not opposite corners of the rectangle, then `j - i` is a
combination with positive coefficients of the differences `p - i`, `q - i`, `r - i` for three
neighbours `p`, `q`, `r` of `i`. -/
theorem not_edge : ∀ i j : Fin 19, i < j → isEdge i j = true ∨ isDiagonal i j = true ∨
    ∃ p q r, 0 < lower i p q r ∧ 0 < lower i j q r ∧ 0 < lower i p j r ∧ 0 < lower i p q j := by
  have h : (labels.all fun i => labels.all fun j => !Nat.blt i j || (isEdge i j || (isDiagonal i j ||
      (neighbours i).any fun p => (neighbours i).any fun q => isPositive (lower i p q j) &&
        (neighbours i).any fun r => isPositive (lower i j q r) && (isPositive (lower i p j r) &&
          isPositive (lower i p q r))))) = true := by
    decide +kernel
  simp only [List.all_eq_true, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
    isPositive_iff, labels, List.mem_finRange, true_imp_iff] at h
  intro i j hij
  rcases h i j with h | h | h | ⟨p, -, q, -, h3, r, -, h1, h2, h0⟩
  · rw [Bool.not_eq_true', ← Bool.not_eq_true, Nat.blt_eq] at h
    exact absurd hij h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨p, q, r, h0, h1, h2, h3⟩)

/-- Every point that is no corner of the rectangle is separated from one of its corners. -/
theorem rect_far : ∀ l : Fin 19, rect.testBit l = true ∨ ∃ i : Fin 19, rect.testBit i = true ∧
    ∃ p q r, 0 < lower i p q r ∧ 0 < lower i l q r ∧ 0 < lower i p l r ∧ 0 < lower i p q l := by
  have h : (labels.all fun l => rect.testBit l || labels.any fun i => rect.testBit i &&
      ((neighbours i).any fun p => (neighbours i).any fun q => isPositive (lower i p q l) &&
        (neighbours i).any fun r => isPositive (lower i l q r) && (isPositive (lower i p l r) &&
          isPositive (lower i p q r)))) = true := by
    decide +kernel
  simp only [List.all_eq_true, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
    isPositive_iff, labels, List.mem_finRange, true_imp_iff, true_and] at h
  intro l
  rcases h l with h | ⟨i, hi, p, -, q, -, h3, r, -, h1, h2, h0⟩
  · exact Or.inl h
  · exact Or.inr ⟨i, hi, p, q, r, h0, h1, h2, h3⟩

/-- The points that are no corner of the rectangle are higher than the rectangle. -/
theorem rect_low : ∀ l : Fin 19, rect.testBit l = true ∨ Z 15 2 + 2 < Z l 2 := by
  have h : (labels.all fun l => rect.testBit l || decide (Z 15 2 + 2 < Z l 2)) = true := by
    decide +kernel
  simpa only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, labels, List.mem_finRange,
    true_imp_iff] using h

theorem mem_rect (l : Fin 19) : rect.testBit l.val = true ↔ l = 15 ∨ l = 16 ∨ l = 17 ∨ l = 18 := by
  rw [rect, testBit_bits]
  simp [Fin.ext_iff]

/-- The corners of the rectangle: they have the same height, and opposite corners have the same sum. -/
theorem corner_eq (p : Fin 9 → ℝ) : X p 16 2 = X p 15 2 ∧ X p 17 2 = X p 15 2 ∧ X p 18 2 = X p 15 2 ∧
    ∀ k, X p 15 k + X p 18 k = X p 16 k + X p 17 k := by
  refine ⟨by simp [X, direction], by simp [X, direction], by simp [X, direction], fun k => ?_⟩
  fin_cases k <;> simp [X, direction] <;> ring

/-- Three points of which every two form an edge form one of the triangles. -/
theorem three_edges : ∀ e ∈ edges, ∀ k, isEdge e.1 k = true → isEdge e.2 k = true →
    isTriangle e.1 e.2 k = true := by
  have h : (edges.all fun e => labels.all fun k =>
      !(isEdge e.1 k && isEdge e.2 k) || isTriangle e.1 e.2 k) = true := by
    decide +kernel
  intro e he k h1 h2
  simpa [h1, h2] using List.all_eq_true.1 (List.all_eq_true.1 h e he) k (List.mem_finRange k)

/-- There are no four points of which every two form an edge. -/
theorem four_edges : ∀ t ∈ triangles, ∀ l, isEdge t.1 l = true → isEdge t.2.1 l = true →
    isEdge t.2.2 l = false := by
  have h : (triangles.all fun t => labels.all fun l =>
      !(isEdge t.1 l && (isEdge t.2.1 l && isEdge t.2.2 l))) = true := by
    decide +kernel
  intro t ht l h1 h2
  simpa [h1, h2] using List.all_eq_true.1 (List.all_eq_true.1 h t ht) l (List.mem_finRange l)

end Poly

open Poly in
/-- **The polyhedron.** The faces of the convex hull of `X(p)` are the 19 points, the 50 edges, the 32
triangles and the rectangle of the lists, and no other sets. -/
theorem polyhedron {p : Fin 9 → ℝ} (hp : ∀ k, |p k - p₁ k| ≤ 1 / 10 ^ 5) :
    IsPolyhedron (X p) := by
  have hP := near hp
  obtain ⟨e16, e17, e18, eD⟩ := corner_eq p
  generalize X p = P at hP e16 e17 e18 eD
  -- the 32 triangles are faces
  have tri : ∀ t ∈ triangles, IsFace P {t.1, t.2.1, t.2.2} := by
    intro t ht
    obtain ⟨l, hl⟩ := triangle_other t ht
    rcases triangle_side t ht with h | h
    · refine isFace_of_orient (fun l => ?_) ⟨l, orient_pos hP ((h l).resolve_left (by simp [hl]))⟩
      rcases h l with h' | h'
      · rw [mem_corners] at h'
        tauto
      · exact Or.inr (Or.inr (Or.inr (orient_pos hP h')))
    · rw [show ({t.1, t.2.1, t.2.2} : Set (Fin 19)) = {t.1, t.2.2, t.2.1} by rw [Set.pair_comm]]
      refine isFace_of_orient (fun l => ?_) ⟨l, orient_pos hP ((h l).resolve_left (by simp [hl]))⟩
      rcases h l with h' | h'
      · rw [mem_corners] at h'
        tauto
      · exact Or.inr (Or.inr (Or.inr (orient_pos hP h')))
  -- the rectangle is a face: its corners are the lowest points
  have low : ∀ l, rect.testBit l.val = true ∨ P 15 2 < P l 2 := by
    intro l
    rcases rect_low l with h | h
    · exact Or.inl h
    · have h1 := abs_le.1 (hP 15 2)
      have h2 := abs_le.1 (hP l 2)
      have h3 : ((Z 15 2 : ℤ) : ℝ) + 2 < Z l 2 := by exact_mod_cast h
      exact Or.inr (by linarith [h1.2, h2.1])
  have quad : IsFace P {l | rect.testBit l.val = true} := by
    have e : ∀ l, inner ℝ (!₂[0, 0, -1] : Point) (P l) = -P l 2 := fun l => by
      rw [inner_eq]; simp
    refine ⟨⟨15, by decide⟩, !₂[0, 0, -1], -P 15 2, ?_, fun l => ?_⟩
    · intro h
      simpa using congrArg (fun v : Point => v 2) h
    · rw [e, Set.mem_ofPred_eq]
      by_cases h : rect.testBit l.val = true
      · have : P l 2 = P 15 2 := by
          rcases (mem_rect l).1 h with rfl | rfl | rfl | rfl
          exacts [rfl, e16, e17, e18]
        rw [this]
        exact ⟨le_rfl, iff_of_true rfl h⟩
      · have := (low l).resolve_left h
        exact ⟨by linarith, iff_of_false (by linarith) h⟩
  have two : ∀ m ∈ faces, IsFace P {l | m.testBit l.val = true} := by
    intro m hm
    rcases List.mem_append.1 hm with h | h
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
      convert tri t ht using 1
      ext l
      rw [Set.mem_ofPred_eq, mem_corners]
      simp
    · rw [List.mem_singleton.1 h]
      exact quad
  -- so are the nonempty intersections of two of them
  have inter : ∀ s ∈ faces, ∀ t ∈ faces, ∀ w : List ℕ,
      s &&& t = bits w → ∀ S : Set (Fin 19), S.Nonempty →
      (∀ l : Fin 19, l ∈ S ↔ l.val ∈ w) → IsFace P S := by
    intro s hs t ht w h S hne hS
    have e : S = {l : Fin 19 | s.testBit l.val = true} ∩ {l | t.testBit l.val = true} := by
      ext l
      rw [hS l, ← testBit_bits, ← h, Nat.testBit_and, Bool.and_eq_true]
      rfl
    obtain ⟨l, hl⟩ := face_other s hs
    rw [e] at hne ⊢
    refine isFace_inter (two s hs) (two t ht) hne ⟨l, fun hl' => ?_⟩
    rw [Set.mem_ofPred_eq, hl] at hl'
    exact absurd hl' (by simp)
  intro S
  constructor
  · intro hS
    -- a face with two opposite corners of the rectangle is the rectangle
    have far : ∀ i ∈ S, ∀ l ∈ S, (∃ p q r, 0 < lower i p q r ∧ 0 < lower i l q r ∧
        0 < lower i p l r ∧ 0 < lower i p q l) → False := by
      rintro i hi l hl ⟨p, q, r, h0, h1, h2, h3⟩
      exact not_mem_of_orient (orient_pos hP h0) (orient_pos hP h1) (orient_pos hP h2)
        (orient_pos hP h3) hS hi hl
    have all : (15 ∈ S ∧ 18 ∈ S) ∨ (16 ∈ S ∧ 17 ∈ S) → S = {15, 16, 18, 17} := by
      intro h
      have four : 15 ∈ S ∧ 16 ∈ S ∧ 17 ∈ S ∧ 18 ∈ S := by
        obtain ⟨-, u, c, -, hu⟩ := hS
        have e : inner ℝ u (P 15) + inner ℝ u (P 18) = inner ℝ u (P 16) + inner ℝ u (P 17) := by
          simp only [inner_eq]
          linear_combination u 0 * eD 0 + u 1 * eD 1 + u 2 * eD 2
        have b15 := (hu 15).1
        have b16 := (hu 16).1
        have b17 := (hu 17).1
        have b18 := (hu 18).1
        rw [← (hu 15).2, ← (hu 16).2, ← (hu 17).2, ← (hu 18).2] at *
        rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
      ext l
      constructor
      · intro hl
        rcases rect_far l with h | ⟨i, hi, h⟩
        · rcases (mem_rect l).1 h with rfl | rfl | rfl | rfl <;> simp
        · refine (far i ?_ l hl h).elim
          rcases (mem_rect i).1 hi with rfl | rfl | rfl | rfl
          exacts [four.1, four.2.1, four.2.2.1, four.2.2.2]
      · rintro (rfl | rfl | rfl | rfl)
        exacts [four.1, four.2.1, four.2.2.2, four.2.2.1]
    by_cases hd : (15 ∈ S ∧ 18 ∈ S) ∨ (16 ∈ S ∧ 17 ∈ S)
    · exact Or.inr (Or.inr (Or.inr ⟨15, 16, 18, 17, by decide, all hd⟩))
    -- otherwise two points of the face form an edge
    have adj : ∀ i ∈ S, ∀ j ∈ S, i < j → (i, j) ∈ edges := by
      intro i hi j hj hij
      rcases not_edge i j hij with h | h | h
      · exact (isEdge_iff i j).1 h
      · refine (hd ?_).elim
        simp only [isDiagonal, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [show i = 15 from Fin.ext h1] at hi
          rw [show j = 18 from Fin.ext h2] at hj
          exact Or.inl ⟨hi, hj⟩
        · rw [show i = 16 from Fin.ext h1] at hi
          rw [show j = 17 from Fin.ext h2] at hj
          exact Or.inr ⟨hi, hj⟩
      · exact (far i hi j hj h).elim
    -- the labels of the face in increasing order
    classical
    obtain ⟨w, hw, hs⟩ : ∃ w : List (Fin 19), w.Pairwise (· < ·) ∧ ∀ l, l ∈ S ↔ l ∈ w :=
      ⟨(List.finRange 19).filter (· ∈ S), (List.pairwise_lt_finRange 19).filter _, by simp⟩
    match w, hw, hs with
    | [], _, hs =>
      obtain ⟨i, hi⟩ := hS.1
      simpa using (hs i).1 hi
    | [i], _, hs => exact Or.inl ⟨i, by ext l; rw [hs]; simp⟩
    | [i, j], hw, hs =>
      have h1 : i < j := by simpa using hw
      exact Or.inr (Or.inl ⟨i, j, adj i ((hs i).2 (by simp)) j ((hs j).2 (by simp)) h1,
        by ext l; rw [hs]; simp⟩)
    | [i, j, k], hw, hs =>
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true] at hw
      have mi := (hs i).2 (by simp)
      have mj := (hs j).2 (by simp)
      have mk := (hs k).2 (by simp)
      have ht := three_edges (i, j) (adj i mi j mj hw.1.1) k
        ((isEdge_iff i k).2 (adj i mi k mk hw.1.2)) ((isEdge_iff j k).2 (adj j mj k mk hw.2))
      exact Or.inr (Or.inr (Or.inl ⟨i, j, k, (isTriangle_iff i j k).1 ht, by ext l; rw [hs]; simp⟩))
    | i :: j :: k :: m :: w, hw, hs =>
      simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hw
      have mi := (hs i).2 (by simp)
      have mj := (hs j).2 (by simp)
      have mk := (hs k).2 (by simp)
      have mm := (hs m).2 (by simp)
      have ht := three_edges (i, j) (adj i mi j mj hw.1.1) k
        ((isEdge_iff i k).2 (adj i mi k mk hw.1.2.1)) ((isEdge_iff j k).2 (adj j mj k mk hw.2.1.1))
      have hf := four_edges (i, j, k) ((isTriangle_iff i j k).1 ht) m
        ((isEdge_iff i m).2 (adj i mi m mm hw.1.2.2.1))
        ((isEdge_iff j m).2 (adj j mj m mm hw.2.1.2.1))
      exact absurd ((isEdge_iff k m).2 (adj k mk m mm hw.2.2.1.1)) (by simp [hf])
  · rintro (⟨i, rfl⟩ | ⟨i, j, h, rfl⟩ | ⟨i, j, k, h, rfl⟩ | ⟨i, j, k, l, h, rfl⟩)
    · obtain ⟨s, hs, t, ht, h⟩ := vertex_inter i
      exact inter s hs t ht _ h _ ⟨i, rfl⟩ (by simp [Fin.ext_iff])
    · obtain ⟨s, hs, t, ht, h⟩ := edge_inter (i, j) h
      exact inter s hs t ht _ h _ ⟨i, by simp⟩ (by simp [Fin.ext_iff])
    · exact tri (i, j, k) h
    · obtain ⟨rfl, rfl, rfl, rfl⟩ : i = 15 ∧ j = 16 ∧ k = 18 ∧ l = 17 := by
        simpa [rectangles] using h
      convert quad using 1
      ext l
      rw [Set.mem_ofPred_eq, mem_rect]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto

end N19.Shape
