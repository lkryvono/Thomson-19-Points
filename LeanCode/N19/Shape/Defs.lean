import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.VecNotation

/-!
# The definitions of the symmetry group and of the polyhedron

The definitions of `Showcase.lean` that describe the shape of the configuration `X(p)`, word for
word: its points, the decimal numbers `p₁`, the four maps of the group `C₂ᵥ`, and the lists of the
50 edges, of the 32 triangles and of the rectangle.
-/

noncomputable section

namespace N19.Shape

open Real

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-! ## One point on the axis, three pairs and three sets of four points -/

/-- The point of the unit sphere in the direction of the vector `(x, y, z)`: the vector divided by
its length `√(x² + y² + z²)`. Here `!₂[x, y, z]` is the Euclidean vector with coordinates
`(x, y, z)`. -/
def direction (x y z : ℝ) : Point :=
  (1 / √(x ^ 2 + y ^ 2 + z ^ 2)) • !₂[x, y, z]

/-- `X(p)` is a family of 19 points on the unit sphere that depends on nine real numbers
`p = (p 0, …, p 8)`. The label `0` is the point `(0, 0, 1)`. The other points are three pairs and
three sets of four points, and each of these sets is mapped onto itself by the changes of sign of
the first and of the second coordinate. From top to bottom they have the labels `1, …, 4`, then
`5, 6`, then `7, …, 10`, then `11, 12`, then `13, 14`, then `15, …, 18`. The points of one set have
the same height.
Here `![x₀, …, x₁₈]` is the family with the entries `x₀, …, x₁₈`. -/
def X (p : Fin 9 → ℝ) : Fin 19 → Point :=
  ![direction 0 0 1,
    direction (p 0) 1 (p 1), direction (p 0) (-1) (p 1),
      direction (-p 0) 1 (p 1), direction (-p 0) (-1) (p 1),
    direction 1 0 (p 2), direction (-1) 0 (p 2),
    direction 1 (p 3) (p 4), direction 1 (-p 3) (p 4),
      direction (-1) (p 3) (p 4), direction (-1) (-p 3) (p 4),
    direction 0 1 (p 5), direction 0 (-1) (p 5),
    direction 1 0 (p 6), direction (-1) 0 (p 6),
    direction (p 7) (p 8) (-1), direction (p 7) (-p 8) (-1),
      direction (-p 7) (p 8) (-1), direction (-p 7) (-p 8) (-1)]

/-- Nine decimal numbers with six decimal places, which approximate the nine parameters `p` of the
theorem. -/
def p₁ : Fin 9 → ℝ :=
  ![0.575627, 0.957057, 0.642078, 0.965656, -0.098586,
    -0.200617, -0.352838, 0.464057, 0.510645]

/-! ## The symmetry group -/

/-- The map `(x, y, z) ↦ (s x, t y, z)`. For `s, t = 1` or `-1` these are four orthogonal
transformations that fix the axis through `(0, 0, 1)`: the identity (`s = t = 1`), the reflections
in the planes `x = 0` (`s = -1`, `t = 1`) and `y = 0` (`s = 1`, `t = -1`), and the rotation by `π`
about the axis (`s = t = -1`). -/
def signChange (s t : ℝ) (v : Point) : Point :=
  !₂[s * v 0, t * v 1, v 2]

/-- The map `f` of `ℝ³` is a symmetry of the configuration `Z`: it maps the set of the points of
`Z` onto itself. Here `Set.range Z` is the set `{Z 0, …, Z 18}` of the points of `Z`, and
`f '' S` is the image of the set `S` under `f`. -/
def IsSymmetry (f : Point → Point) (Z : Fin 19 → Point) : Prop :=
  f '' Set.range Z = Set.range Z

/-- The symmetry group of `Z` is the group `C₂ᵥ` of order four: the four maps `signChange s t` with
`s, t = 1` or `-1` are symmetries of `Z`, and every orthogonal transformation that is a symmetry of
`Z` is one of them. Here `⇑U` is the orthogonal transformation `U` as a map of `ℝ³`. -/
def HasSymmetryGroupC2v (Z : Fin 19 → Point) : Prop :=
  (∀ s t : ℝ, (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) → IsSymmetry (signChange s t) Z) ∧
    ∀ U : Point ≃ₗᵢ[ℝ] Point, IsSymmetry U Z →
      ∃ s t : ℝ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧ ⇑U = signChange s t

/-! ## The polyhedron -/

/-- The 50 edges of the polyhedron, as pairs of labels. -/
def edges : List (Fin 19 × Fin 19) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 5), (1, 7), (1, 11), (2, 4), (2, 5),
   (2, 8), (2, 12), (3, 6), (3, 9), (3, 11), (4, 6), (4, 10), (4, 12), (5, 7), (5, 8), (5, 13),
   (6, 9), (6, 10), (6, 14), (7, 11), (7, 13), (7, 15), (8, 12), (8, 13), (8, 16), (9, 11),
   (9, 14), (9, 17), (10, 12), (10, 14), (10, 18), (11, 15), (11, 17), (12, 16), (12, 18),
   (13, 15), (13, 16), (14, 17), (14, 18), (15, 16), (15, 17), (16, 18), (17, 18)]

/-- The 32 triangular faces of the polyhedron, as triples of labels. -/
def triangles : List (Fin 19 × Fin 19 × Fin 19) :=
  [(0, 1, 3), (0, 1, 5), (0, 2, 4), (0, 2, 5), (0, 3, 6), (0, 4, 6), (1, 3, 11), (1, 5, 7),
   (1, 7, 11), (2, 4, 12), (2, 5, 8), (2, 8, 12), (3, 6, 9), (3, 9, 11), (4, 6, 10), (4, 10, 12),
   (5, 7, 13), (5, 8, 13), (6, 9, 14), (6, 10, 14), (7, 11, 15), (7, 13, 15), (8, 12, 16),
   (8, 13, 16), (9, 11, 17), (9, 14, 17), (10, 12, 18), (10, 14, 18), (11, 15, 17), (12, 16, 18),
   (13, 15, 16), (14, 17, 18)]

/-- The rectangular face of the polyhedron: the labels of its four corners in cyclic order. -/
def rectangles : List (Fin 19 × Fin 19 × Fin 19 × Fin 19) :=
  [(15, 16, 18, 17)]

/-- The points of `Z` with a label in `S` form a face of the convex hull of `Z`: there is a plane
`⟨u, p⟩ = c` with all points of `Z` on one side, `⟨u, Z i⟩ ≤ c`, that contains the points with a
label in `S` and no other point of `Z`, and `S` is not empty. Here `inner ℝ u p` is the inner
product `⟨u, p⟩` of `ℝ³`. -/
def IsFace (Z : Fin 19 → Point) (S : Set (Fin 19)) : Prop :=
  S.Nonempty ∧ ∃ (u : Point) (c : ℝ), u ≠ 0 ∧
    ∀ i, inner ℝ u (Z i) ≤ c ∧ (inner ℝ u (Z i) = c ↔ i ∈ S)

/-- The convex hull of `Z` is a polyhedron with the 19 vertices `Z 0, …, Z 18`, the 50 edges of the
list `edges` and 33 faces, the 32 triangles of the list `triangles` and the rectangle of the list
`rectangles`: the faces of `Z` in the sense of `IsFace` are its single points and the sets of these
three lists, and no other sets. -/
def IsPolyhedron (Z : Fin 19 → Point) : Prop :=
  ∀ S : Set (Fin 19), IsFace Z S ↔
    (∃ i, S = {i}) ∨ (∃ i j, (i, j) ∈ edges ∧ S = {i, j}) ∨
      (∃ i j k, (i, j, k) ∈ triangles ∧ S = {i, j, k}) ∨
        (∃ i j k l, (i, j, k, l) ∈ rectangles ∧ S = {i, j, k, l})

end N19.Shape
