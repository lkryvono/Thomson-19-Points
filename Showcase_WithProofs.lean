import Mathlib
import Certificates.Theorem.Thomson19
import N19.Shape.Polyhedron

/-!
# The Thomson problem for 19 points

The Thomson problem asks for the configurations of `N` points on the unit sphere of `ℝ³` that
minimize the Coulomb energy, the sum of the reciprocal distances over all pairs of points.
This file states its solution for `N = 19`: the minimizer consists of one point on an axis, of three
pairs of points and of three sets of four points. It is unique up to orthogonal transformations and
relabelling of the points, its symmetry group consists of the identity, the rotation by `π` about
the axis and the reflections in two planes through the axis (the group `C₂ᵥ`), and its convex hull
is a polyhedron with 50 edges and 33 faces, 32 triangles and one rectangle.

All definitions needed to read the statement are included here.
This file contains the complete proof of the statement in `Showcase.lean`.
-/

noncomputable section

namespace Thomson19

open Real

/-! ## Configurations and Coulomb energy -/

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Nineteen distinct points on the unit sphere. -/
def IsConfiguration (Y : Fin 19 → Point) : Prop :=
  (∀ i, ‖Y i‖ = 1) ∧ Function.Injective Y

/-- The Coulomb energy, summed over the 171 unordered pairs of points.
(For two equal points Lean evaluates `1 / 0` to `0`; the theorem below concerns configurations
of distinct points only.) -/
def E (Y : Fin 19 → Point) : ℝ :=
  ∑ i : Fin 19, ∑ j : Fin 19 with i < j, 1 / ‖Y i - Y j‖

/-- `Y` arises from `Z` by an orthogonal transformation and a permutation of the labels.
Here `Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ³` onto itself, that is, of
the orthogonal transformations, and `Equiv.Perm (Fin 19)` is the type of the permutations of the
labels `0, …, 18`. -/
def Congruent (Y Z : Fin 19 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 19)),
    ∀ i, Y i = U (Z (σ i))

/-- `Z` is a configuration that attains the global minimum of the energy, and equality occurs
exactly at its congruent copies. -/
def IsUniqueMinimizer (Z : Fin 19 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    E Z ≤ E Y ∧ (E Y = E Z ↔ Congruent Y Z)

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

/-- `p` is a critical point: every coordinate `p k` differs by at most `10⁻⁶` from the decimal
number `p₁ k`, and the nine partial derivatives of the energy `E(X(q))` vanish at `q = p`. Here
`Function.update p k t` is the vector `p` with its coordinate `k` replaced by `t`. -/
def IsCriticalPoint (p : Fin 9 → ℝ) : Prop :=
  (∀ k, |p k - p₁ k| ≤ 1 / 10 ^ 6) ∧
    ∀ k, HasDerivAt (fun t => E (X (Function.update p k t))) 0 (p k)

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

/-! ## The main theorem -/

/-- Nine decimal numbers with 100 decimal places, which approximate the nine parameters `p` of the
theorem from below. -/
def p₀ : Fin 9 → ℝ :=
  ![0.5756274404556409594004997099474104806273719214405965515043512511817651834342434212756634625825195783,
    0.9570565789587716322275371766627163761176976005982405420798779434846918780362335171242159503403885270,
    0.6420782163775520110489288922519800542256312976138107447194567058902898809378130133608815660606353816,
    0.9656559595549660746908469960421078835476533019980538975559552660092676543845367490550327616389377454,
    -0.0985856209952215173382464170153852649930583866254567683066184697631712433346687569526321444973204117,
    -0.2006167389107163612097153170184602065134963408620321352577107459241000789163058053257893114718001450,
    -0.3528375085769868244725105146476752362641310256037426713785065186162842350601629497057453005522918373,
    0.4640572784535719359229217423382864050559745115566356480996142149849674124442637915520956716423513003,
    0.5106453310495433081533506099862119203661693528647915828483616704677530332416322860259325412750789541]

/-- A decimal number with 100 decimal places, which approximates the minimal energy from below. -/
def E₀ : ℝ :=
  135.0894675566793420235869021011066278517068376438489641467259976442312359136922882626781287757067835785

/-! ## The proof

The library proves the theorem for the configuration `N19.conf l` with the energy `N19.energy`
(`N19.thm19`), and its module `N19.ShapePolyhedron` proves the statement about the polyhedron.
The library lists the points and the parameters in another order. The lemmas below translate the
definitions of the library into those of this file. -/

/-- The point with the label `i` in this file has the label `label i` in the library. -/
def label : Equiv.Perm (Fin 19) where
  toFun := ![10, 1, 5, 13, 16, 0, 3, 9, 8, 14, 17, 11, 2, 12, 15, 6, 18, 7, 4]
  invFun := ![5, 1, 12, 6, 18, 2, 15, 17, 8, 7, 0, 11, 13, 3, 9, 14, 4, 10, 16]
  left_inv := by decide
  right_inv := by decide

/-- The parameter `p k` of this file is the parameter with the number `param k` in the library. -/
def param : Equiv.Perm (Fin 9) where
  toFun := ![3, 4, 0, 7, 8, 1, 2, 5, 6]
  invFun := ![2, 5, 6, 0, 1, 7, 8, 3, 4]
  left_inv := by decide
  right_inv := by decide

/-- The point in the direction `w`, written as in the library. -/
theorem direction_eq (w : Fin 3 → ℝ) : direction (w 0) (w 1) (w 2) =
    WithLp.toLp 2 fun m => w m / √(w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) := by
  ext m
  fin_cases m <;> simp [direction, div_eq_inv_mul]

/-- The configuration `X p` is the configuration of the library with the same parameters, up to the
order of the points and of the parameters. -/
theorem X_eq (p : Fin 9 → ℝ) : X p = N19.conf (p ∘ param.symm) ∘ label := by
  funext i
  refine Eq.trans ?_ (direction_eq (N19.coords (p ∘ param.symm) (label i)))
  fin_cases i <;> rfl

/-- The energy is the energy of the library. -/
theorem E_eq : E = N19.energy := by
  funext Y
  simp only [E, N19.energy, Finset.sum_filter, one_div]

/-- The energy of `X p` is the energy of the library with the same parameters, because the energy
does not depend on the order of the points. -/
theorem E_X (p : Fin 9 → ℝ) : E (X p) = N19.F (p ∘ param.symm) := by
  rw [E_eq, X_eq, N19.energy_perm, N19.F]

/-- The critical points are the critical points of the library. -/
theorem isCriticalPoint_iff (p : Fin 9 → ℝ) :
    IsCriticalPoint p ↔ N19.Critical (p ∘ param.symm) := by
  have box : ∀ k, p₁ k = (![642078, -200617, -352838, 575627, 957057, 464057,
      510645, 965656, -98586] : Fin 9 → ℝ) (param k) / 10 ^ 6 := by
    intro k; fin_cases k <;> simp [p₁, param] <;> norm_num
  have value : ∀ k, (p ∘ param.symm) (param k) = p k := fun k => by simp
  refine and_congr (param.forall_congr fun k => ?_) (param.forall_congr fun k => ?_)
  · rw [box, value]
  · rw [value]
    simp only [E_X, Function.update_comp_equiv, Equiv.symm_symm]

/-- The nine decimal numbers are those of the library. -/
theorem p₀_eq (k : Fin 9) : p₀ k = N19.p0 (param k) := by
  fin_cases k <;> simp [p₀, N19.p0, param] <;> norm_num

/-- The maps `signChange s t` with `s, t = 1` or `-1` are orthogonal transformations. -/
theorem exists_signChange {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    ∃ U : Point ≃ₗᵢ[ℝ] Point, ⇑U = signChange s t := by
  have key : ∀ k : Bool × Bool, ⇑(N19.Ref.symMap k) =
      signChange (N19.Ref.sg k.1) (N19.Ref.sg k.2) := by
    intro k; funext v; ext m
    fin_cases m
    · rfl
    · rfl
    · exact one_mul _
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  exacts [⟨_, key (false, false)⟩, ⟨_, key (false, true)⟩, ⟨_, key (true, false)⟩,
    ⟨_, key (true, true)⟩]

/-- The symmetry group, from the last statement of `N19.thm19`: the orthogonal transformations
that map the set of the points onto itself are those with the property `N19.Symm4`. -/
theorem hasSymmetryGroupC2v {p : Fin 9 → ℝ} (h : ∀ R : N19.V ≃ₗᵢ[ℝ] N19.V,
    Set.range (R ∘ N19.conf (p ∘ param.symm)) = Set.range (N19.conf (p ∘ param.symm)) ↔
      N19.Symm4 R) :
    HasSymmetryGroupC2v (X p) := by
  have range : Set.range (X p) = Set.range (N19.conf (p ∘ param.symm)) := by
    rw [X_eq, label.surjective.range_comp]
  refine ⟨fun s t hs ht => ?_, fun U hU => ?_⟩
  · obtain ⟨U, hU⟩ := exists_signChange hs ht
    rw [← hU, IsSymmetry, range, ← Set.range_comp, h]
    exact ⟨s, t, hs, ht, fun v => by rw [hU]; exact ⟨rfl, rfl, rfl⟩⟩
  · rw [IsSymmetry, range, ← Set.range_comp, h] at hU
    obtain ⟨s, t, hs, ht, hv⟩ := hU
    refine ⟨s, t, hs, ht, funext fun v => ?_⟩
    ext m
    fin_cases m
    exacts [(hv v).1, (hv v).2.1, (hv v).2.2]

/-- The relation `Congruent` to `X p` is the congruence of the library to its configuration. -/
theorem congruent_iff (Y : Fin 19 → Point) (p : Fin 9 → ℝ) :
    Congruent Y (X p) ↔ N19.Congruent Y (N19.conf (p ∘ param.symm)) := by
  rw [X_eq]
  constructor
  · rintro ⟨U, σ, h⟩
    exact ⟨U, σ.trans label, h⟩
  · rintro ⟨U, σ, h⟩
    exact ⟨U, σ.trans label.symm, fun i => by simp [h i]⟩

/-- The polyhedron, from `N19.Shape.polyhedron`. The module `N19.ShapeDefs` contains the definitions
of this file word for word, so that the two statements are the same. -/
theorem isPolyhedron {p : Fin 9 → ℝ} (h : IsCriticalPoint p) : IsPolyhedron (X p) :=
  N19.Shape.polyhedron fun k => (h.1 k).trans (by norm_num)

/-- **The Thomson problem for 19 points.** There are nine real numbers `p = (p 0, …, p 8)` with the
following properties.

* Each `p k` lies strictly between `p₀ k` and `p₀ k + 10⁻¹⁰⁰`.
* `p` is the only critical point: it is the only point `q` whose coordinates differ by at most
  `10⁻⁶` from the nine numbers `p₁` and at which the nine partial derivatives of the energy
  `E(X(q))` vanish. This determines the nine numbers.
* `X(p)` is a configuration of 19 distinct points on the unit sphere, every such configuration `Y`
  satisfies `E(X(p)) ≤ E(Y)`, and equality holds exactly when `Y` arises from `X(p)` by an
  orthogonal transformation and a relabelling of the points.
* The symmetry group of `X(p)` is the group `C₂ᵥ` of order four: the maps
  `(x, y, z) ↦ (±x, ±y, z)` map the set of the points of `X(p)` onto itself, and they are the only
  orthogonal transformations with this property.
* The convex hull of `X(p)` is a polyhedron with 19 vertices, 50 edges and 33 faces, 32 triangles
  and one rectangle: a plane that has all points of `X(p)` on one side and contains one of them
  contains exactly one of them, or the two points of one of the 50 edges, or the three points of one
  of the 32 triangles, or the four corners of the rectangle, and each of these sets occurs.
* The minimal energy `E(X(p))` lies strictly between `E₀` and `E₀ + 10⁻¹⁰⁰`, so that the digits of
  `E₀` are its first 100 decimal places.

Every minimizer arises from `X(p)` by an orthogonal transformation and a relabelling of the points,
so that its symmetry group and its convex hull arise from those of `X(p)` by the same orthogonal
transformation. -/
theorem thomson_19_points :
    ∃ p : Fin 9 → ℝ,
      (∀ k, p₀ k < p k ∧ p k < p₀ k + 1 / 10 ^ 100) ∧
      (∀ q, IsCriticalPoint q ↔ q = p) ∧
      IsUniqueMinimizer (X p) ∧
      HasSymmetryGroupC2v (X p) ∧
      IsPolyhedron (X p) ∧
      E₀ < E (X p) ∧ E (X p) < E₀ + 1 / 10 ^ 100 := by
  obtain ⟨l, hcrit, huniq, hp, hE, hE', hX, hmin, hsym⟩ := N19.thm19
  -- the parameters in the order of this file
  obtain ⟨p, rfl⟩ : ∃ p : Fin 9 → ℝ, l = p ∘ param.symm := ⟨l ∘ param, by funext k; simp⟩
  have eE : E₀ = N19.e0 := by norm_num [E₀, N19.e0]
  have crit : IsCriticalPoint p := (isCriticalPoint_iff p).2 hcrit
  refine ⟨p, fun k => ?_, fun q => ⟨fun hq => ?_, ?_⟩, ⟨⟨?_, ?_⟩, fun Y hY => ?_⟩,
    hasSymmetryGroupC2v hsym, isPolyhedron crit, ?_⟩
  · -- the digits of the parameters
    rw [p₀_eq]
    simpa using hp (param k)
  · -- the critical point is unique
    exact param.symm.surjective.injective_comp_right (huniq _ ((isCriticalPoint_iff q).1 hq))
  · rintro rfl
    exact crit
  · -- the points are distinct points of the unit sphere
    intro i
    rw [X_eq]
    exact hX.2 _
  · rw [X_eq]
    exact hX.1.comp label.injective
  · -- the global minimum and its uniqueness
    rw [congruent_iff, E_X, E_eq]
    exact hmin Y ⟨hY.2, hY.1⟩
  · -- the digits of the energy
    rw [E_X, eE]
    exact ⟨hE, hE'⟩

end Thomson19

/-- info: 'Thomson19.thomson_19_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thomson19.thomson_19_points
