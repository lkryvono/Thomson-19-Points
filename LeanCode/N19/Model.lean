import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Definitions of the statement of `Showcase.lean`: configurations of 19 unit vectors, the energy
and the reference family. -/

open scoped BigOperators

namespace N19

abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev Label := Fin 19
abbrev Config := Fin 19 → V

noncomputable def energy (X : Fin 19 → V) : ℝ :=
  ∑ i : Fin 19, ∑ j : Fin 19, if i < j then (‖X i - X j‖)⁻¹ else (0 : ℝ)

def admissible (X : Fin 19 → V) : Prop := Function.Injective X ∧ ∀ i, ‖X i‖ = 1

/-- Directions of the points of the reference family with nine parameters. The family is preserved by the changes of the signs of
the first two coordinates: `10` is on the axis, `0, 3` and `12, 15` are pairs in the plane `y = 0`, `2, 11` is a pair in the plane `x = 0`,
and `1, 5, 13, 16`, `4, 6, 7, 18` and `8, 9, 14, 17` are orbits of four points. -/
def coords (p : Fin 9 → ℝ) : Fin 19 → Fin 3 → ℝ := ![
  ![1, 0, p 0], ![p 3, 1, p 4], ![0, -1, p 1],
  ![-1, 0, p 0], ![-p 5, -p 6, -1], ![p 3, -1, p 4],
  ![p 5, p 6, -1], ![-p 5, p 6, -1], ![1, -p 7, p 8],
  ![1, p 7, p 8], ![0, 0, 1], ![0, 1, p 1],
  ![1, 0, p 2], ![-p 3, 1, p 4], ![-1, p 7, p 8],
  ![-1, 0, p 2], ![-p 3, -1, p 4], ![-1, -p 7, p 8],
  ![p 5, -p 6, -1]]

/-- The reference family: the directions `coords p i`, scaled to the sphere. -/
noncomputable def conf (p : Fin 9 → ℝ) (i : Fin 19) : V :=
  WithLp.toLp 2 fun m => coords p i m / Real.sqrt (coords p i 0 ^ 2 + coords p i 1 ^ 2 + coords p i 2 ^ 2)

/-- The energy of the reference family. -/
noncomputable def F (p : Fin 9 → ℝ) : ℝ := energy (conf p)

def Congruent (Y X : Config) : Prop :=
  ∃ (R : V ≃ₗᵢ[ℝ] V) (σ : Equiv.Perm (Fin 19)), ∀ i, Y i = R (X (σ i))

end N19
