module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # The angle of a spherical triangle from the products of its corners -/

@[expose] public noncomputable section
namespace CAP.Face

/-- The angle opposite the side with the product `u`, between the sides with the products `v` and `w`. -/
def angle (u v w : ℝ) := Real.arccos ((u-v*w)/Real.sqrt ((1-v^2)*(1-w^2)))

end CAP.Face
