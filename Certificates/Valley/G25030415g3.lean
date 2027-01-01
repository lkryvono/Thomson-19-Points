module

public import Certificates.Valley.G25030415

/-! Global quartic coefficients for one interval. -/

@[expose] public section
set_option Elab.async false
set_option maxRecDepth 100000
namespace N19.Quartic.G25030415
open CAP CAP.Slab.K CAP.Quartic.K CAP.Quartic.V
theorem g3 : globV E Ue 21 3 = true := by decide +kernel
end N19.Quartic.G25030415
