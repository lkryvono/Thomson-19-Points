module

public import Certificates.Valley.G11104

/-! Global quartic coefficients for one interval. -/

@[expose] public section
set_option Elab.async false
set_option maxRecDepth 100000
namespace N19.Quartic.G11104
open CAP CAP.Slab.K CAP.Quartic.K CAP.Quartic.V
theorem g6 : globV E Ue 38 1 = true := by decide +kernel
end N19.Quartic.G11104
