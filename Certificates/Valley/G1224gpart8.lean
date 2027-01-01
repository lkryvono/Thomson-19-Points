module

public import Certificates.Valley.G1224

/-! Global quartic coefficients for one interval. -/

@[expose] public section
set_option Elab.async false
set_option maxRecDepth 100000
namespace N19.Quartic.G1224
open CAP CAP.Slab.K CAP.Quartic.K CAP.Quartic.V
theorem gpart8 : globV E Ue 30 4 = true := by decide +kernel
end N19.Quartic.G1224
