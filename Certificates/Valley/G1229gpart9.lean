module

public import Certificates.Valley.G1229

/-! Global quartic coefficients for one interval. -/

@[expose] public section
set_option Elab.async false
set_option maxRecDepth 100000
namespace N19.Quartic.G1229
open CAP CAP.Slab.K CAP.Quartic.K CAP.Quartic.V
theorem gpart9 : globV E Ue 34 5 = true := by decide +kernel
end N19.Quartic.G1229
