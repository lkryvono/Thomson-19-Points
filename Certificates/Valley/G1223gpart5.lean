module

public import Certificates.Valley.G1223

/-! Global quartic coefficients for one interval. -/

@[expose] public section
set_option Elab.async false
set_option maxRecDepth 100000
namespace N19.Quartic.G1223
open CAP CAP.Slab.K CAP.Quartic.K CAP.Quartic.V
theorem gpart5 : globV E Ue 20 3 = true := by decide +kernel
end N19.Quartic.G1223
