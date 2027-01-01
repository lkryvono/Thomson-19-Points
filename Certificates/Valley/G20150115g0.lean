module

public import Certificates.Valley.G20150115

/-! Global quartic coefficients for one interval. -/

@[expose] public section
set_option Elab.async false
set_option maxRecDepth 100000
namespace N19.Quartic.G20150115
open CAP CAP.Slab.K CAP.Quartic.K CAP.Quartic.V
theorem gb : globB E Ue = true := by decide +kernel
theorem g0 : globV E Ue 0 15 = true := by decide +kernel
end N19.Quartic.G20150115
