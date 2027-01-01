module

public import Certificates.Valley.G14118

/-! Global quartic coefficients for one interval. -/

@[expose] public section
set_option Elab.async false
set_option maxRecDepth 100000
namespace N19.Quartic.G14118
open CAP CAP.Slab.K CAP.Quartic.K CAP.Quartic.V
theorem g1 : globV E Ue 15 6 = true := by decide +kernel
end N19.Quartic.G14118
