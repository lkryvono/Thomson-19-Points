import Certificates.Candidate.Data

/-! Kernel check: digits of the parameters and of the energy. -/

namespace N19.Ref
set_option maxRecDepth 100000
theorem digit_ok : digitCheck = true := by decide +kernel
theorem energy_ok : energyCheck = true := by decide +kernel
end N19.Ref
