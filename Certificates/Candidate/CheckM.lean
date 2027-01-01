import Certificates.Candidate.Data

/-! Kernel check: the gradient at the stored centre. -/

namespace N19.Ref
set_option maxRecDepth 100000
theorem mid_ok : midCheck = true := by decide +kernel
end N19.Ref
