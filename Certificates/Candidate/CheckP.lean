import Certificates.Candidate.Data

/-! Kernel check: inner products of all pairs. -/

namespace N19.Ref
set_option maxRecDepth 100000
theorem pair_ok : pairCheck = true := by decide +kernel
end N19.Ref
