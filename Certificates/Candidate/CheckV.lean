import Certificates.Candidate.Data

/-! Kernel check: second derivatives of the energy on the box of `Critical`, second part. -/

namespace N19.Ref
set_option maxRecDepth 100000
theorem hess7 : hessRow 7 = true := by decide +kernel
theorem hess8 : hessRow 8 = true := by decide +kernel
end N19.Ref
