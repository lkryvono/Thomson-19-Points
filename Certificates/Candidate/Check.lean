import Certificates.Candidate.CheckW
import Certificates.Candidate.CheckV
import Certificates.Candidate.CheckM
import Certificates.Candidate.CheckD
import Certificates.Candidate.CheckP
import N19.Hull.Adjacency

/-! The kernel checks for the reference configuration. -/

namespace N19.Ref
set_option maxRecDepth 100000

theorem hess_ok : ∀ k : Fin 9, hessRow k = true := by
  intro k; fin_cases k
  exacts [hess0, hess1, hess2, hess3, hess4, hess5, hess6, hess7, hess8]
theorem isEdge_row : ∀ i j : Fin 19, isEdge i j = CaseGeometry.adjacent refRow i j := by decide +kernel
theorem refRow_symm : ∀ i j : Fin 19, CaseGeometry.adjacent refRow i j = CaseGeometry.adjacent refRow j i := by decide +kernel
theorem refRow_diag : ∀ i : Fin 19, CaseGeometry.adjacent refRow i i = false := by decide +kernel
theorem isEdge_card : (Finset.univ.filter fun p : Fin 19 × Fin 19 => p.1 < p.2 ∧ isEdge p.1 p.2 = true).card = 50 := by
  decide +kernel

end N19.Ref
