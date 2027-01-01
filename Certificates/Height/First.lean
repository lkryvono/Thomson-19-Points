import N19.Two.Cap
import Certificates.Height.C06

namespace N19.Two

theorem s10 : S10 := by
  intro Y hY hU
  have h := cap_of_check C06 hY hU
  norm_num [capData] at h ⊢
  exact h

end N19.Two
