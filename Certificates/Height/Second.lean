import Certificates.Height.Step
import Certificates.Height.First
import N19.Two.Support
import Certificates.Height.NB0
import Certificates.Height.NB1
import Certificates.Height.NB2
import Certificates.Height.NB3

/-! S19: the cap height 0.74, from the energy with three marks in the supporting plane of least height. -/
noncomputable section
namespace N19.Two
open Finset
open scoped RealInnerProductSpace

theorem sB1 : stepOK nodeB1 nodeB0 (131/200) (131/200) (13239/1000000) (104436051/1000000000000) (4708) 1024 966 (11208) 1024 966 = true := by
  decide +kernel

theorem sB2 : stepOK nodeB2 nodeB1 (131/200) (131/200) (9023/1000000) (9338969/200000000000) (1820) 1024 979 (4708) 1024 966 = true := by
  decide +kernel

theorem sB3 : stepOK nodeB3 nodeB2 (131/200) (131/200) (3703/500000) (3874643/125000000000) (911) 1024 989 (1820) 1024 979 = true := by
  decide +kernel

theorem s19 (h7 : S07) : S19 := by
  intro Y hY
  by_contra no
  obtain ⟨hU, sp⟩ := h7 Y hY
  have sep : ∀ i j, i ≠ j → ((131/200 : ℚ) : ℝ) ≤ ‖Y i - Y j‖ := fun i j h => by
    have := (sp i j h).le; rw [chord] at this; push_cast; norm_num at this ⊢; exact this
  obtain ⟨n, H, hn, h0, h1, top, a, inj, ha⟩ := least_support (by norm_num) (s10 Y hY.1 hU.le) no
  have side : ∀ j, ((131/200 : ℚ) : ℝ) ≤ ‖Y (a j) - Y (a (j+1))‖ := fun j =>
    sep _ _ (inj.ne ((by decide : ∀ j : Fin 3, j ≠ j + 1) j))
  have S := @step Y hY hU.le (131/200) sep n hn a inj H top ha (131/200)
  rcases le_total H (nodeB1.h / nodeB1.N) with u1 | l1
  · refine S side (.of nodeB1_ok) (.of nodeB0_ok) nodeB1_side nodeB0_side sB1 ?_ u1
    rw [show nodeB0.h = 1360 from rfl, show nodeB0.N = 1889 from rfl]; norm_num at h0 ⊢; linarith
  rcases le_total H (nodeB2.h / nodeB2.N) with u2 | l2
  · exact S side (.of nodeB2_ok) (.of nodeB1_ok) nodeB2_side nodeB1_side sB2 l1 u2
  refine S side (.of nodeB3_ok) (.of nodeB2_ok) nodeB3_side nodeB2_side sB3 l2 ?_
  rw [show nodeB3.h = 1647 from rfl, show nodeB3.N = 2225 from rfl]; norm_num at h1 ⊢; linarith

end N19.Two
