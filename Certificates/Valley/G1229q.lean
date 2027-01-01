import Certificates.Valley.Coupled
import Certificates.Valley.G1229c

/-! # The tube of the chart `G1229` with a width that depends on the balance

The range of the balance is divided into finitely many parts; in each part the theorem of a tube with a constant width is used. Written by the search programs. -/

noncomputable section
namespace N19.Quartic
open N19.Near N19.Slab CAP CAP.Quartic CAP.Quartic.V
set_option maxHeartbeats 0

theorem G1229_bal_1 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111424508358820 Y) (h : tf G1229.A Y < -(26099653558272 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1229.ok.fr (G1229.chX d) G1229.tu id0 (ga := (891759 / 8388608)) (nu := (44525 / 16777216)) (dY := (684927 / 8388608)) (dF := (2967311 / 16777216)) (b := (6120683 / 16777216)) (x := (6793633 / 16777216)) (x1 := (3163163 / 16777216)) (x2 := (776843 / 4194304))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1229.r2v]; norm_num) m b h

theorem G1229_bal_2 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111430005916959 Y) (h : tf G1229.A Y < -(26100993638400 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1229.ok.fr (G1229.chX d) G1229.tu id0 (ga := (891759 / 8388608)) (nu := (44525 / 16777216)) (dY := (1812147 / 16777216)) (dF := (2953679 / 16777216)) (b := (204667 / 524288)) (x := (454339 / 1048576)) (x1 := (3392677 / 16777216)) (x2 := (3328707 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1229.r2v]; norm_num) m b h

theorem G1229_bal_3 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111435503475098 Y) (h : tf G1229.A Y < -(26102131998720 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1229.ok.fr (G1229.chX d) G1229.tu id0 (ga := (891759 / 8388608)) (nu := (44525 / 16777216)) (dY := (1082965 / 8388608)) (dF := (2942099 / 16777216)) (b := (6891547 / 16777216)) (x := (7649251 / 16777216)) (x1 := (3576679 / 16777216)) (x2 := (1752885 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1229.r2v]; norm_num) m b h

theorem G1229_bal_4 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111441001033237 Y) (h : tf G1229.A Y < -(26103156031488 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1229.ok.fr (G1229.chX d) G1229.tu id0 (ga := (891759 / 8388608)) (nu := (44525 / 16777216)) (dY := (617385 / 4194304)) (dF := (1465841 / 8388608)) (b := (1796185 / 4194304)) (x := (996835 / 2097152)) (x1 := (3734881 / 16777216)) (x2 := (457217 / 2097152))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1229.r2v]; norm_num) m b h

theorem G1229_bal_5 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111446498591376 Y) (h : tf G1229.A Y < -(26104103976960 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1229.ok.fr (G1229.chX d) G1229.tu id0 (ga := (891759 / 8388608)) (nu := (44525 / 16777216)) (dY := (684927 / 4194304)) (dF := (2922039 / 16777216)) (b := (7445265 / 16777216)) (x := (8263849 / 16777216)) (x1 := (1937943 / 8388608)) (x2 := (1896487 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1229.r2v]; norm_num) m b h

theorem G1229_bal_6 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111451996149515 Y) (h : tf G1229.A Y < -(26104996380672 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1229.ok.fr (G1229.chX d) G1229.tu id0 (ga := (891759 / 8388608)) (nu := (44525 / 16777216)) (dY := (373191 / 2097152)) (dF := (2912961 / 16777216)) (b := (7682007 / 16777216)) (x := (2131655 / 4194304)) (x1 := (1001093 / 4194304)) (x2 := (1958017 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1229.r2v]; norm_num) m b h

theorem G1229_bal_7 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111457493707654 Y) (h : tf G1229.A Y < -(26105846120448 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1229.ok.fr (G1229.chX d) G1229.tu id0 (ga := (891759 / 8388608)) (nu := (44525 / 16777216)) (dY := (3212593 / 16777216)) (dF := (2904317 / 16777216)) (b := (1975107 / 4194304)) (x := (274033 / 524288)) (x1 := (2061607 / 8388608)) (x2 := (2014857 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1229.r2v]; norm_num) m b h

theorem G1229_bal_8 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111462991265792 Y) (h : tf G1229.A Y < -(26106661650432 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1229.ok.fr (G1229.chX d) G1229.tu id0 (ga := (891759 / 8388608)) (nu := (44525 / 16777216)) (dY := (3424635 / 16777216)) (dF := (2896021 / 16777216)) (b := (4052087 / 8388608)) (x := (8995203 / 16777216)) (x1 := (4234331 / 16777216)) (x2 := (4135881 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1229.r2v]; norm_num) m b h

theorem G1229_bal_9 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111468488823931 Y) (h : tf G1229.A Y < -(26107448967168 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1229.ok.fr (G1229.chX d) G1229.tu id0 (ga := (891759 / 8388608)) (nu := (44525 / 16777216)) (dY := (3624293 / 16777216)) (dF := (722003 / 4194304)) (b := (8295823 / 16777216)) (x := (9207923 / 16777216)) (x1 := (542385 / 2097152)) (x2 := (2117927 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1229.r2v]; norm_num) m b h

theorem G1229_bal_11 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111479483940209 Y) (h : tf G1229.A Y < -(26108955770880 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1229.ok.fr (G1229.chX d) G1229.tu id0 (ga := (891759 / 8388608)) (nu := (44525 / 16777216)) (dY := (3993777 / 16777216)) (dF := (718171 / 4194304)) (b := (8649979 / 16777216)) (x := (9601017 / 16777216)) (x1 := (4533239 / 16777216)) (x2 := (276305 / 1048576))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1229.r2v]; norm_num) m b h

theorem G1229_bal_14 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111495976614626 Y) (h : tf G1229.A Y < -(26111087001600 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1229.ok.fr (G1229.chX d) G1229.tu id0 (ga := (891759 / 8388608)) (nu := (44525 / 16777216)) (dY := (4491367 / 16777216)) (dF := (712751 / 4194304)) (b := (9125889 / 16777216)) (x := (2532313 / 4194304)) (x1 := (4795355 / 16777216)) (x2 := (2335049 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1229.r2v]; norm_num) m b h

theorem G1229_bal_18 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111517966847181 Y) (h : tf G1229.A Y < -(26113757626368 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1229.ok.fr (G1229.chX d) G1229.tu id0 (ga := (891759 / 8388608)) (nu := (44525 / 16777216)) (dY := (5079555 / 16777216)) (dF := (2823837 / 16777216)) (b := (4843455 / 8388608)) (x := (2687989 / 4194304)) (x1 := (2553071 / 8388608)) (x2 := (310297 / 1048576))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1229.r2v]; norm_num) m b h

theorem G1229_bal_23 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111545454637876 Y) (h : tf G1229.A Y < -(26116904534016 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1229.ok.fr (G1229.chX d) G1229.tu id0 (ga := (891759 / 8388608)) (nu := (44525 / 16777216)) (dY := (5730511 / 16777216)) (dF := (2791825 / 16777216)) (b := (5152927 / 8388608)) (x := (11438951 / 16777216)) (x1 := (681411 / 2097152)) (x2 := (2645465 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1229.r2v]; norm_num) m b h

/-- **The tube of the chart `G1229`, its width depends on the balance.** -/
theorem G1229.coupled {X Y : Config} (d : Dones X) (m : Min X Y) (bal : InB T0 rBw Y)
    (test : 16 + tf G1229.A Y / 98304 + (125 / 1024) * balanceValue T0 Y < (7062040963186713 / 562949953421312)) : Good X Y := by
  have low := balance_floor id0 m.unit
  by_cases b1 : balanceValue T0 Y ≤ (111424508358820 : ℝ) / 2 ^ 40
  · exact G1229_bal_1 d m b1 (by linarith only [test, low])
  have low := lt_of_not_ge b1
  by_cases b2 : balanceValue T0 Y ≤ (111430005916959 : ℝ) / 2 ^ 40
  · exact G1229_bal_2 d m b2 (by linarith only [test, low])
  have low := lt_of_not_ge b2
  by_cases b3 : balanceValue T0 Y ≤ (111435503475098 : ℝ) / 2 ^ 40
  · exact G1229_bal_3 d m b3 (by linarith only [test, low])
  have low := lt_of_not_ge b3
  by_cases b4 : balanceValue T0 Y ≤ (111441001033237 : ℝ) / 2 ^ 40
  · exact G1229_bal_4 d m b4 (by linarith only [test, low])
  have low := lt_of_not_ge b4
  by_cases b5 : balanceValue T0 Y ≤ (111446498591376 : ℝ) / 2 ^ 40
  · exact G1229_bal_5 d m b5 (by linarith only [test, low])
  have low := lt_of_not_ge b5
  by_cases b6 : balanceValue T0 Y ≤ (111451996149515 : ℝ) / 2 ^ 40
  · exact G1229_bal_6 d m b6 (by linarith only [test, low])
  have low := lt_of_not_ge b6
  by_cases b7 : balanceValue T0 Y ≤ (111457493707654 : ℝ) / 2 ^ 40
  · exact G1229_bal_7 d m b7 (by linarith only [test, low])
  have low := lt_of_not_ge b7
  by_cases b8 : balanceValue T0 Y ≤ (111462991265792 : ℝ) / 2 ^ 40
  · exact G1229_bal_8 d m b8 (by linarith only [test, low])
  have low := lt_of_not_ge b8
  by_cases b9 : balanceValue T0 Y ≤ (111468488823931 : ℝ) / 2 ^ 40
  · exact G1229_bal_9 d m b9 (by linarith only [test, low])
  have low := lt_of_not_ge b9
  by_cases b11 : balanceValue T0 Y ≤ (111479483940209 : ℝ) / 2 ^ 40
  · exact G1229_bal_11 d m b11 (by linarith only [test, low])
  have low := lt_of_not_ge b11
  by_cases b14 : balanceValue T0 Y ≤ (111495976614626 : ℝ) / 2 ^ 40
  · exact G1229_bal_14 d m b14 (by linarith only [test, low])
  have low := lt_of_not_ge b14
  by_cases b18 : balanceValue T0 Y ≤ (111517966847181 : ℝ) / 2 ^ 40
  · exact G1229_bal_18 d m b18 (by linarith only [test, low])
  have low := lt_of_not_ge b18
  exact G1229_bal_23 d m (le_trans bal (by norm_num [rBw])) (by linarith only [test, low])

end N19.Quartic
