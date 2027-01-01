import Certificates.Valley.Coupled
import Certificates.Valley.G1431c

/-! # The tube of the chart `G1431` with a width that depends on the balance

The range of the balance is divided into finitely many parts; in each part the theorem of a tube with a constant width is used. Written by the search programs. -/

noncomputable section
namespace N19.Quartic
open N19.Near N19.Slab CAP CAP.Quartic CAP.Quartic.V
set_option maxHeartbeats 0

theorem G1431_bal_1 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111424508358820 Y) (h : tf G1431.A Y < -(26098821021696 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1431.ok.fr (G1431.chX d) G1431.tu id0 (ga := (256467 / 2097152)) (nu := (12739 / 4194304)) (dY := (684927 / 8388608)) (dF := (743945 / 4194304)) (b := (3198685 / 8388608)) (x := (7216135 / 16777216)) (x1 := (207085 / 1048576)) (x2 := (1625169 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1431.r2v]; norm_num) m b h

theorem G1431_bal_2 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111430005916959 Y) (h : tf G1431.A Y < -(26100224114688 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1431.ok.fr (G1431.chX d) G1431.tu id0 (ga := (256467 / 2097152)) (nu := (12739 / 4194304)) (dY := (1812147 / 16777216)) (dF := (2961507 / 16777216)) (b := (3412695 / 8388608)) (x := (7698935 / 16777216)) (x1 := (1771771 / 8388608)) (x2 := (1735849 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1431.r2v]; norm_num) m b h

theorem G1431_bal_3 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111435503475098 Y) (h : tf G1431.A Y < -(26101413101568 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1431.ok.fr (G1431.chX d) G1431.tu id0 (ga := (256467 / 2097152)) (nu := (12739 / 4194304)) (dY := (1082965 / 8388608)) (dF := (737353 / 4194304)) (b := (3583539 / 8388608)) (x := (4042177 / 8388608)) (x1 := (932023 / 4194304)) (x2 := (3648781 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1431.r2v]; norm_num) m b h

theorem G1431_bal_4 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111441001033237 Y) (h : tf G1431.A Y < -(26102480781312 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1431.ok.fr (G1431.chX d) G1431.tu id0 (ga := (256467 / 2097152)) (nu := (12739 / 4194304)) (dY := (617385 / 4194304)) (dF := (2938551 / 16777216)) (b := (7459827 / 16777216)) (x := (4207285 / 8388608)) (x1 := (3886775 / 16777216)) (x2 := (1900383 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1431.r2v]; norm_num) m b h

theorem G1431_bal_5 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111446498591376 Y) (h : tf G1431.A Y < -(26103467556864 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1431.ok.fr (G1431.chX d) G1431.tu id0 (ga := (256467 / 2097152)) (nu := (12739 / 4194304)) (dY := (684927 / 4194304)) (dF := (2928513 / 16777216)) (b := (7719957 / 16777216)) (x := (8707993 / 16777216)) (x1 := (4028217 / 16777216)) (x2 := (3936023 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1431.r2v]; norm_num) m b h

theorem G1431_bal_6 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111451996149515 Y) (h : tf G1431.A Y < -(26104395448320 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1431.ok.fr (G1431.chX d) G1431.tu id0 (ga := (256467 / 2097152)) (nu := (12739 / 4194304)) (dY := (373191 / 2097152)) (dF := (1459537 / 8388608)) (b := (3978169 / 8388608)) (x := (8974627 / 16777216)) (x1 := (2078553 / 8388608)) (x2 := (1014775 / 4194304))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1431.r2v]; norm_num) m b h

theorem G1431_bal_7 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111457493707654 Y) (h : tf G1431.A Y < -(26105278021632 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1431.ok.fr (G1431.chX d) G1431.tu id0 (ga := (256467 / 2097152)) (nu := (12739 / 4194304)) (dY := (3212593 / 16777216)) (dF := (181881 / 1048576)) (b := (8174425 / 16777216)) (x := (4610313 / 8388608)) (x1 := (4276327 / 16777216)) (x2 := (4172797 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1431.r2v]; norm_num) m b h

theorem G1431_bal_8 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111462991265792 Y) (h : tf G1431.A Y < -(26106124222464 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1431.ok.fr (G1431.chX d) G1431.tu id0 (ga := (256467 / 2097152)) (nu := (12739 / 4194304)) (dY := (3424635 / 16777216)) (dF := (181343 / 1048576)) (b := (8377859 / 16777216)) (x := (590631 / 1048576)) (x1 := (4387803 / 16777216)) (x2 := (4278979 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1431.r2v]; norm_num) m b h

theorem G1431_bal_9 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111468488823931 Y) (h : tf G1431.A Y < -(26106940538880 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1431.ok.fr (G1431.chX d) G1431.tu id0 (ga := (256467 / 2097152)) (nu := (12739 / 4194304)) (dY := (3624293 / 16777216)) (dF := (22603 / 131072)) (b := (8569213 / 16777216)) (x := (9665941 / 16777216)) (x1 := (2246447 / 8388608)) (x2 := (4378967 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1431.r2v]; norm_num) m b h

theorem G1431_bal_11 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111479483940209 Y) (h : tf G1431.A Y < -(26108501114880 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1431.ok.fr (G1431.chX d) G1431.tu id0 (ga := (256467 / 2097152)) (nu := (12739 / 4194304)) (dY := (3993777 / 16777216)) (dF := (2877309 / 16777216)) (b := (4461411 / 8388608)) (x := (5032403 / 8388608)) (x1 := (4687697 / 16777216)) (x2 := (570503 / 2097152))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1431.r2v]; norm_num) m b h

theorem G1431_bal_14 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111495976614626 Y) (h : tf G1431.A Y < -(26110705188864 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1431.ok.fr (G1431.chX d) G1431.tu id0 (ga := (256467 / 2097152)) (nu := (12739 / 4194304)) (dY := (4491367 / 16777216)) (dF := (356861 / 2097152)) (b := (9397991 / 16777216)) (x := (10600789 / 16777216)) (x1 := (309419 / 1048576)) (x2 := (1203321 / 4194304))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1431.r2v]; norm_num) m b h

theorem G1431_bal_18 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111517966847181 Y) (h : tf G1431.A Y < -(26113462321152 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1431.ok.fr (G1431.chX d) G1431.tu id0 (ga := (256467 / 2097152)) (nu := (12739 / 4194304)) (dY := (5079555 / 16777216)) (dF := (2826841 / 16777216)) (b := (2489533 / 4194304)) (x := (2808155 / 4194304)) (x1 := (5262579 / 16777216)) (x2 := (5107993 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1431.r2v]; norm_num) m b h

theorem G1431_bal_23 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111545454637876 Y) (h : tf G1431.A Y < -(26116705468416 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1431.ok.fr (G1431.chX d) G1431.tu id0 (ga := (256467 / 2097152)) (nu := (12739 / 4194304)) (dY := (5730511 / 16777216)) (dF := (1396925 / 8388608)) (b := (10576097 / 16777216)) (x := (11929675 / 16777216)) (x1 := (5608975 / 16777216)) (x2 := (2717119 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1431.r2v]; norm_num) m b h

/-- **The tube of the chart `G1431`, its width depends on the balance.** -/
theorem G1431.coupled {X Y : Config} (d : Dones X) (m : Min X Y) (bal : InB T0 rBw Y)
    (test : 16 + tf G1431.A Y / 98304 + (3125 / 24576) * balanceValue T0 Y < (176459233733116529 / 13510798882111488)) : Good X Y := by
  have low := balance_floor id0 m.unit
  by_cases b1 : balanceValue T0 Y ≤ (111424508358820 : ℝ) / 2 ^ 40
  · exact G1431_bal_1 d m b1 (by linarith only [test, low])
  have low := lt_of_not_ge b1
  by_cases b2 : balanceValue T0 Y ≤ (111430005916959 : ℝ) / 2 ^ 40
  · exact G1431_bal_2 d m b2 (by linarith only [test, low])
  have low := lt_of_not_ge b2
  by_cases b3 : balanceValue T0 Y ≤ (111435503475098 : ℝ) / 2 ^ 40
  · exact G1431_bal_3 d m b3 (by linarith only [test, low])
  have low := lt_of_not_ge b3
  by_cases b4 : balanceValue T0 Y ≤ (111441001033237 : ℝ) / 2 ^ 40
  · exact G1431_bal_4 d m b4 (by linarith only [test, low])
  have low := lt_of_not_ge b4
  by_cases b5 : balanceValue T0 Y ≤ (111446498591376 : ℝ) / 2 ^ 40
  · exact G1431_bal_5 d m b5 (by linarith only [test, low])
  have low := lt_of_not_ge b5
  by_cases b6 : balanceValue T0 Y ≤ (111451996149515 : ℝ) / 2 ^ 40
  · exact G1431_bal_6 d m b6 (by linarith only [test, low])
  have low := lt_of_not_ge b6
  by_cases b7 : balanceValue T0 Y ≤ (111457493707654 : ℝ) / 2 ^ 40
  · exact G1431_bal_7 d m b7 (by linarith only [test, low])
  have low := lt_of_not_ge b7
  by_cases b8 : balanceValue T0 Y ≤ (111462991265792 : ℝ) / 2 ^ 40
  · exact G1431_bal_8 d m b8 (by linarith only [test, low])
  have low := lt_of_not_ge b8
  by_cases b9 : balanceValue T0 Y ≤ (111468488823931 : ℝ) / 2 ^ 40
  · exact G1431_bal_9 d m b9 (by linarith only [test, low])
  have low := lt_of_not_ge b9
  by_cases b11 : balanceValue T0 Y ≤ (111479483940209 : ℝ) / 2 ^ 40
  · exact G1431_bal_11 d m b11 (by linarith only [test, low])
  have low := lt_of_not_ge b11
  by_cases b14 : balanceValue T0 Y ≤ (111495976614626 : ℝ) / 2 ^ 40
  · exact G1431_bal_14 d m b14 (by linarith only [test, low])
  have low := lt_of_not_ge b14
  by_cases b18 : balanceValue T0 Y ≤ (111517966847181 : ℝ) / 2 ^ 40
  · exact G1431_bal_18 d m b18 (by linarith only [test, low])
  have low := lt_of_not_ge b18
  exact G1431_bal_23 d m (le_trans bal (by norm_num [rBw])) (by linarith only [test, low])

end N19.Quartic
