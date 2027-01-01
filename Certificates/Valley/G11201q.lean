import Certificates.Valley.Coupled
import Certificates.Valley.G11201c

/-! # The tube of the chart `G11201` with a width that depends on the balance

The range of the balance is divided into finitely many parts; in each part the theorem of a tube with a constant width is used. Written by the search programs. -/

noncomputable section
namespace N19.Quartic
open N19.Near N19.Slab CAP CAP.Quartic CAP.Quartic.V
set_option maxHeartbeats 0

theorem G11201_bal_1 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111424508358820 Y) (h : tf G11201.A Y < -(26098897207296 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11201.ok.fr (G11201.chX d) G11201.tu id0 (ga := (1006641 / 8388608)) (nu := (12651 / 4194304)) (dY := (684927 / 8388608)) (dF := (2975005 / 16777216)) (b := (6358141 / 16777216)) (x := (3581853 / 8388608)) (x1 := (3292169 / 16777216)) (x2 := (1615033 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11201.r2v]; norm_num) m b h

theorem G11201_bal_2 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111430005916959 Y) (h : tf G11201.A Y < -(26100291649536 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11201.ok.fr (G11201.chX d) G11201.tu id0 (ga := (1006641 / 8388608)) (nu := (12651 / 4194304)) (dY := (1812147 / 16777216)) (dF := (740205 / 4194304)) (b := (6786249 / 16777216)) (x := (3823027 / 8388608)) (x1 := (880569 / 4194304)) (x2 := (3451423 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11201.r2v]; norm_num) m b h

theorem G11201_bal_3 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111435503475098 Y) (h : tf G11201.A Y < -(26101473755136 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11201.ok.fr (G11201.chX d) G11201.tu id0 (ga := (1006641 / 8388608)) (nu := (12651 / 4194304)) (dY := (1082965 / 8388608)) (dF := (2948795 / 16777216)) (b := (7128007 / 16777216)) (x := (1003889 / 2097152)) (x1 := (926691 / 4194304)) (x2 := (453563 / 2097152))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11201.r2v]; norm_num) m b h

theorem G11201_bal_4 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111441001033237 Y) (h : tf G11201.A Y < -(26102535340032 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11201.ok.fr (G11201.chX d) G11201.tu id0 (ga := (1006641 / 8388608)) (nu := (12651 / 4194304)) (dY := (617385 / 4194304)) (dF := (734499 / 4194304)) (b := (3710409 / 8388608)) (x := (4180511 / 8388608)) (x1 := (1932697 / 8388608)) (x2 := (3780487 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11201.r2v]; norm_num) m b h

theorem G11201_bal_5 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111446498591376 Y) (h : tf G11201.A Y < -(26103516807168 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11201.ok.fr (G11201.chX d) G11201.tu id0 (ga := (1006641 / 8388608)) (nu := (12651 / 4194304)) (dY := (684927 / 4194304)) (dF := (732003 / 4194304)) (b := (3840501 / 8388608)) (x := (4327085 / 8388608)) (x1 := (1001697 / 4194304)) (x2 := (3915741 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11201.r2v]; norm_num) m b h

theorem G11201_bal_6 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111451996149515 Y) (h : tf G11201.A Y < -(26104439881728 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11201.ok.fr (G11201.chX d) G11201.tu id0 (ga := (1006641 / 8388608)) (nu := (12651 / 4194304)) (dY := (373191 / 2097152)) (dF := (1459311 / 8388608)) (b := (989679 / 2097152)) (x := (2230139 / 4194304)) (x1 := (2067817 / 8388608)) (x2 := (126213 / 524288))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11201.r2v]; norm_num) m b h

theorem G11201_bal_7 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111457493707654 Y) (h : tf G11201.A Y < -(26105317933056 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11201.ok.fr (G11201.chX d) G11201.tu id0 (ga := (1006641 / 8388608)) (nu := (12651 / 4194304)) (dY := (3212593 / 16777216)) (dF := (1454845 / 8388608)) (b := (8135565 / 16777216)) (x := (4583163 / 8388608)) (x1 := (4254813 / 16777216)) (x2 := (4152511 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11201.r2v]; norm_num) m b h

theorem G11201_bal_8 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111462991265792 Y) (h : tf G11201.A Y < -(26106160005120 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11201.ok.fr (G11201.chX d) G11201.tu id0 (ga := (1006641 / 8388608)) (nu := (12651 / 4194304)) (dY := (3424635 / 16777216)) (dF := (725281 / 4194304)) (b := (8339041 / 16777216)) (x := (4697791 / 8388608)) (x1 := (2183125 / 8388608)) (x2 := (4258691 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11201.r2v]; norm_num) m b h

theorem G11201_bal_10 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111473986382070 Y) (h : tf G11201.A Y < -(26107759706112 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11201.ok.fr (G11201.chX d) G11201.tu id0 (ga := (1006641 / 8388608)) (nu := (12651 / 4194304)) (dY := (3813513 / 16777216)) (dF := (2884851 / 16777216)) (b := (4355823 / 8388608)) (x := (9815395 / 16777216)) (x1 := (4570979 / 16777216)) (x2 := (1113361 / 4194304))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11201.r2v]; norm_num) m b h

theorem G11201_bal_12 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111484981498348 Y) (h : tf G11201.A Y < -(26109272801280 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11201.ok.fr (G11201.chX d) G11201.tu id0 (ga := (1006641 / 8388608)) (nu := (12651 / 4194304)) (dY := (4166249 / 16777216)) (dF := (2869459 / 16777216)) (b := (4524495 / 8388608)) (x := (1274435 / 2097152)) (x1 := (2378541 / 8388608)) (x2 := (4630121 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11201.r2v]; norm_num) m b h

theorem G11201_bal_15 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111501474172765 Y) (h : tf G11201.A Y < -(26111422906368 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11201.ok.fr (G11201.chX d) G11201.tu id0 (ga := (1006641 / 8388608)) (nu := (12651 / 4194304)) (dY := (4645401 / 16777216)) (dF := (2847587 / 16777216)) (b := (4753135 / 8388608)) (x := (1338837 / 2097152)) (x1 := (5010491 / 16777216)) (x2 := (4870155 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11201.r2v]; norm_num) m b h

theorem G11201_bal_20 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111528961963459 Y) (h : tf G11201.A Y < -(26114779987968 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11201.ok.fr (G11201.chX d) G11201.tu id0 (ga := (1006641 / 8388608)) (nu := (12651 / 4194304)) (dY := (5349451 / 16777216)) (dF := (2813437 / 16777216)) (b := (5088085 / 8388608)) (x := (11465471 / 16777216)) (x1 := (673015 / 2097152)) (x2 := (1305735 / 4194304))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11201.r2v]; norm_num) m b h

theorem G11201_bal_23 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111545454637876 Y) (h : tf G11201.A Y < -(26116695441408 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11201.ok.fr (G11201.chX d) G11201.tu id0 (ga := (1006641 / 8388608)) (nu := (12651 / 4194304)) (dY := (5730511 / 16777216)) (dF := (87311 / 524288)) (b := (10537745 / 16777216)) (x := (11872857 / 16777216)) (x1 := (174593 / 524288)) (x2 := (5413925 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11201.r2v]; norm_num) m b h

/-- **The tube of the chart `G11201`, its width depends on the balance.** -/
theorem G11201.coupled {X Y : Config} (d : Dones X) (m : Min X Y) (bal : InB T0 rBw Y)
    (test : 16 + tf G11201.A Y / 98304 + (3125 / 24576) * balanceValue T0 Y < (176458786788082289 / 13510798882111488)) : Good X Y := by
  have low := balance_floor id0 m.unit
  by_cases b1 : balanceValue T0 Y ≤ (111424508358820 : ℝ) / 2 ^ 40
  · exact G11201_bal_1 d m b1 (by linarith only [test, low])
  have low := lt_of_not_ge b1
  by_cases b2 : balanceValue T0 Y ≤ (111430005916959 : ℝ) / 2 ^ 40
  · exact G11201_bal_2 d m b2 (by linarith only [test, low])
  have low := lt_of_not_ge b2
  by_cases b3 : balanceValue T0 Y ≤ (111435503475098 : ℝ) / 2 ^ 40
  · exact G11201_bal_3 d m b3 (by linarith only [test, low])
  have low := lt_of_not_ge b3
  by_cases b4 : balanceValue T0 Y ≤ (111441001033237 : ℝ) / 2 ^ 40
  · exact G11201_bal_4 d m b4 (by linarith only [test, low])
  have low := lt_of_not_ge b4
  by_cases b5 : balanceValue T0 Y ≤ (111446498591376 : ℝ) / 2 ^ 40
  · exact G11201_bal_5 d m b5 (by linarith only [test, low])
  have low := lt_of_not_ge b5
  by_cases b6 : balanceValue T0 Y ≤ (111451996149515 : ℝ) / 2 ^ 40
  · exact G11201_bal_6 d m b6 (by linarith only [test, low])
  have low := lt_of_not_ge b6
  by_cases b7 : balanceValue T0 Y ≤ (111457493707654 : ℝ) / 2 ^ 40
  · exact G11201_bal_7 d m b7 (by linarith only [test, low])
  have low := lt_of_not_ge b7
  by_cases b8 : balanceValue T0 Y ≤ (111462991265792 : ℝ) / 2 ^ 40
  · exact G11201_bal_8 d m b8 (by linarith only [test, low])
  have low := lt_of_not_ge b8
  by_cases b10 : balanceValue T0 Y ≤ (111473986382070 : ℝ) / 2 ^ 40
  · exact G11201_bal_10 d m b10 (by linarith only [test, low])
  have low := lt_of_not_ge b10
  by_cases b12 : balanceValue T0 Y ≤ (111484981498348 : ℝ) / 2 ^ 40
  · exact G11201_bal_12 d m b12 (by linarith only [test, low])
  have low := lt_of_not_ge b12
  by_cases b15 : balanceValue T0 Y ≤ (111501474172765 : ℝ) / 2 ^ 40
  · exact G11201_bal_15 d m b15 (by linarith only [test, low])
  have low := lt_of_not_ge b15
  by_cases b20 : balanceValue T0 Y ≤ (111528961963459 : ℝ) / 2 ^ 40
  · exact G11201_bal_20 d m b20 (by linarith only [test, low])
  have low := lt_of_not_ge b20
  exact G11201_bal_23 d m (le_trans bal (by norm_num [rBw])) (by linarith only [test, low])

end N19.Quartic
