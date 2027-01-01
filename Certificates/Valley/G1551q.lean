import Certificates.Valley.Coupled
import Certificates.Valley.G1551c

/-! # The tube of the chart `G1551` with a width that depends on the balance

The range of the balance is divided into finitely many parts; in each part the theorem of a tube with a constant width is used. Written by the search programs. -/

noncomputable section
namespace N19.Quartic
open N19.Near N19.Slab CAP CAP.Quartic CAP.Quartic.V
set_option maxHeartbeats 0

theorem G1551_bal_1 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111424508358820 Y) (h : tf G1551.A Y < -(26089566191616 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1551.ok.fr (G1551.chX d) G1551.tu id0 (ga := (286519 / 2097152)) (nu := (7099 / 2097152)) (dY := (684927 / 8388608)) (dF := (3069925 / 16777216)) (b := (6731931 / 16777216)) (x := (481683 / 1048576)) (x1 := (3495449 / 16777216)) (x2 := (855871 / 4194304))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1551.r2v]; norm_num) m b h

theorem G1551_bal_2 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111430005916959 Y) (h : tf G1551.A Y < -(26091045076992 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1551.ok.fr (G1551.chX d) G1551.tu id0 (ga := (286519 / 2097152)) (nu := (7099 / 2097152)) (dY := (1812147 / 16777216)) (dF := (3054881 / 16777216)) (b := (1789795 / 4194304)) (x := (1024507 / 2097152)) (x1 := (1863195 / 8388608)) (x2 := (1822437 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1551.r2v]; norm_num) m b h

theorem G1551_bal_3 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111435503475098 Y) (h : tf G1551.A Y < -(26092294717440 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1551.ok.fr (G1551.chX d) G1551.tu id0 (ga := (286519 / 2097152)) (nu := (7099 / 2097152)) (dY := (1082965 / 8388608)) (dF := (3042169 / 16777216)) (b := (7500251 / 16777216)) (x := (8586525 / 16777216)) (x1 := (3911561 / 16777216)) (x2 := (3821983 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1551.r2v]; norm_num) m b h

theorem G1551_bal_4 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111441001033237 Y) (h : tf G1551.A Y < -(26093414596608 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1551.ok.fr (G1551.chX d) G1551.tu id0 (ga := (286519 / 2097152)) (nu := (7099 / 2097152)) (dY := (617385 / 4194304)) (dF := (3030777 / 16777216)) (b := (7792469 / 16777216)) (x := (4460533 / 8388608)) (x1 := (4070787 / 16777216)) (x2 := (3973991 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1551.r2v]; norm_num) m b h

theorem G1551_bal_5 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111446498591376 Y) (h : tf G1551.A Y < -(26094447968256 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1551.ok.fr (G1551.chX d) G1551.tu id0 (ga := (286519 / 2097152)) (nu := (7099 / 2097152)) (dY := (684927 / 4194304)) (dF := (3020265 / 16777216)) (b := (8052125 / 16777216)) (x := (1152291 / 2097152)) (x1 := (263295 / 1048576)) (x2 := (2054635 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1551.r2v]; norm_num) m b h

theorem G1551_bal_6 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111451996149515 Y) (h : tf G1551.A Y < -(26095418327040 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1551.ok.fr (G1551.chX d) G1551.tu id0 (ga := (286519 / 2097152)) (nu := (7099 / 2097152)) (dY := (373191 / 2097152)) (dF := (1505197 / 8388608)) (b := (4144037 / 8388608)) (x := (4744225 / 8388608)) (x1 := (4342063 / 16777216)) (x2 := (264523 / 1048576))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1551.r2v]; norm_num) m b h

theorem G1551_bal_7 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111457493707654 Y) (h : tf G1551.A Y < -(26096340221952 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1551.ok.fr (G1551.chX d) G1551.tu id0 (ga := (286519 / 2097152)) (nu := (7099 / 2097152)) (dY := (3212593 / 16777216)) (dF := (375127 / 2097152)) (b := (8505761 / 16777216)) (x := (9737665 / 16777216)) (x1 := (1115427 / 4194304)) (x2 := (1086521 / 4194304))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1551.r2v]; norm_num) m b h

theorem G1551_bal_8 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111462991265792 Y) (h : tf G1551.A Y < -(26097223188480 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1551.ok.fr (G1551.chX d) G1551.tu id0 (ga := (286519 / 2097152)) (nu := (7099 / 2097152)) (dY := (3424635 / 16777216)) (dF := (1496017 / 8388608)) (b := (8708821 / 16777216)) (x := (4985067 / 8388608)) (x1 := (285849 / 1048576)) (x2 := (2226143 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1551.r2v]; norm_num) m b h

theorem G1551_bal_10 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111473986382070 Y) (h : tf G1551.A Y < -(26098898190336 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1551.ok.fr (G1551.chX d) G1551.tu id0 (ga := (286519 / 2097152)) (nu := (7099 / 2097152)) (dY := (3813513 / 16777216)) (dF := (2974995 / 16777216)) (b := (2270165 / 4194304)) (x := (10395827 / 16777216)) (x1 := (4779133 / 16777216)) (x2 := (2323539 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1551.r2v]; norm_num) m b h

theorem G1551_bal_12 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111484981498348 Y) (h : tf G1551.A Y < -(26100479803392 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1551.ok.fr (G1551.chX d) G1551.tu id0 (ga := (286519 / 2097152)) (nu := (7099 / 2097152)) (dY := (4166249 / 16777216)) (dF := (1479453 / 8388608)) (b := (9417307 / 16777216)) (x := (10781231 / 16777216)) (x1 := (620749 / 2097152)) (x2 := (2411897 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1551.r2v]; norm_num) m b h

theorem G1551_bal_15 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111501474172765 Y) (h : tf G1551.A Y < -(26102723198976 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1551.ok.fr (G1551.chX d) G1551.tu id0 (ga := (286519 / 2097152)) (nu := (7099 / 2097152)) (dY := (4645401 / 16777216)) (dF := (2936085 / 16777216)) (b := (4936819 / 8388608)) (x := (5651827 / 8388608)) (x1 := (5220453 / 16777216)) (x2 := (5063883 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1551.r2v]; norm_num) m b h

theorem G1551_bal_20 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111528961963459 Y) (h : tf G1551.A Y < -(26106218102784 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1551.ok.fr (G1551.chX d) G1551.tu id0 (ga := (286519 / 2097152)) (nu := (7099 / 2097152)) (dY := (5349451 / 16777216)) (dF := (2900533 / 16777216)) (b := (1317767 / 2097152)) (x := (12068971 / 16777216)) (x1 := (5595671 / 16777216)) (x2 := (1354189 / 4194304))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1551.r2v]; norm_num) m b h

theorem G1551_bal_23 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111545454637876 Y) (h : tf G1551.A Y < -(26108208365568 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1551.ok.fr (G1551.chX d) G1551.tu id0 (ga := (286519 / 2097152)) (nu := (7099 / 2097152)) (dY := (5730511 / 16777216)) (dF := (2880287 / 16777216)) (b := (5451475 / 8388608)) (x := (12482043 / 16777216)) (x1 := (1449853 / 4194304)) (x2 := (350487 / 1048576))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1551.r2v]; norm_num) m b h

/-- **The tube of the chart `G1551`, its width depends on the balance.** -/
theorem G1551.coupled {X Y : Config} (d : Dones X) (m : Min X Y) (bal : InB T0 rBw Y)
    (test : 16 + tf G1551.A Y / 98304 + (6625 / 49152) * balanceValue T0 Y < (373961164738004269 / 27021597764222976)) : Good X Y := by
  have low := balance_floor id0 m.unit
  by_cases b1 : balanceValue T0 Y ≤ (111424508358820 : ℝ) / 2 ^ 40
  · exact G1551_bal_1 d m b1 (by linarith only [test, low])
  have low := lt_of_not_ge b1
  by_cases b2 : balanceValue T0 Y ≤ (111430005916959 : ℝ) / 2 ^ 40
  · exact G1551_bal_2 d m b2 (by linarith only [test, low])
  have low := lt_of_not_ge b2
  by_cases b3 : balanceValue T0 Y ≤ (111435503475098 : ℝ) / 2 ^ 40
  · exact G1551_bal_3 d m b3 (by linarith only [test, low])
  have low := lt_of_not_ge b3
  by_cases b4 : balanceValue T0 Y ≤ (111441001033237 : ℝ) / 2 ^ 40
  · exact G1551_bal_4 d m b4 (by linarith only [test, low])
  have low := lt_of_not_ge b4
  by_cases b5 : balanceValue T0 Y ≤ (111446498591376 : ℝ) / 2 ^ 40
  · exact G1551_bal_5 d m b5 (by linarith only [test, low])
  have low := lt_of_not_ge b5
  by_cases b6 : balanceValue T0 Y ≤ (111451996149515 : ℝ) / 2 ^ 40
  · exact G1551_bal_6 d m b6 (by linarith only [test, low])
  have low := lt_of_not_ge b6
  by_cases b7 : balanceValue T0 Y ≤ (111457493707654 : ℝ) / 2 ^ 40
  · exact G1551_bal_7 d m b7 (by linarith only [test, low])
  have low := lt_of_not_ge b7
  by_cases b8 : balanceValue T0 Y ≤ (111462991265792 : ℝ) / 2 ^ 40
  · exact G1551_bal_8 d m b8 (by linarith only [test, low])
  have low := lt_of_not_ge b8
  by_cases b10 : balanceValue T0 Y ≤ (111473986382070 : ℝ) / 2 ^ 40
  · exact G1551_bal_10 d m b10 (by linarith only [test, low])
  have low := lt_of_not_ge b10
  by_cases b12 : balanceValue T0 Y ≤ (111484981498348 : ℝ) / 2 ^ 40
  · exact G1551_bal_12 d m b12 (by linarith only [test, low])
  have low := lt_of_not_ge b12
  by_cases b15 : balanceValue T0 Y ≤ (111501474172765 : ℝ) / 2 ^ 40
  · exact G1551_bal_15 d m b15 (by linarith only [test, low])
  have low := lt_of_not_ge b15
  by_cases b20 : balanceValue T0 Y ≤ (111528961963459 : ℝ) / 2 ^ 40
  · exact G1551_bal_20 d m b20 (by linarith only [test, low])
  have low := lt_of_not_ge b20
  exact G1551_bal_23 d m (le_trans bal (by norm_num [rBw])) (by linarith only [test, low])

end N19.Quartic
