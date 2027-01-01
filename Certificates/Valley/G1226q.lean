import Certificates.Valley.Coupled
import Certificates.Valley.G1226c

/-! # The tube of the chart `G1226` with a width that depends on the balance

The range of the balance is divided into finitely many parts; in each part the theorem of a tube with a constant width is used. Written by the search programs. -/

noncomputable section
namespace N19.Quartic
open N19.Near N19.Slab CAP CAP.Quartic CAP.Quartic.V
set_option maxHeartbeats 0

theorem G1226_bal_1 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111424508358820 Y) (h : tf G1226.A Y < -(26115874406400 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1226.ok.fr (G1226.chX d) G1226.tu id0 (ga := (1006641 / 8388608)) (nu := (49859 / 16777216)) (dY := (684927 / 8388608)) (dF := (21893 / 131072)) (b := (193295 / 524288)) (x := (6958331 / 16777216)) (x1 := (3199453 / 16777216)) (x2 := (1570449 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1226.r2v]; norm_num) m b h

theorem G1226_bal_2 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111430005916959 Y) (h : tf G1226.A Y < -(26117231198208 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1226.ok.fr (G1226.chX d) G1226.tu id0 (ga := (1006641 / 8388608)) (nu := (49859 / 16777216)) (dY := (1812147 / 16777216)) (dF := (1394251 / 8388608)) (b := (6613931 / 16777216)) (x := (1860091 / 4194304)) (x1 := (3429291 / 16777216)) (x2 := (840561 / 4194304))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1226.r2v]; norm_num) m b h

theorem G1226_bal_3 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111435503475098 Y) (h : tf G1226.A Y < -(26118383124480 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1226.ok.fr (G1226.chX d) G1226.tu id0 (ga := (1006641 / 8388608)) (nu := (49859 / 16777216)) (dY := (1082965 / 8388608)) (dF := (173549 / 1048576)) (b := (1738999 / 4194304)) (x := (7825171 / 16777216)) (x1 := (3613563 / 16777216)) (x2 := (1769657 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1226.r2v]; norm_num) m b h

theorem G1226_bal_4 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111441001033237 Y) (h : tf G1226.A Y < -(26119418855424 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1226.ok.fr (G1226.chX d) G1226.tu id0 (ga := (1006641 / 8388608)) (nu := (49859 / 16777216)) (dY := (617385 / 4194304)) (dF := (345781 / 2097152)) (b := (3624535 / 8388608)) (x := (4077433 / 8388608)) (x1 := (1886003 / 8388608)) (x2 := (461411 / 2097152))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1226.r2v]; norm_num) m b h

theorem G1226_bal_5 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111446498591376 Y) (h : tf G1226.A Y < -(26120377221120 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1226.ok.fr (G1226.chX d) G1226.tu id0 (ga := (1006641 / 8388608)) (nu := (49859 / 16777216)) (dY := (684927 / 4194304)) (dF := (2756499 / 16777216)) (b := (7509489 / 16777216)) (x := (8447825 / 16777216)) (x1 := (3913233 / 16777216)) (x2 := (1913267 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1226.r2v]; norm_num) m b h

theorem G1226_bal_6 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111451996149515 Y) (h : tf G1226.A Y < -(26121279258624 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1226.ok.fr (G1226.chX d) G1226.tu id0 (ga := (1006641 / 8388608)) (nu := (49859 / 16777216)) (dY := (373191 / 2097152)) (dF := (2747323 / 16777216)) (b := (7746133 / 16777216)) (x := (4357019 / 8388608)) (x1 := (2020963 / 8388608)) (x2 := (1974801 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1226.r2v]; norm_num) m b h

theorem G1226_bal_7 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111457493707654 Y) (h : tf G1226.A Y < -(26122137944064 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1226.ok.fr (G1226.chX d) G1226.tu id0 (ga := (1006641 / 8388608)) (nu := (49859 / 16777216)) (dY := (3212593 / 16777216)) (dF := (684647 / 4194304)) (b := (7964463 / 16777216)) (x := (8959649 / 16777216)) (x1 := (4160963 / 16777216)) (x2 := (507911 / 2097152))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1226.r2v]; norm_num) m b h

theorem G1226_bal_8 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111462991265792 Y) (h : tf G1226.A Y < -(26122961829888 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1226.ok.fr (G1226.chX d) G1226.tu id0 (ga := (1006641 / 8388608)) (nu := (49859 / 16777216)) (dY := (3424635 / 16777216)) (dF := (2730207 / 16777216)) (b := (2042031 / 4194304)) (x := (4594379 / 8388608)) (x1 := (4272267 / 16777216)) (x2 := (2084731 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1226.r2v]; norm_num) m b h

theorem G1226_bal_10 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111473986382070 Y) (h : tf G1226.A Y < -(26124528205824 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1226.ok.fr (G1226.chX d) G1226.tu id0 (ga := (1006641 / 8388608)) (nu := (49859 / 16777216)) (dY := (3813513 / 16777216)) (dF := (2714273 / 16777216)) (b := (2135267 / 4194304)) (x := (9608303 / 16777216)) (x1 := (279797 / 1048576)) (x2 := (4364201 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1226.r2v]; norm_num) m b h

theorem G1226_bal_12 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111484981498348 Y) (h : tf G1226.A Y < -(26126011121664 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1226.ok.fr (G1226.chX d) G1226.tu id0 (ga := (1006641 / 8388608)) (nu := (49859 / 16777216)) (dY := (4166249 / 16777216)) (dF := (674797 / 4194304)) (b := (8878719 / 16777216)) (x := (624259 / 1048576)) (x1 := (4662631 / 16777216)) (x2 := (4540865 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1226.r2v]; norm_num) m b h

theorem G1226_bal_15 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111501474172765 Y) (h : tf G1226.A Y < -(26128120037376 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1226.ok.fr (G1226.chX d) G1226.tu id0 (ga := (1006641 / 8388608)) (nu := (49859 / 16777216)) (dY := (4645401 / 16777216)) (dF := (2677735 / 16777216)) (b := (4668209 / 8388608)) (x := (5251517 / 8388608)) (x1 := (2457867 / 8388608)) (x2 := (298805 / 1048576))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1226.r2v]; norm_num) m b h

theorem G1226_bal_20 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111528961963459 Y) (h : tf G1226.A Y < -(26131416563712 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1226.ok.fr (G1226.chX d) G1226.tu id0 (ga := (1006641 / 8388608)) (nu := (49859 / 16777216)) (dY := (5349451 / 16777216)) (dF := (2644201 / 16777216)) (b := (5003467 / 8388608)) (x := (5628667 / 8388608)) (x1 := (5288909 / 16777216)) (x2 := (1283409 / 4194304))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1226.r2v]; norm_num) m b h

theorem G1226_bal_23 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111545454637876 Y) (h : tf G1226.A Y < -(26133299085312 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1226.ok.fr (G1226.chX d) G1226.tu id0 (ga := (1006641 / 8388608)) (nu := (49859 / 16777216)) (dY := (5730511 / 16777216)) (dF := (2625051 / 16777216)) (b := (2592211 / 4194304)) (x := (11664465 / 16777216)) (x1 := (2745759 / 8388608)) (x2 := (2662303 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1226.r2v]; norm_num) m b h

/-- **The tube of the chart `G1226`, its width depends on the balance.** -/
theorem G1226.coupled {X Y : Config} (d : Dones X) (m : Min X Y) (bal : InB T0 rBw Y)
    (test : 16 + tf G1226.A Y / 98304 + (6125 / 49152) * balanceValue T0 Y < (345676235092788425 / 27021597764222976)) : Good X Y := by
  have low := balance_floor id0 m.unit
  by_cases b1 : balanceValue T0 Y ≤ (111424508358820 : ℝ) / 2 ^ 40
  · exact G1226_bal_1 d m b1 (by linarith only [test, low])
  have low := lt_of_not_ge b1
  by_cases b2 : balanceValue T0 Y ≤ (111430005916959 : ℝ) / 2 ^ 40
  · exact G1226_bal_2 d m b2 (by linarith only [test, low])
  have low := lt_of_not_ge b2
  by_cases b3 : balanceValue T0 Y ≤ (111435503475098 : ℝ) / 2 ^ 40
  · exact G1226_bal_3 d m b3 (by linarith only [test, low])
  have low := lt_of_not_ge b3
  by_cases b4 : balanceValue T0 Y ≤ (111441001033237 : ℝ) / 2 ^ 40
  · exact G1226_bal_4 d m b4 (by linarith only [test, low])
  have low := lt_of_not_ge b4
  by_cases b5 : balanceValue T0 Y ≤ (111446498591376 : ℝ) / 2 ^ 40
  · exact G1226_bal_5 d m b5 (by linarith only [test, low])
  have low := lt_of_not_ge b5
  by_cases b6 : balanceValue T0 Y ≤ (111451996149515 : ℝ) / 2 ^ 40
  · exact G1226_bal_6 d m b6 (by linarith only [test, low])
  have low := lt_of_not_ge b6
  by_cases b7 : balanceValue T0 Y ≤ (111457493707654 : ℝ) / 2 ^ 40
  · exact G1226_bal_7 d m b7 (by linarith only [test, low])
  have low := lt_of_not_ge b7
  by_cases b8 : balanceValue T0 Y ≤ (111462991265792 : ℝ) / 2 ^ 40
  · exact G1226_bal_8 d m b8 (by linarith only [test, low])
  have low := lt_of_not_ge b8
  by_cases b10 : balanceValue T0 Y ≤ (111473986382070 : ℝ) / 2 ^ 40
  · exact G1226_bal_10 d m b10 (by linarith only [test, low])
  have low := lt_of_not_ge b10
  by_cases b12 : balanceValue T0 Y ≤ (111484981498348 : ℝ) / 2 ^ 40
  · exact G1226_bal_12 d m b12 (by linarith only [test, low])
  have low := lt_of_not_ge b12
  by_cases b15 : balanceValue T0 Y ≤ (111501474172765 : ℝ) / 2 ^ 40
  · exact G1226_bal_15 d m b15 (by linarith only [test, low])
  have low := lt_of_not_ge b15
  by_cases b20 : balanceValue T0 Y ≤ (111528961963459 : ℝ) / 2 ^ 40
  · exact G1226_bal_20 d m b20 (by linarith only [test, low])
  have low := lt_of_not_ge b20
  exact G1226_bal_23 d m (le_trans bal (by norm_num [rBw])) (by linarith only [test, low])

end N19.Quartic
