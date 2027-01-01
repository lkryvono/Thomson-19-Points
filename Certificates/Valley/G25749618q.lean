import Certificates.Valley.Coupled
import Certificates.Valley.G25749618c

/-! # The tube of the chart `G25749618` with a width that depends on the balance

The range of the balance is divided into finitely many parts; in each part the theorem of a tube with a constant width is used. Written by the search programs. -/

noncomputable section
namespace N19.Quartic
open N19.Near N19.Slab CAP CAP.Quartic CAP.Quartic.V
set_option maxHeartbeats 0

theorem G25749618_bal_1 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111424508358820 Y) (h : tf G25749618.A Y < -(26066068291584 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G25749618.ok.fr (G25749618.chX d) G25749618.tu id0 (ga := (1685335 / 16777216)) (nu := (42289 / 16777216)) (dY := (684927 / 8388608)) (dF := (1654479 / 8388608)) (b := (6364147 / 16777216)) (x := (109757 / 262144)) (x1 := (411581 / 2097152)) (x2 := (3232965 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G25749618.r2v]; norm_num) m b h

theorem G25749618_bal_2 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111430005916959 Y) (h : tf G25749618.A Y < -(26067459588096 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G25749618.ok.fr (G25749618.chX d) G25749618.tu id0 (ga := (1685335 / 16777216)) (nu := (42289 / 16777216)) (dY := (1812147 / 16777216)) (dF := (3294805 / 16777216)) (b := (6792287 / 16777216)) (x := (7497009 / 16777216)) (x1 := (3522391 / 16777216)) (x2 := (3454313 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G25749618.r2v]; norm_num) m b h

theorem G25749618_bal_3 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111435503475098 Y) (h : tf G25749618.A Y < -(26068638941184 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G25749618.ok.fr (G25749618.chX d) G25749618.tu id0 (ga := (1685335 / 16777216)) (nu := (42289 / 16777216)) (dY := (1082965 / 8388608)) (dF := (410351 / 2097152)) (b := (7134073 / 16777216)) (x := (492141 / 1048576)) (x1 := (1853285 / 8388608)) (x2 := (1815693 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G25749618.r2v]; norm_num) m b h

theorem G25749618_bal_4 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111441001033237 Y) (h : tf G25749618.A Y < -(26069698068480 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G25749618.ok.fr (G25749618.chX d) G25749618.tu id0 (ga := (1685335 / 16777216)) (nu := (42289 / 16777216)) (dY := (617385 / 4194304)) (dF := (1636017 / 8388608)) (b := (7426909 / 16777216)) (x := (8197475 / 16777216)) (x1 := (1932461 / 8388608)) (x2 := (3783361 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G25749618.r2v]; norm_num) m b h

theorem G25749618_bal_5 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111446498591376 Y) (h : tf G25749618.A Y < -(26070677176320 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G25749618.ok.fr (G25749618.chX d) G25749618.tu id0 (ga := (1685335 / 16777216)) (nu := (42289 / 16777216)) (dY := (684927 / 4194304)) (dF := (1631037 / 8388608)) (b := (7687117 / 16777216)) (x := (8484681 / 16777216)) (x1 := (4006057 / 16777216)) (x2 := (244913 / 1048576))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G25749618.r2v]; norm_num) m b h

theorem G25749618_bal_6 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111451996149515 Y) (h : tf G25749618.A Y < -(26071597989888 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G25749618.ok.fr (G25749618.chX d) G25749618.tu id0 (ga := (1685335 / 16777216)) (nu := (42289 / 16777216)) (dY := (373191 / 2097152)) (dF := (3252707 / 16777216)) (b := (3961785 / 8388608)) (x := (4372833 / 8388608)) (x1 := (4134659 / 16777216)) (x2 := (1010419 / 4194304))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G25749618.r2v]; norm_num) m b h

theorem G25749618_bal_7 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111457493707654 Y) (h : tf G25749618.A Y < -(26072473878528 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G25749618.ok.fr (G25749618.chX d) G25749618.tu id0 (ga := (1685335 / 16777216)) (nu := (42289 / 16777216)) (dY := (3212593 / 16777216)) (dF := (3243797 / 16777216)) (b := (8141725 / 16777216)) (x := (1123307 / 2097152)) (x1 := (2126803 / 8388608)) (x2 := (1038841 / 4194304))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G25749618.r2v]; norm_num) m b h

theorem G25749618_bal_8 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111462991265792 Y) (h : tf G25749618.A Y < -(26073313886208 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G25749618.ok.fr (G25749618.chX d) G25749618.tu id0 (ga := (1685335 / 16777216)) (nu := (42289 / 16777216)) (dY := (3424635 / 16777216)) (dF := (808813 / 4194304)) (b := (4172611 / 8388608)) (x := (4605533 / 8388608)) (x1 := (1091205 / 4194304)) (x2 := (4261537 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G25749618.r2v]; norm_num) m b h

theorem G25749618_bal_10 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111473986382070 Y) (h : tf G25749618.A Y < -(26074909655040 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G25749618.ok.fr (G25749618.chX d) G25749618.tu id0 (ga := (1685335 / 16777216)) (nu := (42289 / 16777216)) (dY := (3813513 / 16777216)) (dF := (3219019 / 16777216)) (b := (8717867 / 16777216)) (x := (4811187 / 8388608)) (x1 := (1142281 / 4194304)) (x2 := (1114069 / 4194304))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G25749618.r2v]; norm_num) m b h

theorem G25749618_bal_12 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111484981498348 Y) (h : tf G25749618.A Y < -(26076418916352 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G25749618.ok.fr (G25749618.chX d) G25749618.tu id0 (ga := (1685335 / 16777216)) (nu := (42289 / 16777216)) (dY := (4166249 / 16777216)) (dF := (1601833 / 8388608)) (b := (4527625 / 8388608)) (x := (4997381 / 8388608)) (x1 := (4754823 / 16777216)) (x2 := (1158235 / 4194304))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G25749618.r2v]; norm_num) m b h

theorem G25749618_bal_15 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111501474172765 Y) (h : tf G25749618.A Y < -(26078563418112 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G25749618.ok.fr (G25749618.chX d) G25749618.tu id0 (ga := (1685335 / 16777216)) (nu := (42289 / 16777216)) (dY := (4645401 / 16777216)) (dF := (3181851 / 16777216)) (b := (9512587 / 16777216)) (x := (10499549 / 16777216)) (x1 := (5007657 / 16777216)) (x2 := (2436477 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G25749618.r2v]; norm_num) m b h

theorem G25749618_bal_20 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111528961963459 Y) (h : tf G25749618.A Y < -(26081911750656 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G25749618.ok.fr (G25749618.chX d) G25749618.tu id0 (ga := (1685335 / 16777216)) (nu := (42289 / 16777216)) (dY := (5349451 / 16777216)) (dF := (1573895 / 8388608)) (b := (636411 / 1048576)) (x := (11239051 / 16777216)) (x1 := (2690191 / 8388608)) (x2 := (5225705 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G25749618.r2v]; norm_num) m b h

theorem G25749618_bal_23 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111545454637876 Y) (h : tf G25749618.A Y < -(26083821993984 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G25749618.ok.fr (G25749618.chX d) G25749618.tu id0 (ga := (1685335 / 16777216)) (nu := (42289 / 16777216)) (dY := (5730511 / 16777216)) (dF := (1564179 / 8388608)) (b := (2636051 / 4194304)) (x := (1454775 / 2097152)) (x1 := (5582721 / 16777216)) (x2 := (5416671 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G25749618.r2v]; norm_num) m b h

/-- **The tube of the chart `G25749618`, its width depends on the balance.** -/
theorem G25749618.coupled {X Y : Config} (d : Dones X) (m : Min X Y) (bal : InB T0 rBw Y)
    (test : 16 + tf G25749618.A Y / 98304 + (3125 / 24576) * balanceValue T0 Y < (176727789716636273 / 13510798882111488)) : Good X Y := by
  have low := balance_floor id0 m.unit
  by_cases b1 : balanceValue T0 Y ≤ (111424508358820 : ℝ) / 2 ^ 40
  · exact G25749618_bal_1 d m b1 (by linarith only [test, low])
  have low := lt_of_not_ge b1
  by_cases b2 : balanceValue T0 Y ≤ (111430005916959 : ℝ) / 2 ^ 40
  · exact G25749618_bal_2 d m b2 (by linarith only [test, low])
  have low := lt_of_not_ge b2
  by_cases b3 : balanceValue T0 Y ≤ (111435503475098 : ℝ) / 2 ^ 40
  · exact G25749618_bal_3 d m b3 (by linarith only [test, low])
  have low := lt_of_not_ge b3
  by_cases b4 : balanceValue T0 Y ≤ (111441001033237 : ℝ) / 2 ^ 40
  · exact G25749618_bal_4 d m b4 (by linarith only [test, low])
  have low := lt_of_not_ge b4
  by_cases b5 : balanceValue T0 Y ≤ (111446498591376 : ℝ) / 2 ^ 40
  · exact G25749618_bal_5 d m b5 (by linarith only [test, low])
  have low := lt_of_not_ge b5
  by_cases b6 : balanceValue T0 Y ≤ (111451996149515 : ℝ) / 2 ^ 40
  · exact G25749618_bal_6 d m b6 (by linarith only [test, low])
  have low := lt_of_not_ge b6
  by_cases b7 : balanceValue T0 Y ≤ (111457493707654 : ℝ) / 2 ^ 40
  · exact G25749618_bal_7 d m b7 (by linarith only [test, low])
  have low := lt_of_not_ge b7
  by_cases b8 : balanceValue T0 Y ≤ (111462991265792 : ℝ) / 2 ^ 40
  · exact G25749618_bal_8 d m b8 (by linarith only [test, low])
  have low := lt_of_not_ge b8
  by_cases b10 : balanceValue T0 Y ≤ (111473986382070 : ℝ) / 2 ^ 40
  · exact G25749618_bal_10 d m b10 (by linarith only [test, low])
  have low := lt_of_not_ge b10
  by_cases b12 : balanceValue T0 Y ≤ (111484981498348 : ℝ) / 2 ^ 40
  · exact G25749618_bal_12 d m b12 (by linarith only [test, low])
  have low := lt_of_not_ge b12
  by_cases b15 : balanceValue T0 Y ≤ (111501474172765 : ℝ) / 2 ^ 40
  · exact G25749618_bal_15 d m b15 (by linarith only [test, low])
  have low := lt_of_not_ge b15
  by_cases b20 : balanceValue T0 Y ≤ (111528961963459 : ℝ) / 2 ^ 40
  · exact G25749618_bal_20 d m b20 (by linarith only [test, low])
  have low := lt_of_not_ge b20
  exact G25749618_bal_23 d m (le_trans bal (by norm_num [rBw])) (by linarith only [test, low])

end N19.Quartic
