import Certificates.Valley.Coupled
import Certificates.Valley.G1516c

/-! # The tube of the chart `G1516` with a width that depends on the balance

The range of the balance is divided into finitely many parts; in each part the theorem of a tube with a constant width is used. Written by the search programs. -/

noncomputable section
namespace N19.Quartic
open N19.Near N19.Slab CAP CAP.Quartic CAP.Quartic.V
set_option maxHeartbeats 0

theorem G1516_bal_1 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111424508358820 Y) (h : tf G1516.A Y < -(26107384872960 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1516.ok.fr (G1516.chX d) G1516.tu id0 (ga := (1006641 / 8388608)) (nu := (25249 / 8388608)) (dY := (684927 / 8388608)) (dF := (361083 / 2097152)) (b := (783975 / 2097152)) (x := (3532433 / 8388608)) (x1 := (3245865 / 16777216)) (x2 := (3185483 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1516.r2v]; norm_num) m b h

theorem G1516_bal_2 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111430005916959 Y) (h : tf G1516.A Y < -(26108760637440 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1516.ok.fr (G1516.chX d) G1516.tu id0 (ga := (1006641 / 8388608)) (nu := (25249 / 8388608)) (dY := (1812147 / 16777216)) (dF := (2874669 / 16777216)) (b := (3350049 / 8388608)) (x := (3773661 / 8388608)) (x1 := (3475847 / 16777216)) (x2 := (1703417 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1516.r2v]; norm_num) m b h

theorem G1516_bal_3 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111435503475098 Y) (h : tf G1516.A Y < -(26109927702528 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1516.ok.fr (G1516.chX d) G1516.tu id0 (ga := (1006641 / 8388608)) (nu := (25249 / 8388608)) (dY := (1082965 / 8388608)) (dF := (2862797 / 16777216)) (b := (7042009 / 16777216)) (x := (1983117 / 4194304)) (x1 := (915059 / 4194304)) (x2 := (1791955 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1516.r2v]; norm_num) m b h

theorem G1516_bal_4 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111441001033237 Y) (h : tf G1516.A Y < -(26110976507904 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1516.ok.fr (G1516.chX d) G1516.tu id0 (ga := (1006641 / 8388608)) (nu := (25249 / 8388608)) (dY := (617385 / 4194304)) (dF := (89129 / 524288)) (b := (3667475 / 8388608)) (x := (8262451 / 16777216)) (x1 := (954695 / 4194304)) (x2 := (233493 / 1048576))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1516.r2v]; norm_num) m b h

theorem G1516_bal_5 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111446498591376 Y) (h : tf G1516.A Y < -(26111946473472 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1516.ok.fr (G1516.chX d) G1516.tu id0 (ga := (1006641 / 8388608)) (nu := (25249 / 8388608)) (dY := (684927 / 4194304)) (dF := (2842261 / 16777216)) (b := (7595251 / 16777216)) (x := (8555667 / 16777216)) (x1 := (1980049 / 8388608)) (x2 := (3871139 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1516.r2v]; norm_num) m b h

theorem G1516_bal_6 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111451996149515 Y) (h : tf G1516.A Y < -(26112859127808 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1516.ok.fr (G1516.chX d) G1516.tu id0 (ga := (1006641 / 8388608)) (nu := (25249 / 8388608)) (dY := (373191 / 2097152)) (dF := (2832977 / 16777216)) (b := (7831787 / 16777216)) (x := (8822113 / 16777216)) (x1 := (2044437 / 8388608)) (x2 := (3994211 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1516.r2v]; norm_num) m b h

theorem G1516_bal_7 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111457493707654 Y) (h : tf G1516.A Y < -(26113727643648 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1516.ok.fr (G1516.chX d) G1516.tu id0 (ga := (1006641 / 8388608)) (nu := (25249 / 8388608)) (dY := (3212593 / 16777216)) (dF := (1412071 / 8388608)) (b := (8050017 / 16777216)) (x := (4533969 / 8388608)) (x1 := (1051997 / 4194304)) (x2 := (4107901 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1516.r2v]; norm_num) m b h

theorem G1516_bal_8 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111462991265792 Y) (h : tf G1516.A Y < -(26114560671744 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1516.ok.fr (G1516.chX d) G1516.tu id0 (ga := (1006641 / 8388608)) (nu := (25249 / 8388608)) (dY := (3424635 / 16777216)) (dF := (703917 / 4194304)) (b := (8253585 / 16777216)) (x := (9297247 / 16777216)) (x1 := (4319365 / 16777216)) (x2 := (2107039 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1516.r2v]; norm_num) m b h

theorem G1516_bal_10 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111473986382070 Y) (h : tf G1516.A Y < -(26116143857664 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1516.ok.fr (G1516.chX d) G1516.tu id0 (ga := (1006641 / 8388608)) (nu := (25249 / 8388608)) (dY := (3813513 / 16777216)) (dF := (2799563 / 16777216)) (b := (4313179 / 8388608)) (x := (9717157 / 16777216)) (x1 := (282749 / 1048576)) (x2 := (4408825 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1516.r2v]; norm_num) m b h

theorem G1516_bal_12 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111484981498348 Y) (h : tf G1516.A Y < -(26117642010624 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1516.ok.fr (G1516.chX d) G1516.tu id0 (ga := (1006641 / 8388608)) (nu := (25249 / 8388608)) (dY := (4166249 / 16777216)) (dF := (2784323 / 16777216)) (b := (4481927 / 8388608)) (x := (10097329 / 16777216)) (x1 := (4709985 / 16777216)) (x2 := (4585495 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1516.r2v]; norm_num) m b h

theorem G1516_bal_15 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111501474172765 Y) (h : tf G1516.A Y < -(26119771668480 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1516.ok.fr (G1516.chX d) G1516.tu id0 (ga := (1006641 / 8388608)) (nu := (25249 / 8388608)) (dY := (4645401 / 16777216)) (dF := (2762659 / 16777216)) (b := (4710671 / 8388608)) (x := (5306333 / 8388608)) (x1 := (2481629 / 8388608)) (x2 := (4825521 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1516.r2v]; norm_num) m b h

theorem G1516_bal_20 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111528961963459 Y) (h : tf G1516.A Y < -(26123098865664 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1516.ok.fr (G1516.chX d) G1516.tu id0 (ga := (1006641 / 8388608)) (nu := (25249 / 8388608)) (dY := (5349451 / 16777216)) (dF := (2728813 / 16777216)) (b := (5045773 / 8388608)) (x := (11367617 / 16777216)) (x1 := (1334171 / 4194304)) (x2 := (1294573 / 4194304))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1516.r2v]; norm_num) m b h

theorem G1516_bal_23 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111545454637876 Y) (h : tf G1516.A Y < -(26124998000640 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1516.ok.fr (G1516.chX d) G1516.tu id0 (ga := (1006641 / 8388608)) (nu := (25249 / 8388608)) (dY := (5730511 / 16777216)) (dF := (1354747 / 8388608)) (b := (10453287 / 16777216)) (x := (2943775 / 4194304)) (x1 := (5539431 / 16777216)) (x2 := (2684635 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1516.r2v]; norm_num) m b h

/-- **The tube of the chart `G1516`, its width depends on the balance.** -/
theorem G1516.coupled {X Y : Config} (d : Dones X) (m : Min X Y) (bal : InB T0 rBw Y)
    (test : 16 + tf G1516.A Y / 98304 + (3125 / 24576) * balanceValue T0 Y < (176389636740874865 / 13510798882111488)) : Good X Y := by
  have low := balance_floor id0 m.unit
  by_cases b1 : balanceValue T0 Y ≤ (111424508358820 : ℝ) / 2 ^ 40
  · exact G1516_bal_1 d m b1 (by linarith only [test, low])
  have low := lt_of_not_ge b1
  by_cases b2 : balanceValue T0 Y ≤ (111430005916959 : ℝ) / 2 ^ 40
  · exact G1516_bal_2 d m b2 (by linarith only [test, low])
  have low := lt_of_not_ge b2
  by_cases b3 : balanceValue T0 Y ≤ (111435503475098 : ℝ) / 2 ^ 40
  · exact G1516_bal_3 d m b3 (by linarith only [test, low])
  have low := lt_of_not_ge b3
  by_cases b4 : balanceValue T0 Y ≤ (111441001033237 : ℝ) / 2 ^ 40
  · exact G1516_bal_4 d m b4 (by linarith only [test, low])
  have low := lt_of_not_ge b4
  by_cases b5 : balanceValue T0 Y ≤ (111446498591376 : ℝ) / 2 ^ 40
  · exact G1516_bal_5 d m b5 (by linarith only [test, low])
  have low := lt_of_not_ge b5
  by_cases b6 : balanceValue T0 Y ≤ (111451996149515 : ℝ) / 2 ^ 40
  · exact G1516_bal_6 d m b6 (by linarith only [test, low])
  have low := lt_of_not_ge b6
  by_cases b7 : balanceValue T0 Y ≤ (111457493707654 : ℝ) / 2 ^ 40
  · exact G1516_bal_7 d m b7 (by linarith only [test, low])
  have low := lt_of_not_ge b7
  by_cases b8 : balanceValue T0 Y ≤ (111462991265792 : ℝ) / 2 ^ 40
  · exact G1516_bal_8 d m b8 (by linarith only [test, low])
  have low := lt_of_not_ge b8
  by_cases b10 : balanceValue T0 Y ≤ (111473986382070 : ℝ) / 2 ^ 40
  · exact G1516_bal_10 d m b10 (by linarith only [test, low])
  have low := lt_of_not_ge b10
  by_cases b12 : balanceValue T0 Y ≤ (111484981498348 : ℝ) / 2 ^ 40
  · exact G1516_bal_12 d m b12 (by linarith only [test, low])
  have low := lt_of_not_ge b12
  by_cases b15 : balanceValue T0 Y ≤ (111501474172765 : ℝ) / 2 ^ 40
  · exact G1516_bal_15 d m b15 (by linarith only [test, low])
  have low := lt_of_not_ge b15
  by_cases b20 : balanceValue T0 Y ≤ (111528961963459 : ℝ) / 2 ^ 40
  · exact G1516_bal_20 d m b20 (by linarith only [test, low])
  have low := lt_of_not_ge b20
  exact G1516_bal_23 d m (le_trans bal (by norm_num [rBw])) (by linarith only [test, low])

end N19.Quartic
