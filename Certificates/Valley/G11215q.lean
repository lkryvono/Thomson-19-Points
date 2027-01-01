import Certificates.Valley.Coupled
import Certificates.Valley.G11215c

/-! # The tube of the chart `G11215` with a width that depends on the balance

The range of the balance is divided into finitely many parts; in each part the theorem of a tube with a constant width is used. Written by the search programs. -/

noncomputable section
namespace N19.Quartic
open N19.Near N19.Slab CAP CAP.Quartic CAP.Quartic.V
set_option maxHeartbeats 0

theorem G11215_bal_1 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111424508358820 Y) (h : tf G11215.A Y < -(26098219008000 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11215.ok.fr (G11215.chX d) G11215.tu id0 (ga := (1114301 / 8388608)) (nu := (13829 / 4194304)) (dY := (684927 / 8388608)) (dF := (186369 / 1048576)) (b := (822545 / 2097152)) (x := (3752417 / 8388608)) (x1 := (853309 / 4194304)) (x2 := (836257 / 4194304))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11215.r2v]; norm_num) m b h

theorem G11215_bal_2 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111430005916959 Y) (h : tf G11215.A Y < -(26099664076800 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11215.ok.fr (G11215.chX d) G11215.tu id0 (ga := (1114301 / 8388608)) (nu := (13829 / 4194304)) (dY := (1812147 / 16777216)) (dF := (741801 / 4194304)) (b := (7007953 / 16777216)) (x := (1998125 / 4194304)) (x1 := (910971 / 4194304)) (x2 := (1783203 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11215.r2v]; norm_num) m b h

theorem G11215_bal_3 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111435503475098 Y) (h : tf G11215.A Y < -(26100886781952 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11215.ok.fr (G11215.chX d) G11215.tu id0 (ga := (1114301 / 8388608)) (nu := (13829 / 4194304)) (dY := (1082965 / 8388608)) (dF := (1477383 / 8388608)) (b := (3674649 / 8388608)) (x := (1047725 / 2097152)) (x1 := (1914409 / 8388608)) (x2 := (3743505 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11215.r2v]; norm_num) m b h

theorem G11215_bal_4 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111441001033237 Y) (h : tf G11215.A Y < -(26101983461376 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11215.ok.fr (G11215.chX d) G11215.tu id0 (ga := (1114301 / 8388608)) (nu := (13829 / 4194304)) (dY := (617385 / 4194304)) (dF := (1471805 / 8388608)) (b := (955219 / 2097152)) (x := (8715341 / 16777216)) (x1 := (3987837 / 16777216)) (x2 := (3895503 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11215.r2v]; norm_num) m b h

theorem G11215_bal_5 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111446498591376 Y) (h : tf G11215.A Y < -(26102996090880 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11215.ok.fr (G11215.chX d) G11215.tu id0 (ga := (1114301 / 8388608)) (nu := (13829 / 4194304)) (dY := (684927 / 4194304)) (dF := (2933309 / 16777216)) (b := (7901619 / 16777216)) (x := (9011717 / 16777216)) (x1 := (4129585 / 16777216)) (x2 := (4030773 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11215.r2v]; norm_num) m b h

theorem G11215_bal_6 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111451996149515 Y) (h : tf G11215.A Y < -(26103947673600 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11215.ok.fr (G11215.chX d) G11215.tu id0 (ga := (1114301 / 8388608)) (nu := (13829 / 4194304)) (dY := (373191 / 2097152)) (dF := (2923629 / 16777216)) (b := (8137759 / 16777216)) (x := (1160129 / 2097152)) (x1 := (4258757 / 16777216)) (x2 := (2076931 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11215.r2v]; norm_num) m b h

theorem G11215_bal_7 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111457493707654 Y) (h : tf G11215.A Y < -(26104852070400 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11215.ok.fr (G11215.chX d) G11215.tu id0 (ga := (1114301 / 8388608)) (nu := (13829 / 4194304)) (dY := (3212593 / 16777216)) (dF := (2914429 / 16777216)) (b := (1044453 / 2097152)) (x := (9529505 / 16777216)) (x1 := (4378243 / 16777216)) (x2 := (4267571 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11215.r2v]; norm_num) m b h

theorem G11215_bal_8 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111462991265792 Y) (h : tf G11215.A Y < -(26105718816768 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11215.ok.fr (G11215.chX d) G11215.tu id0 (ga := (1114301 / 8388608)) (nu := (13829 / 4194304)) (dY := (3424635 / 16777216)) (dF := (726403 / 4194304)) (b := (8558849 / 16777216)) (x := (9761281 / 16777216)) (x1 := (4489969 / 16777216)) (x2 := (1093441 / 4194304))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11215.r2v]; norm_num) m b h

theorem G11215_bal_10 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111473986382070 Y) (h : tf G11215.A Y < -(26107363835904 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11215.ok.fr (G11215.chX d) G11215.tu id0 (ga := (1114301 / 8388608)) (nu := (13829 / 4194304)) (dY := (3813513 / 16777216)) (dF := (1444439 / 8388608)) (b := (8930993 / 16777216)) (x := (10185707 / 16777216)) (x1 := (586905 / 2097152)) (x2 := (2284271 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11215.r2v]; norm_num) m b h

theorem G11215_bal_12 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111484981498348 Y) (h : tf G11215.A Y < -(26108918218752 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11215.ok.fr (G11215.chX d) G11215.tu id0 (ga := (1114301 / 8388608)) (nu := (13829 / 4194304)) (dY := (4166249 / 16777216)) (dF := (1436533 / 8388608)) (b := (9267917 / 16777216)) (x := (5284983 / 8388608)) (x1 := (1220461 / 4194304)) (x2 := (1186311 / 4194304))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11215.r2v]; norm_num) m b h

theorem G11215_bal_15 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111501474172765 Y) (h : tf G11215.A Y < -(26111124553728 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11215.ok.fr (G11215.chX d) G11215.tu id0 (ga := (1114301 / 8388608)) (nu := (13829 / 4194304)) (dY := (4645401 / 16777216)) (dF := (1425311 / 8388608)) (b := (9724625 / 16777216)) (x := (2772709 / 4194304)) (x1 := (320997 / 1048576)) (x2 := (4985313 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11215.r2v]; norm_num) m b h

theorem G11215_bal_20 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111528961963459 Y) (h : tf G11215.A Y < -(26114564898816 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11215.ok.fr (G11215.chX d) G11215.tu id0 (ga := (1114301 / 8388608)) (nu := (13829 / 4194304)) (dY := (5349451 / 16777216)) (dF := (2815625 / 16777216)) (b := (5196839 / 8388608)) (x := (2963471 / 4194304)) (x1 := (2755321 / 8388608)) (x2 := (2669077 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11215.r2v]; norm_num) m b h

theorem G11215_bal_23 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111545454637876 Y) (h : tf G11215.A Y < -(26116525473792 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11215.ok.fr (G11215.chX d) G11215.tu id0 (ga := (1114301 / 8388608)) (nu := (13829 / 4194304)) (dY := (5730511 / 16777216)) (dF := (2795681 / 16777216)) (b := (5377397 / 8388608)) (x := (6132867 / 8388608)) (x1 := (2857045 / 8388608)) (x2 := (5529173 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11215.r2v]; norm_num) m b h

/-- **The tube of the chart `G11215`, its width depends on the balance.** -/
theorem G11215.coupled {X Y : Config} (d : Dones X) (m : Min X Y) (bal : InB T0 rBw Y)
    (test : 16 + tf G11215.A Y / 98304 + (1625 / 12288) * balanceValue T0 Y < (91714013372612933 / 6755399441055744)) : Good X Y := by
  have low := balance_floor id0 m.unit
  by_cases b1 : balanceValue T0 Y ≤ (111424508358820 : ℝ) / 2 ^ 40
  · exact G11215_bal_1 d m b1 (by linarith only [test, low])
  have low := lt_of_not_ge b1
  by_cases b2 : balanceValue T0 Y ≤ (111430005916959 : ℝ) / 2 ^ 40
  · exact G11215_bal_2 d m b2 (by linarith only [test, low])
  have low := lt_of_not_ge b2
  by_cases b3 : balanceValue T0 Y ≤ (111435503475098 : ℝ) / 2 ^ 40
  · exact G11215_bal_3 d m b3 (by linarith only [test, low])
  have low := lt_of_not_ge b3
  by_cases b4 : balanceValue T0 Y ≤ (111441001033237 : ℝ) / 2 ^ 40
  · exact G11215_bal_4 d m b4 (by linarith only [test, low])
  have low := lt_of_not_ge b4
  by_cases b5 : balanceValue T0 Y ≤ (111446498591376 : ℝ) / 2 ^ 40
  · exact G11215_bal_5 d m b5 (by linarith only [test, low])
  have low := lt_of_not_ge b5
  by_cases b6 : balanceValue T0 Y ≤ (111451996149515 : ℝ) / 2 ^ 40
  · exact G11215_bal_6 d m b6 (by linarith only [test, low])
  have low := lt_of_not_ge b6
  by_cases b7 : balanceValue T0 Y ≤ (111457493707654 : ℝ) / 2 ^ 40
  · exact G11215_bal_7 d m b7 (by linarith only [test, low])
  have low := lt_of_not_ge b7
  by_cases b8 : balanceValue T0 Y ≤ (111462991265792 : ℝ) / 2 ^ 40
  · exact G11215_bal_8 d m b8 (by linarith only [test, low])
  have low := lt_of_not_ge b8
  by_cases b10 : balanceValue T0 Y ≤ (111473986382070 : ℝ) / 2 ^ 40
  · exact G11215_bal_10 d m b10 (by linarith only [test, low])
  have low := lt_of_not_ge b10
  by_cases b12 : balanceValue T0 Y ≤ (111484981498348 : ℝ) / 2 ^ 40
  · exact G11215_bal_12 d m b12 (by linarith only [test, low])
  have low := lt_of_not_ge b12
  by_cases b15 : balanceValue T0 Y ≤ (111501474172765 : ℝ) / 2 ^ 40
  · exact G11215_bal_15 d m b15 (by linarith only [test, low])
  have low := lt_of_not_ge b15
  by_cases b20 : balanceValue T0 Y ≤ (111528961963459 : ℝ) / 2 ^ 40
  · exact G11215_bal_20 d m b20 (by linarith only [test, low])
  have low := lt_of_not_ge b20
  exact G11215_bal_23 d m (le_trans bal (by norm_num [rBw])) (by linarith only [test, low])

end N19.Quartic
