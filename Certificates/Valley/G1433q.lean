import Certificates.Valley.Coupled
import Certificates.Valley.G1433c

/-! # The tube of the chart `G1433` with a width that depends on the balance

The range of the balance is divided into finitely many parts; in each part the theorem of a tube with a constant width is used. Written by the search programs. -/

noncomputable section
namespace N19.Quartic
open N19.Near N19.Slab CAP CAP.Quartic CAP.Quartic.V
set_option maxHeartbeats 0

theorem G1433_bal_1 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111424508358820 Y) (h : tf G1433.A Y < -(26106325254144 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1433.ok.fr (G1433.chX d) G1433.tu id0 (ga := (2354293 / 16777216)) (nu := (58239 / 16777216)) (dY := (684927 / 8388608)) (dF := (2899443 / 16777216)) (b := (3311795 / 8388608)) (x := (7611289 / 16777216)) (x1 := (429703 / 2097152)) (x2 := (1683733 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1433.r2v]; norm_num) m b h

theorem G1433_bal_2 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111430005916959 Y) (h : tf G1433.A Y < -(26107781332992 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1433.ok.fr (G1433.chX d) G1433.tu id0 (ga := (2354293 / 16777216)) (nu := (58239 / 16777216)) (dY := (1812147 / 16777216)) (dF := (2884631 / 16777216)) (b := (7051071 / 16777216)) (x := (2025629 / 4194304)) (x1 := (3668481 / 16777216)) (x2 := (3588851 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1433.r2v]; norm_num) m b h

theorem G1433_bal_3 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111435503475098 Y) (h : tf G1433.A Y < -(26109012885504 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1433.ok.fr (G1433.chX d) G1433.tu id0 (ga := (2354293 / 16777216)) (nu := (58239 / 16777216)) (dY := (1082965 / 8388608)) (dF := (2872103 / 16777216)) (b := (3696163 / 8388608)) (x := (4247329 / 8388608)) (x1 := (963397 / 4194304)) (x2 := (3765955 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1433.r2v]; norm_num) m b h

theorem G1433_bal_4 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111441001033237 Y) (h : tf G1433.A Y < -(26110117232640 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1433.ok.fr (G1433.chX d) G1433.tu id0 (ga := (2354293 / 16777216)) (nu := (58239 / 16777216)) (dY := (617385 / 4194304)) (dF := (2860869 / 16777216)) (b := (3842351 / 8388608)) (x := (8830633 / 16777216)) (x1 := (2006381 / 8388608)) (x2 := (3917959 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1433.r2v]; norm_num) m b h

theorem G1433_bal_5 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111446498591376 Y) (h : tf G1433.A Y < -(26111136841728 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1433.ok.fr (G1433.chX d) G1433.tu id0 (ga := (2354293 / 16777216)) (nu := (58239 / 16777216)) (dY := (684927 / 4194304)) (dF := (2850497 / 16777216)) (b := (3972249 / 8388608)) (x := (9129169 / 16777216)) (x1 := (4154651 / 16777216)) (x2 := (4053233 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1433.r2v]; norm_num) m b h

theorem G1433_bal_6 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111451996149515 Y) (h : tf G1433.A Y < -(26112094617600 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1433.ok.fr (G1433.chX d) G1433.tu id0 (ga := (2354293 / 16777216)) (nu := (58239 / 16777216)) (dY := (373191 / 2097152)) (dF := (1420377 / 8388608)) (b := (8180575 / 16777216)) (x := (9400449 / 16777216)) (x1 := (4283955 / 16777216)) (x2 := (522041 / 2097152))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1433.r2v]; norm_num) m b h

theorem G1433_bal_7 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111457493707654 Y) (h : tf G1433.A Y < -(26113004912640 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1433.ok.fr (G1433.chX d) G1433.tu id0 (ga := (2354293 / 16777216)) (nu := (58239 / 16777216)) (dY := (3212593 / 16777216)) (dF := (1415747 / 8388608)) (b := (2099595 / 4194304)) (x := (9650733 / 16777216)) (x1 := (4403565 / 16777216)) (x2 := (4290041 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1433.r2v]; norm_num) m b h

theorem G1433_bal_8 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111462991265792 Y) (h : tf G1433.A Y < -(26113877065728 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1433.ok.fr (G1433.chX d) G1433.tu id0 (ga := (2354293 / 16777216)) (nu := (58239 / 16777216)) (dY := (3424635 / 16777216)) (dF := (1411311 / 8388608)) (b := (4300775 / 8388608)) (x := (1235525 / 2097152)) (x1 := (4515411 / 16777216)) (x2 := (274765 / 1048576))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1433.r2v]; norm_num) m b h

theorem G1433_bal_10 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111473986382070 Y) (h : tf G1433.A Y < -(26115532308480 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1433.ok.fr (G1433.chX d) G1433.tu id0 (ga := (2354293 / 16777216)) (nu := (58239 / 16777216)) (dY := (3813513 / 16777216)) (dF := (350723 / 2097152)) (b := (4486795 / 8388608)) (x := (5155859 / 8388608)) (x1 := (4720905 / 16777216)) (x2 := (4591027 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1433.r2v]; norm_num) m b h

theorem G1433_bal_12 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111484981498348 Y) (h : tf G1433.A Y < -(26117095931904 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1433.ok.fr (G1433.chX d) G1433.tu id0 (ga := (2354293 / 16777216)) (nu := (58239 / 16777216)) (dY := (4166249 / 16777216)) (dF := (1394939 / 8388608)) (b := (2327605 / 4194304)) (x := (10698775 / 16777216)) (x1 := (4907719 / 16777216)) (x2 := (4767737 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1433.r2v]; norm_num) m b h

theorem G1433_bal_15 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111501474172765 Y) (h : tf G1433.A Y < -(26119314948096 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1433.ok.fr (G1433.chX d) G1433.tu id0 (ga := (2354293 / 16777216)) (nu := (58239 / 16777216)) (dY := (4645401 / 16777216)) (dF := (2767305 / 16777216)) (b := (9766999 / 16777216)) (x := (5611719 / 8388608)) (x1 := (5162123 / 16777216)) (x2 := (5007819 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1433.r2v]; norm_num) m b h

theorem G1433_bal_20 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111528961963459 Y) (h : tf G1433.A Y < -(26122774265856 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1433.ok.fr (G1433.chX d) G1433.tu id0 (ga := (2354293 / 16777216)) (nu := (58239 / 16777216)) (dY := (5349451 / 16777216)) (dF := (2732115 / 16777216)) (b := (10435859 / 16777216)) (x := (5996019 / 8388608)) (x1 := (1384317 / 4194304)) (x2 := (5360681 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1433.r2v]; norm_num) m b h

theorem G1433_bal_23 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111545454637876 Y) (h : tf G1433.A Y < -(26124745261056 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1433.ok.fr (G1433.chX d) G1433.tu id0 (ga := (2354293 / 16777216)) (nu := (58239 / 16777216)) (dY := (5730511 / 16777216)) (dF := (2712065 / 16777216)) (b := (10796869 / 16777216)) (x := (12406881 / 16777216)) (x1 := (2870487 / 8388608)) (x2 := (5551711 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1433.r2v]; norm_num) m b h

/-- **The tube of the chart `G1433`, its width depends on the balance.** -/
theorem G1433.coupled {X Y : Config} (d : Dones X) (m : Min X Y) (bal : InB T0 rBw Y)
    (test : 16 + tf G1433.A Y / 98304 + (1625 / 12288) * balanceValue T0 Y < (91680697445515589 / 6755399441055744)) : Good X Y := by
  have low := balance_floor id0 m.unit
  by_cases b1 : balanceValue T0 Y ≤ (111424508358820 : ℝ) / 2 ^ 40
  · exact G1433_bal_1 d m b1 (by linarith only [test, low])
  have low := lt_of_not_ge b1
  by_cases b2 : balanceValue T0 Y ≤ (111430005916959 : ℝ) / 2 ^ 40
  · exact G1433_bal_2 d m b2 (by linarith only [test, low])
  have low := lt_of_not_ge b2
  by_cases b3 : balanceValue T0 Y ≤ (111435503475098 : ℝ) / 2 ^ 40
  · exact G1433_bal_3 d m b3 (by linarith only [test, low])
  have low := lt_of_not_ge b3
  by_cases b4 : balanceValue T0 Y ≤ (111441001033237 : ℝ) / 2 ^ 40
  · exact G1433_bal_4 d m b4 (by linarith only [test, low])
  have low := lt_of_not_ge b4
  by_cases b5 : balanceValue T0 Y ≤ (111446498591376 : ℝ) / 2 ^ 40
  · exact G1433_bal_5 d m b5 (by linarith only [test, low])
  have low := lt_of_not_ge b5
  by_cases b6 : balanceValue T0 Y ≤ (111451996149515 : ℝ) / 2 ^ 40
  · exact G1433_bal_6 d m b6 (by linarith only [test, low])
  have low := lt_of_not_ge b6
  by_cases b7 : balanceValue T0 Y ≤ (111457493707654 : ℝ) / 2 ^ 40
  · exact G1433_bal_7 d m b7 (by linarith only [test, low])
  have low := lt_of_not_ge b7
  by_cases b8 : balanceValue T0 Y ≤ (111462991265792 : ℝ) / 2 ^ 40
  · exact G1433_bal_8 d m b8 (by linarith only [test, low])
  have low := lt_of_not_ge b8
  by_cases b10 : balanceValue T0 Y ≤ (111473986382070 : ℝ) / 2 ^ 40
  · exact G1433_bal_10 d m b10 (by linarith only [test, low])
  have low := lt_of_not_ge b10
  by_cases b12 : balanceValue T0 Y ≤ (111484981498348 : ℝ) / 2 ^ 40
  · exact G1433_bal_12 d m b12 (by linarith only [test, low])
  have low := lt_of_not_ge b12
  by_cases b15 : balanceValue T0 Y ≤ (111501474172765 : ℝ) / 2 ^ 40
  · exact G1433_bal_15 d m b15 (by linarith only [test, low])
  have low := lt_of_not_ge b15
  by_cases b20 : balanceValue T0 Y ≤ (111528961963459 : ℝ) / 2 ^ 40
  · exact G1433_bal_20 d m b20 (by linarith only [test, low])
  have low := lt_of_not_ge b20
  exact G1433_bal_23 d m (le_trans bal (by norm_num [rBw])) (by linarith only [test, low])

end N19.Quartic
