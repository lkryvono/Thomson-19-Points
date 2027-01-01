import Certificates.Valley.Coupled
import Certificates.Valley.G11104c

/-! # The tube of the chart `G11104` with a width that depends on the balance

The range of the balance is divided into finitely many parts; in each part the theorem of a tube with a constant width is used. Written by the search programs. -/

noncomputable section
namespace N19.Quartic
open N19.Near N19.Slab CAP CAP.Quartic CAP.Quartic.V
set_option maxHeartbeats 0

theorem G11104_bal_1 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111424508358820 Y) (h : tf G11104.A Y < -(26098895339520 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11104.ok.fr (G11104.chX d) G11104.tu id0 (ga := (1006641 / 8388608)) (nu := (12525 / 4194304)) (dY := (684927 / 8388608)) (dF := (185939 / 1048576)) (b := (397385 / 1048576)) (x := (3578109 / 8388608)) (x1 := (3292035 / 16777216)) (x2 := (201879 / 1048576))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11104.r2v]; norm_num) m b h

theorem G11104_bal_2 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111430005916959 Y) (h : tf G11104.A Y < -(26100289585152 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11104.ok.fr (G11104.chX d) G11104.tu id0 (ga := (1006641 / 8388608)) (nu := (12525 / 4194304)) (dY := (1812147 / 16777216)) (dF := (2960841 / 16777216)) (b := (3393135 / 8388608)) (x := (7638063 / 16777216)) (x1 := (3522121 / 16777216)) (x2 := (862855 / 4194304))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11104.r2v]; norm_num) m b h

theorem G11104_bal_3 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111435503475098 Y) (h : tf G11104.A Y < -(26101471395840 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11104.ok.fr (G11104.chX d) G11104.tu id0 (ga := (1006641 / 8388608)) (nu := (12525 / 4194304)) (dY := (1082965 / 8388608)) (dF := (2948819 / 16777216)) (b := (7128031 / 16777216)) (x := (8022721 / 16777216)) (x1 := (1853297 / 8388608)) (x2 := (3628501 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11104.r2v]; norm_num) m b h

theorem G11104_bal_4 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111441001033237 Y) (h : tf G11104.A Y < -(26102532882432 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11104.ok.fr (G11104.chX d) G11104.tu id0 (ga := (1006641 / 8388608)) (nu := (12525 / 4194304)) (dY := (617385 / 4194304)) (dF := (2938021 / 16777216)) (b := (7420843 / 16777216)) (x := (4176143 / 8388608)) (x1 := (483151 / 2097152)) (x2 := (3780483 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11104.r2v]; norm_num) m b h

theorem G11104_bal_5 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111446498591376 Y) (h : tf G11104.A Y < -(26103514054656 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11104.ok.fr (G11104.chX d) G11104.tu id0 (ga := (1006641 / 8388608)) (nu := (12525 / 4194304)) (dY := (684927 / 4194304)) (dF := (366005 / 2097152)) (b := (3840515 / 8388608)) (x := (8645131 / 16777216)) (x1 := (4006589 / 16777216)) (x2 := (3915737 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11104.r2v]; norm_num) m b h

theorem G11104_bal_6 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111451996149515 Y) (h : tf G11104.A Y < -(26104436932608 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11104.ok.fr (G11104.chX d) G11104.tu id0 (ga := (1006641 / 8388608)) (nu := (12525 / 4194304)) (dY := (373191 / 2097152)) (dF := (729663 / 4194304)) (b := (3958731 / 8388608)) (x := (8911239 / 16777216)) (x1 := (2067711 / 8388608)) (x2 := (1009703 / 4194304))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11104.r2v]; norm_num) m b h

theorem G11104_bal_7 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111457493707654 Y) (h : tf G11104.A Y < -(26105314885632 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11104.ok.fr (G11104.chX d) G11104.tu id0 (ga := (1006641 / 8388608)) (nu := (12525 / 4194304)) (dY := (3212593 / 16777216)) (dF := (2909721 / 16777216)) (b := (2033899 / 4194304)) (x := (9156753 / 16777216)) (x1 := (4254589 / 16777216)) (x2 := (2076253 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11104.r2v]; norm_num) m b h

theorem G11104_bal_8 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111462991265792 Y) (h : tf G11104.A Y < -(26106156761088 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11104.ok.fr (G11104.chX d) G11104.tu id0 (ga := (1006641 / 8388608)) (nu := (12525 / 4194304)) (dY := (3424635 / 16777216)) (dF := (2901157 / 16777216)) (b := (4169537 / 8388608)) (x := (9385771 / 16777216)) (x1 := (2183007 / 8388608)) (x2 := (2129343 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11104.r2v]; norm_num) m b h

theorem G11104_bal_10 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111473986382070 Y) (h : tf G11104.A Y < -(26107756167168 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11104.ok.fr (G11104.chX d) G11104.tu id0 (ga := (1006641 / 8388608)) (nu := (12525 / 4194304)) (dY := (3813513 / 16777216)) (dF := (2884887 / 16777216)) (b := (4355841 / 8388608)) (x := (2451287 / 4194304)) (x1 := (142835 / 524288)) (x2 := (2226719 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11104.r2v]; norm_num) m b h

theorem G11104_bal_12 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111484981498348 Y) (h : tf G11104.A Y < -(26109268967424 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11104.ok.fr (G11104.chX d) G11104.tu id0 (ga := (1006641 / 8388608)) (nu := (12525 / 4194304)) (dY := (4166249 / 16777216)) (dF := (1434749 / 8388608)) (b := (9049029 / 16777216)) (x := (10184837 / 16777216)) (x1 := (4756801 / 16777216)) (x2 := (2315057 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11104.r2v]; norm_num) m b h

theorem G11104_bal_15 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111501474172765 Y) (h : tf G11104.A Y < -(26111418679296 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11104.ok.fr (G11104.chX d) G11104.tu id0 (ga := (1006641 / 8388608)) (nu := (12525 / 4194304)) (dY := (4645401 / 16777216)) (dF := (1423815 / 8388608)) (b := (9506313 / 16777216)) (x := (5349759 / 8388608)) (x1 := (1252545 / 4194304)) (x2 := (4870147 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11104.r2v]; norm_num) m b h

theorem G11104_bal_20 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111528961963459 Y) (h : tf G11104.A Y < -(26114775171072 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11104.ok.fr (G11104.chX d) G11104.tu id0 (ga := (1006641 / 8388608)) (nu := (12525 / 4194304)) (dY := (5349451 / 16777216)) (dF := (1406743 / 8388608)) (b := (10176219 / 16777216)) (x := (11453509 / 16777216)) (x1 := (5383761 / 16777216)) (x2 := (2611465 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11104.r2v]; norm_num) m b h

theorem G11104_bal_23 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111545454637876 Y) (h : tf G11104.A Y < -(26116690132992 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11104.ok.fr (G11104.chX d) G11104.tu id0 (ga := (1006641 / 8388608)) (nu := (12525 / 4194304)) (dY := (5730511 / 16777216)) (dF := (1397003 / 8388608)) (b := (10537799 / 16777216)) (x := (11860473 / 16777216)) (x1 := (2793295 / 8388608)) (x2 := (5413915 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11104.r2v]; norm_num) m b h

/-- **The tube of the chart `G11104`, its width depends on the balance.** -/
theorem G11104.coupled {X Y : Config} (d : Dones X) (m : Min X Y) (bal : InB T0 rBw Y)
    (test : 16 + tf G11104.A Y / 98304 + (3125 / 24576) * balanceValue T0 Y < (176458806920741489 / 13510798882111488)) : Good X Y := by
  have low := balance_floor id0 m.unit
  by_cases b1 : balanceValue T0 Y ≤ (111424508358820 : ℝ) / 2 ^ 40
  · exact G11104_bal_1 d m b1 (by linarith only [test, low])
  have low := lt_of_not_ge b1
  by_cases b2 : balanceValue T0 Y ≤ (111430005916959 : ℝ) / 2 ^ 40
  · exact G11104_bal_2 d m b2 (by linarith only [test, low])
  have low := lt_of_not_ge b2
  by_cases b3 : balanceValue T0 Y ≤ (111435503475098 : ℝ) / 2 ^ 40
  · exact G11104_bal_3 d m b3 (by linarith only [test, low])
  have low := lt_of_not_ge b3
  by_cases b4 : balanceValue T0 Y ≤ (111441001033237 : ℝ) / 2 ^ 40
  · exact G11104_bal_4 d m b4 (by linarith only [test, low])
  have low := lt_of_not_ge b4
  by_cases b5 : balanceValue T0 Y ≤ (111446498591376 : ℝ) / 2 ^ 40
  · exact G11104_bal_5 d m b5 (by linarith only [test, low])
  have low := lt_of_not_ge b5
  by_cases b6 : balanceValue T0 Y ≤ (111451996149515 : ℝ) / 2 ^ 40
  · exact G11104_bal_6 d m b6 (by linarith only [test, low])
  have low := lt_of_not_ge b6
  by_cases b7 : balanceValue T0 Y ≤ (111457493707654 : ℝ) / 2 ^ 40
  · exact G11104_bal_7 d m b7 (by linarith only [test, low])
  have low := lt_of_not_ge b7
  by_cases b8 : balanceValue T0 Y ≤ (111462991265792 : ℝ) / 2 ^ 40
  · exact G11104_bal_8 d m b8 (by linarith only [test, low])
  have low := lt_of_not_ge b8
  by_cases b10 : balanceValue T0 Y ≤ (111473986382070 : ℝ) / 2 ^ 40
  · exact G11104_bal_10 d m b10 (by linarith only [test, low])
  have low := lt_of_not_ge b10
  by_cases b12 : balanceValue T0 Y ≤ (111484981498348 : ℝ) / 2 ^ 40
  · exact G11104_bal_12 d m b12 (by linarith only [test, low])
  have low := lt_of_not_ge b12
  by_cases b15 : balanceValue T0 Y ≤ (111501474172765 : ℝ) / 2 ^ 40
  · exact G11104_bal_15 d m b15 (by linarith only [test, low])
  have low := lt_of_not_ge b15
  by_cases b20 : balanceValue T0 Y ≤ (111528961963459 : ℝ) / 2 ^ 40
  · exact G11104_bal_20 d m b20 (by linarith only [test, low])
  have low := lt_of_not_ge b20
  exact G11104_bal_23 d m (le_trans bal (by norm_num [rBw])) (by linarith only [test, low])

end N19.Quartic
