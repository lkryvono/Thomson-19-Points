import Certificates.Valley.Coupled
import Certificates.Valley.G14118c

/-! # The tube of the chart `G14118` with a width that depends on the balance

The range of the balance is divided into finitely many parts; in each part the theorem of a tube with a constant width is used. Written by the search programs. -/

noncomputable section
namespace N19.Quartic
open N19.Near N19.Slab CAP CAP.Quartic CAP.Quartic.V
set_option maxHeartbeats 0

theorem G14118_bal_1 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111424508358820 Y) (h : tf G14118.A Y < -(26097138352128 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G14118.ok.fr (G14118.chX d) G14118.tu id0 (ga := (2573755 / 16777216)) (nu := (31797 / 8388608)) (dY := (684927 / 8388608)) (dF := (2992897 / 16777216)) (b := (3468253 / 8388608)) (x := (8081941 / 16777216)) (x1 := (3608793 / 16777216)) (x2 := (3529631 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G14118.r2v]; norm_num) m b h

theorem G14118_bal_2 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111430005916959 Y) (h : tf G14118.A Y < -(26098665603072 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G14118.ok.fr (G14118.chX d) G14118.tu id0 (ga := (2573755 / 16777216)) (nu := (31797 / 8388608)) (dY := (1812147 / 16777216)) (dF := (2977361 / 16777216)) (b := (7363263 / 16777216)) (x := (8579169 / 16777216)) (x1 := (480049 / 2097152)) (x2 := (1875523 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G14118.r2v]; norm_num) m b h

theorem G14118_bal_3 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111435503475098 Y) (h : tf G14118.A Y < -(26099954270208 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G14118.ok.fr (G14118.chX d) G14118.tu id0 (ga := (2573755 / 16777216)) (nu := (31797 / 8388608)) (dY := (1082965 / 8388608)) (dF := (741063 / 4194304)) (b := (7703937 / 16777216)) (x := (8976099 / 16777216)) (x1 := (4026107 / 16777216)) (x2 := (245511 / 1048576))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G14118.r2v]; norm_num) m b h

theorem G14118_bal_4 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111441001033237 Y) (h : tf G14118.A Y < -(26101107671040 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G14118.ok.fr (G14118.chX d) G14118.tu id0 (ga := (2573755 / 16777216)) (nu := (31797 / 8388608)) (dY := (617385 / 4194304)) (dF := (2952519 / 16777216)) (b := (3997907 / 8388608)) (x := (4658087 / 8388608)) (x1 := (1046453 / 4194304)) (x2 := (1020051 / 4194304))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G14118.r2v]; norm_num) m b h

theorem G14118_bal_5 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111446498591376 Y) (h : tf G14118.A Y < -(26102171025408 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G14118.ok.fr (G14118.chX d) G14118.tu id0 (ga := (2573755 / 16777216)) (nu := (31797 / 8388608)) (dY := (684927 / 4194304)) (dF := (1470851 / 8388608)) (b := (8255165 / 16777216)) (x := (601147 / 1048576)) (x1 := (4328181 / 16777216)) (x2 := (1053875 / 4194304))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G14118.r2v]; norm_num) m b h

theorem G14118_bal_6 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111451996149515 Y) (h : tf G14118.A Y < -(26103168712704 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G14118.ok.fr (G14118.chX d) G14118.tu id0 (ga := (2573755 / 16777216)) (nu := (31797 / 8388608)) (dY := (373191 / 2097152)) (dF := (2931553 / 16777216)) (b := (2122709 / 4194304)) (x := (2473235 / 4194304)) (x1 := (557241 / 2097152)) (x2 := (542327 / 2097152))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G14118.r2v]; norm_num) m b h

theorem G14118_bal_7 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111457493707654 Y) (h : tf G14118.A Y < -(26104115970048 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G14118.ok.fr (G14118.chX d) G14118.tu id0 (ga := (2573755 / 16777216)) (nu := (31797 / 8388608)) (dY := (3212593 / 16777216)) (dF := (2921917 / 16777216)) (b := (8708265 / 16777216)) (x := (5073137 / 8388608)) (x1 := (4577953 / 16777216)) (x2 := (4452349 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G14118.r2v]; norm_num) m b h

theorem G14118_bal_8 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111462991265792 Y) (h : tf G14118.A Y < -(26105022627840 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G14118.ok.fr (G14118.chX d) G14118.tu id0 (ga := (2573755 / 16777216)) (nu := (31797 / 8388608)) (dY := (3424635 / 16777216)) (dF := (1456347 / 8388608)) (b := (2227771 / 4194304)) (x := (1297823 / 2097152)) (x1 := (2345095 / 8388608)) (x2 := (4558567 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G14118.r2v]; norm_num) m b h

theorem G14118_bal_10 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111473986382070 Y) (h : tf G14118.A Y < -(26106741374976 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G14118.ok.fr (G14118.chX d) G14118.tu id0 (ga := (2573755 / 16777216)) (nu := (31797 / 8388608)) (dY := (3813513 / 16777216)) (dF := (1447605 / 8388608)) (b := (4641239 / 8388608)) (x := (10815307 / 16777216)) (x1 := (2448207 / 8388608)) (x2 := (2376695 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G14118.r2v]; norm_num) m b h

theorem G14118_bal_12 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111484981498348 Y) (h : tf G14118.A Y < -(26108362801152 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G14118.ok.fr (G14118.chX d) G14118.tu id0 (ga := (2573755 / 16777216)) (nu := (31797 / 8388608)) (dY := (4166249 / 16777216)) (dF := (719679 / 4194304)) (b := (300585 / 524288)) (x := (11207073 / 16777216)) (x1 := (5083903 / 16777216)) (x2 := (4930135 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G14118.r2v]; norm_num) m b h

theorem G14118_bal_15 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111501474172765 Y) (h : tf G14118.A Y < -(26110660657152 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G14118.ok.fr (G14118.chX d) G14118.tu id0 (ga := (2573755 / 16777216)) (nu := (31797 / 8388608)) (dY := (4645401 / 16777216)) (dF := (2855341 / 16777216)) (b := (10074497 / 16777216)) (x := (11738113 / 16777216)) (x1 := (5339243 / 16777216)) (x2 := (1292567 / 4194304))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G14118.r2v]; norm_num) m b h

theorem G14118_bal_20 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111528961963459 Y) (h : tf G14118.A Y < -(26114236170240 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G14118.ok.fr (G14118.chX d) G14118.tu id0 (ga := (2573755 / 16777216)) (nu := (31797 / 8388608)) (dY := (5349451 / 16777216)) (dF := (2818969 / 16777216)) (b := (10742175 / 16777216)) (x := (6258023 / 8388608)) (x1 := (5715807 / 16777216)) (x2 := (5523209 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G14118.r2v]; norm_num) m b h

theorem G14118_bal_23 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111545454637876 Y) (h : tf G14118.A Y < -(26116270374912 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G14118.ok.fr (G14118.chX d) G14118.tu id0 (ga := (2573755 / 16777216)) (nu := (31797 / 8388608)) (dY := (5730511 / 16777216)) (dF := (699569 / 4194304)) (b := (5551271 / 8388608)) (x := (12935921 / 16777216)) (x1 := (5920301 / 16777216)) (x2 := (2857143 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G14118.r2v]; norm_num) m b h

/-- **The tube of the chart `G14118`, its width depends on the balance.** -/
theorem G14118.coupled {X Y : Config} (d : Dones X) (m : Min X Y) (bal : InB T0 rBw Y)
    (test : 16 + tf G14118.A Y / 98304 + (1125 / 8192) * balanceValue T0 Y < (63466640062284001 / 4503599627370496)) : Good X Y := by
  have low := balance_floor id0 m.unit
  by_cases b1 : balanceValue T0 Y ≤ (111424508358820 : ℝ) / 2 ^ 40
  · exact G14118_bal_1 d m b1 (by linarith only [test, low])
  have low := lt_of_not_ge b1
  by_cases b2 : balanceValue T0 Y ≤ (111430005916959 : ℝ) / 2 ^ 40
  · exact G14118_bal_2 d m b2 (by linarith only [test, low])
  have low := lt_of_not_ge b2
  by_cases b3 : balanceValue T0 Y ≤ (111435503475098 : ℝ) / 2 ^ 40
  · exact G14118_bal_3 d m b3 (by linarith only [test, low])
  have low := lt_of_not_ge b3
  by_cases b4 : balanceValue T0 Y ≤ (111441001033237 : ℝ) / 2 ^ 40
  · exact G14118_bal_4 d m b4 (by linarith only [test, low])
  have low := lt_of_not_ge b4
  by_cases b5 : balanceValue T0 Y ≤ (111446498591376 : ℝ) / 2 ^ 40
  · exact G14118_bal_5 d m b5 (by linarith only [test, low])
  have low := lt_of_not_ge b5
  by_cases b6 : balanceValue T0 Y ≤ (111451996149515 : ℝ) / 2 ^ 40
  · exact G14118_bal_6 d m b6 (by linarith only [test, low])
  have low := lt_of_not_ge b6
  by_cases b7 : balanceValue T0 Y ≤ (111457493707654 : ℝ) / 2 ^ 40
  · exact G14118_bal_7 d m b7 (by linarith only [test, low])
  have low := lt_of_not_ge b7
  by_cases b8 : balanceValue T0 Y ≤ (111462991265792 : ℝ) / 2 ^ 40
  · exact G14118_bal_8 d m b8 (by linarith only [test, low])
  have low := lt_of_not_ge b8
  by_cases b10 : balanceValue T0 Y ≤ (111473986382070 : ℝ) / 2 ^ 40
  · exact G14118_bal_10 d m b10 (by linarith only [test, low])
  have low := lt_of_not_ge b10
  by_cases b12 : balanceValue T0 Y ≤ (111484981498348 : ℝ) / 2 ^ 40
  · exact G14118_bal_12 d m b12 (by linarith only [test, low])
  have low := lt_of_not_ge b12
  by_cases b15 : balanceValue T0 Y ≤ (111501474172765 : ℝ) / 2 ^ 40
  · exact G14118_bal_15 d m b15 (by linarith only [test, low])
  have low := lt_of_not_ge b15
  by_cases b20 : balanceValue T0 Y ≤ (111528961963459 : ℝ) / 2 ^ 40
  · exact G14118_bal_20 d m b20 (by linarith only [test, low])
  have low := lt_of_not_ge b20
  exact G14118_bal_23 d m (le_trans bal (by norm_num [rBw])) (by linarith only [test, low])

end N19.Quartic
