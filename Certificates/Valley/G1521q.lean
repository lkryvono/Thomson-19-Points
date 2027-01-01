import Certificates.Valley.Coupled
import Certificates.Valley.G1521c

/-! # The tube of the chart `G1521` with a width that depends on the balance

The range of the balance is divided into finitely many parts; in each part the theorem of a tube with a constant width is used. Written by the search programs. -/

noncomputable section
namespace N19.Quartic
open N19.Near N19.Slab CAP CAP.Quartic CAP.Quartic.V
set_option maxHeartbeats 0

theorem G1521_bal_1 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111424508358820 Y) (h : tf G1521.A Y < -(26106453835776 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1521.ok.fr (G1521.chX d) G1521.tu id0 (ga := (2304277 / 16777216)) (nu := (14251 / 4194304)) (dY := (684927 / 8388608)) (dF := (2898135 / 16777216)) (b := (3286133 / 8388608)) (x := (3764249 / 8388608)) (x1 := (3409519 / 16777216)) (x2 := (417611 / 2097152))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1521.r2v]; norm_num) m b h

theorem G1521_bal_2 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111430005916959 Y) (h : tf G1521.A Y < -(26107898118144 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1521.ok.fr (G1521.chX d) G1521.tu id0 (ga := (2304277 / 16777216)) (nu := (14251 / 4194304)) (dY := (1812147 / 16777216)) (dF := (2883443 / 16777216)) (b := (6999867 / 16777216)) (x := (8018313 / 16777216)) (x1 := (227515 / 1048576)) (x2 := (3562267 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1521.r2v]; norm_num) m b h

theorem G1521_bal_3 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111435503475098 Y) (h : tf G1521.A Y < -(26109120233472 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1521.ok.fr (G1521.chX d) G1521.tu id0 (ga := (2304277 / 16777216)) (nu := (14251 / 4194304)) (dY := (1082965 / 8388608)) (dF := (2871011 / 16777216)) (b := (3670609 / 8388608)) (x := (8409329 / 16777216)) (x1 := (956309 / 4194304)) (x2 := (3739367 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1521.r2v]; norm_num) m b h

theorem G1521_bal_4 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111441001033237 Y) (h : tf G1521.A Y < -(26110216323072 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1521.ok.fr (G1521.chX d) G1521.tu id0 (ga := (2304277 / 16777216)) (nu := (14251 / 4194304)) (dY := (617385 / 4194304)) (dF := (2859861 / 16777216)) (b := (3816839 / 8388608)) (x := (2186085 / 4194304)) (x1 := (498039 / 2097152)) (x2 := (486421 / 2097152))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1521.r2v]; norm_num) m b h

theorem G1521_bal_5 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111446498591376 Y) (h : tf G1521.A Y < -(26111228657664 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1521.ok.fr (G1521.chX d) G1521.tu id0 (ga := (2304277 / 16777216)) (nu := (14251 / 4194304)) (dY := (684927 / 4194304)) (dF := (2849563 / 16777216)) (b := (1973387 / 4194304)) (x := (2260505 / 4194304)) (x1 := (128941 / 524288)) (x2 := (2013319 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1521.r2v]; norm_num) m b h

theorem G1521_bal_6 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111451996149515 Y) (h : tf G1521.A Y < -(26112179748864 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1521.ok.fr (G1521.chX d) G1521.tu id0 (ga := (2304277 / 16777216)) (nu := (14251 / 4194304)) (dY := (373191 / 2097152)) (dF := (177493 / 1048576)) (b := (8129693 / 16777216)) (x := (9312523 / 16777216)) (x1 := (2127667 / 8388608)) (x2 := (4149729 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1521.r2v]; norm_num) m b h

theorem G1521_bal_7 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111457493707654 Y) (h : tf G1521.A Y < -(26113083850752 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1521.ok.fr (G1521.chX d) G1521.tu id0 (ga := (2304277 / 16777216)) (nu := (14251 / 4194304)) (dY := (3212593 / 16777216)) (dF := (2830691 / 16777216)) (b := (8347561 / 16777216)) (x := (4781045 / 8388608)) (x1 := (4374867 / 16777216)) (x2 := (4263439 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1521.r2v]; norm_num) m b h

theorem G1521_bal_8 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111462991265792 Y) (h : tf G1521.A Y < -(26113950302208 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1521.ok.fr (G1521.chX d) G1521.tu id0 (ga := (2304277 / 16777216)) (nu := (14251 / 4194304)) (dY := (3424635 / 16777216)) (dF := (2821877 / 16777216)) (b := (8550789 / 16777216)) (x := (4897443 / 8388608)) (x1 := (4486639 / 16777216)) (x2 := (2184817 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1521.r2v]; norm_num) m b h

theorem G1521_bal_10 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111473986382070 Y) (h : tf G1521.A Y < -(26115594928128 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1521.ok.fr (G1521.chX d) G1521.tu id0 (ga := (2304277 / 16777216)) (nu := (14251 / 4194304)) (dY := (3813513 / 16777216)) (dF := (2805147 / 16777216)) (b := (8922937 / 16777216)) (x := (2555295 / 4194304)) (x1 := (4691997 / 16777216)) (x2 := (2282207 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1521.r2v]; norm_num) m b h

theorem G1521_bal_12 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111484981498348 Y) (h : tf G1521.A Y < -(26117148917760 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1521.ok.fr (G1521.chX d) G1521.tu id0 (ga := (2304277 / 16777216)) (nu := (14251 / 4194304)) (dY := (4166249 / 16777216)) (dF := (2789339 / 16777216)) (b := (9259865 / 16777216)) (x := (10607129 / 16777216)) (x1 := (1219671 / 4194304)) (x2 := (2370559 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1521.r2v]; norm_num) m b h

theorem G1521_bal_15 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111501474172765 Y) (h : tf G1521.A Y < -(26119354761216 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1521.ok.fr (G1521.chX d) G1521.tu id0 (ga := (2304277 / 16777216)) (nu := (14251 / 4194304)) (dY := (4645401 / 16777216)) (dF := (691725 / 4194304)) (b := (4858289 / 8388608)) (x := (2782573 / 4194304)) (x1 := (5132911 / 16777216)) (x2 := (622649 / 2097152))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1521.r2v]; norm_num) m b h

theorem G1521_bal_20 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111528961963459 Y) (h : tf G1521.A Y < -(26122794516480 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1521.ok.fr (G1521.chX d) G1521.tu id0 (ga := (2304277 / 16777216)) (nu := (14251 / 4194304)) (dY := (5349451 / 16777216)) (dF := (2731909 / 16777216)) (b := (10385637 / 16777216)) (x := (1487087 / 2097152)) (x1 := (1376947 / 4194304)) (x2 := (5334039 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1521.r2v]; norm_num) m b h

theorem G1521_bal_23 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111545454637876 Y) (h : tf G1521.A Y < -(26124754993152 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1521.ok.fr (G1521.chX d) G1521.tu id0 (ga := (2304277 / 16777216)) (nu := (14251 / 4194304)) (dY := (5730511 / 16777216)) (dF := (1355983 / 8388608)) (b := (5373377 / 8388608)) (x := (12310353 / 16777216)) (x1 := (5711343 / 16777216)) (x2 := (5525061 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1521.r2v]; norm_num) m b h

/-- **The tube of the chart `G1521`, its width depends on the balance.** -/
theorem G1521.coupled {X Y : Config} (d : Dones X) (m : Min X Y) (bal : InB T0 rBw Y)
    (test : 16 + tf G1521.A Y / 98304 + (1625 / 12288) * balanceValue T0 Y < (91680291571106117 / 6755399441055744)) : Good X Y := by
  have low := balance_floor id0 m.unit
  by_cases b1 : balanceValue T0 Y ≤ (111424508358820 : ℝ) / 2 ^ 40
  · exact G1521_bal_1 d m b1 (by linarith only [test, low])
  have low := lt_of_not_ge b1
  by_cases b2 : balanceValue T0 Y ≤ (111430005916959 : ℝ) / 2 ^ 40
  · exact G1521_bal_2 d m b2 (by linarith only [test, low])
  have low := lt_of_not_ge b2
  by_cases b3 : balanceValue T0 Y ≤ (111435503475098 : ℝ) / 2 ^ 40
  · exact G1521_bal_3 d m b3 (by linarith only [test, low])
  have low := lt_of_not_ge b3
  by_cases b4 : balanceValue T0 Y ≤ (111441001033237 : ℝ) / 2 ^ 40
  · exact G1521_bal_4 d m b4 (by linarith only [test, low])
  have low := lt_of_not_ge b4
  by_cases b5 : balanceValue T0 Y ≤ (111446498591376 : ℝ) / 2 ^ 40
  · exact G1521_bal_5 d m b5 (by linarith only [test, low])
  have low := lt_of_not_ge b5
  by_cases b6 : balanceValue T0 Y ≤ (111451996149515 : ℝ) / 2 ^ 40
  · exact G1521_bal_6 d m b6 (by linarith only [test, low])
  have low := lt_of_not_ge b6
  by_cases b7 : balanceValue T0 Y ≤ (111457493707654 : ℝ) / 2 ^ 40
  · exact G1521_bal_7 d m b7 (by linarith only [test, low])
  have low := lt_of_not_ge b7
  by_cases b8 : balanceValue T0 Y ≤ (111462991265792 : ℝ) / 2 ^ 40
  · exact G1521_bal_8 d m b8 (by linarith only [test, low])
  have low := lt_of_not_ge b8
  by_cases b10 : balanceValue T0 Y ≤ (111473986382070 : ℝ) / 2 ^ 40
  · exact G1521_bal_10 d m b10 (by linarith only [test, low])
  have low := lt_of_not_ge b10
  by_cases b12 : balanceValue T0 Y ≤ (111484981498348 : ℝ) / 2 ^ 40
  · exact G1521_bal_12 d m b12 (by linarith only [test, low])
  have low := lt_of_not_ge b12
  by_cases b15 : balanceValue T0 Y ≤ (111501474172765 : ℝ) / 2 ^ 40
  · exact G1521_bal_15 d m b15 (by linarith only [test, low])
  have low := lt_of_not_ge b15
  by_cases b20 : balanceValue T0 Y ≤ (111528961963459 : ℝ) / 2 ^ 40
  · exact G1521_bal_20 d m b20 (by linarith only [test, low])
  have low := lt_of_not_ge b20
  exact G1521_bal_23 d m (le_trans bal (by norm_num [rBw])) (by linarith only [test, low])

end N19.Quartic
