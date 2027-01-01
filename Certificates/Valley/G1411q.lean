import Certificates.Valley.Coupled
import Certificates.Valley.G1411c

/-! # The tube of the chart `G1411` with a width that depends on the balance

The range of the balance is divided into finitely many parts; in each part the theorem of a tube with a constant width is used. Written by the search programs. -/

noncomputable section
namespace N19.Quartic
open N19.Near N19.Slab CAP CAP.Quartic CAP.Quartic.V
set_option maxHeartbeats 0

theorem G1411_bal_1 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111424508358820 Y) (h : tf G1411.A Y < -(26124560154624 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1411.ok.fr (G1411.chX d) G1411.tu id0 (ga := (1945299 / 16777216)) (nu := (12217 / 4194304)) (dY := (684927 / 8388608)) (dF := (678487 / 4194304)) (b := (6029101 / 16777216)) (x := (6763657 / 16777216)) (x1 := (3115539 / 16777216)) (x2 := (765061 / 4194304))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1411.r2v]; norm_num) m b h

theorem G1411_bal_2 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111430005916959 Y) (h : tf G1411.A Y < -(26125882736640 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1411.ok.fr (G1411.chX d) G1411.tu id0 (ga := (1945299 / 16777216)) (nu := (12217 / 4194304)) (dY := (1812147 / 16777216)) (dF := (1350247 / 8388608)) (b := (1614485 / 4194304)) (x := (7244743 / 16777216)) (x1 := (3345113 / 16777216)) (x2 := (1640789 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1411.r2v]; norm_num) m b h

theorem G1411_bal_3 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111435503475098 Y) (h : tf G1411.A Y < -(26127007236096 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1411.ok.fr (G1411.chX d) G1411.tu id0 (ga := (1945299 / 16777216)) (nu := (12217 / 4194304)) (dY := (1082965 / 8388608)) (dF := (2689055 / 16777216)) (b := (1700071 / 4194304)) (x := (7628797 / 16777216)) (x1 := (3529171 / 16777216)) (x2 := (216165 / 1048576))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1411.r2v]; norm_num) m b h

theorem G1411_bal_4 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111441001033237 Y) (h : tf G1411.A Y < -(26128019374080 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1411.ok.fr (G1411.chX d) G1411.tu id0 (ga := (1945299 / 16777216)) (nu := (12217 / 4194304)) (dY := (617385 / 4194304)) (dF := (2678759 / 16777216)) (b := (3546799 / 8388608)) (x := (7957847 / 16777216)) (x1 := (3687429 / 16777216)) (x2 := (3610605 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1411.r2v]; norm_num) m b h

theorem G1411_bal_5 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111446498591376 Y) (h : tf G1411.A Y < -(26128956801024 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1411.ok.fr (G1411.chX d) G1411.tu id0 (ga := (1945299 / 16777216)) (nu := (12217 / 4194304)) (dY := (684927 / 4194304)) (dF := (2669223 / 16777216)) (b := (3677115 / 8388608)) (x := (8250233 / 16777216)) (x1 := (3828489 / 16777216)) (x2 := (3745843 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1411.r2v]; norm_num) m b h

theorem G1411_bal_6 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111451996149515 Y) (h : tf G1411.A Y < -(26129839767552 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1411.ok.fr (G1411.chX d) G1411.tu id0 (ga := (1945299 / 16777216)) (nu := (12217 / 4194304)) (dY := (373191 / 2097152)) (dF := (2660241 / 16777216)) (b := (1897767 / 4194304)) (x := (4257963 / 8388608)) (x1 := (3957029 / 16777216)) (x2 := (483613 / 2097152))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1411.r2v]; norm_num) m b h

theorem G1411_bal_7 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111457493707654 Y) (h : tf G1411.A Y < -(26130680758272 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1411.ok.fr (G1411.chX d) G1411.tu id0 (ga := (1945299 / 16777216)) (nu := (12217 / 4194304)) (dY := (3212593 / 16777216)) (dF := (1325843 / 8388608)) (b := (3904789 / 8388608)) (x := (4380529 / 8388608)) (x1 := (4075925 / 16777216)) (x2 := (497823 / 2097152))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1411.r2v]; norm_num) m b h

theorem G1411_bal_8 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111462991265792 Y) (h : tf G1411.A Y < -(26131488129024 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1411.ok.fr (G1411.chX d) G1411.tu id0 (ga := (1945299 / 16777216)) (nu := (12217 / 4194304)) (dY := (3424635 / 16777216)) (dF := (2643473 / 16777216)) (b := (8013407 / 16777216)) (x := (1123715 / 2097152)) (x1 := (4187095 / 16777216)) (x2 := (2044375 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1411.r2v]; norm_num) m b h

theorem G1411_bal_10 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111473986382070 Y) (h : tf G1411.A Y < -(26133024227328 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1411.ok.fr (G1411.chX d) G1411.tu id0 (ga := (1945299 / 16777216)) (nu := (12217 / 4194304)) (dY := (3813513 / 16777216)) (dF := (2627847 / 16777216)) (b := (8386659 / 16777216)) (x := (147007 / 262144)) (x1 := (1097833 / 4194304)) (x2 := (4283477 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1411.r2v]; norm_num) m b h

theorem G1411_bal_12 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111484981498348 Y) (h : tf G1411.A Y < -(26134479618048 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1411.ok.fr (G1411.chX d) G1411.tu id0 (ga := (1945299 / 16777216)) (nu := (12217 / 4194304)) (dY := (4166249 / 16777216)) (dF := (1306521 / 8388608)) (b := (4362295 / 8388608)) (x := (4893775 / 8388608)) (x1 := (572123 / 2097152)) (x2 := (139379 / 524288))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1411.r2v]; norm_num) m b h

theorem G1411_bal_15 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111501474172765 Y) (h : tf G1411.A Y < -(26136551079936 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1411.ok.fr (G1411.chX d) G1411.tu id0 (ga := (1945299 / 16777216)) (nu := (12217 / 4194304)) (dY := (4645401 / 16777216)) (dF := (1295985 / 8388608)) (b := (4591335 / 8388608)) (x := (10301441 / 16777216)) (x1 := (4829777 / 16777216)) (x2 := (4700127 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1411.r2v]; norm_num) m b h

theorem G1411_bal_20 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111528961963459 Y) (h : tf G1411.A Y < -(26139792457728 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1411.ok.fr (G1411.chX d) G1411.tu id0 (ga := (1945299 / 16777216)) (nu := (12217 / 4194304)) (dY := (5349451 / 16777216)) (dF := (2558997 / 16777216)) (b := (9853747 / 16777216)) (x := (5527139 / 8388608)) (x1 := (2601243 / 8388608)) (x2 := (5052855 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1411.r2v]; norm_num) m b h

theorem G1411_bal_23 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111545454637876 Y) (h : tf G1411.A Y < -(26141645094912 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1411.ok.fr (G1411.chX d) G1411.tu id0 (ga := (1945299 / 16777216)) (nu := (12217 / 4194304)) (dY := (5730511 / 16777216)) (dF := (2540151 / 16777216)) (b := (10215961 / 16777216)) (x := (5730311 / 8388608)) (x1 := (2702419 / 8388608)) (x2 := (163869 / 524288))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1411.r2v]; norm_num) m b h

/-- **The tube of the chart `G1411`, its width depends on the balance.** -/
theorem G1411.coupled {X Y : Config} (d : Dones X) (m : Min X Y) (bal : InB T0 rBw Y)
    (test : 16 + tf G1411.A Y / 98304 + (125 / 1024) * balanceValue T0 Y < (7053554275581977 / 562949953421312)) : Good X Y := by
  have low := balance_floor id0 m.unit
  by_cases b1 : balanceValue T0 Y ≤ (111424508358820 : ℝ) / 2 ^ 40
  · exact G1411_bal_1 d m b1 (by linarith only [test, low])
  have low := lt_of_not_ge b1
  by_cases b2 : balanceValue T0 Y ≤ (111430005916959 : ℝ) / 2 ^ 40
  · exact G1411_bal_2 d m b2 (by linarith only [test, low])
  have low := lt_of_not_ge b2
  by_cases b3 : balanceValue T0 Y ≤ (111435503475098 : ℝ) / 2 ^ 40
  · exact G1411_bal_3 d m b3 (by linarith only [test, low])
  have low := lt_of_not_ge b3
  by_cases b4 : balanceValue T0 Y ≤ (111441001033237 : ℝ) / 2 ^ 40
  · exact G1411_bal_4 d m b4 (by linarith only [test, low])
  have low := lt_of_not_ge b4
  by_cases b5 : balanceValue T0 Y ≤ (111446498591376 : ℝ) / 2 ^ 40
  · exact G1411_bal_5 d m b5 (by linarith only [test, low])
  have low := lt_of_not_ge b5
  by_cases b6 : balanceValue T0 Y ≤ (111451996149515 : ℝ) / 2 ^ 40
  · exact G1411_bal_6 d m b6 (by linarith only [test, low])
  have low := lt_of_not_ge b6
  by_cases b7 : balanceValue T0 Y ≤ (111457493707654 : ℝ) / 2 ^ 40
  · exact G1411_bal_7 d m b7 (by linarith only [test, low])
  have low := lt_of_not_ge b7
  by_cases b8 : balanceValue T0 Y ≤ (111462991265792 : ℝ) / 2 ^ 40
  · exact G1411_bal_8 d m b8 (by linarith only [test, low])
  have low := lt_of_not_ge b8
  by_cases b10 : balanceValue T0 Y ≤ (111473986382070 : ℝ) / 2 ^ 40
  · exact G1411_bal_10 d m b10 (by linarith only [test, low])
  have low := lt_of_not_ge b10
  by_cases b12 : balanceValue T0 Y ≤ (111484981498348 : ℝ) / 2 ^ 40
  · exact G1411_bal_12 d m b12 (by linarith only [test, low])
  have low := lt_of_not_ge b12
  by_cases b15 : balanceValue T0 Y ≤ (111501474172765 : ℝ) / 2 ^ 40
  · exact G1411_bal_15 d m b15 (by linarith only [test, low])
  have low := lt_of_not_ge b15
  by_cases b20 : balanceValue T0 Y ≤ (111528961963459 : ℝ) / 2 ^ 40
  · exact G1411_bal_20 d m b20 (by linarith only [test, low])
  have low := lt_of_not_ge b20
  exact G1411_bal_23 d m (le_trans bal (by norm_num [rBw])) (by linarith only [test, low])

end N19.Quartic
