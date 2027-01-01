import Certificates.Valley.Coupled
import Certificates.Valley.G1446c

/-! # The tube of the chart `G1446` with a width that depends on the balance

The range of the balance is divided into finitely many parts; in each part the theorem of a tube with a constant width is used. Written by the search programs. -/

noncomputable section
namespace N19.Quartic
open N19.Near N19.Slab CAP CAP.Quartic CAP.Quartic.V
set_option maxHeartbeats 0

theorem G1446_bal_1 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111424508358820 Y) (h : tf G1446.A Y < -(26099488407552 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1446.ok.fr (G1446.chX d) G1446.tu id0 (ga := (1825697 / 16777216)) (nu := (45685 / 16777216)) (dY := (684927 / 8388608)) (dF := (2968991 / 16777216)) (b := (3082271 / 8388608)) (x := (3430831 / 8388608)) (x1 := (796737 / 4194304)) (x2 := (3130021 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1446.r2v]; norm_num) m b h

theorem G1446_bal_2 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111430005916959 Y) (h : tf G1446.A Y < -(26100838514688 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1446.ok.fr (G1446.chX d) G1446.tu id0 (ga := (1825697 / 16777216)) (nu := (45685 / 16777216)) (dY := (1812147 / 16777216)) (dF := (2955257 / 16777216)) (b := (6593101 / 16777216)) (x := (7338685 / 16777216)) (x1 := (3416571 / 16777216)) (x2 := (52365 / 262144))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1446.r2v]; norm_num) m b h

theorem G1446_bal_3 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111435503475098 Y) (h : tf G1446.A Y < -(26101984935936 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1446.ok.fr (G1446.chX d) G1446.tu id0 (ga := (1825697 / 16777216)) (nu := (45685 / 16777216)) (dY := (1082965 / 8388608)) (dF := (2943595 / 16777216)) (b := (3467611 / 8388608)) (x := (3859747 / 8388608)) (x1 := (3600661 / 16777216)) (x2 := (1764213 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1446.r2v]; norm_num) m b h

theorem G1446_bal_4 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111441001033237 Y) (h : tf G1446.A Y < -(26103015948288 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1446.ok.fr (G1446.chX d) G1446.tu id0 (ga := (1825697 / 16777216)) (nu := (45685 / 16777216)) (dY := (617385 / 4194304)) (dF := (2933107 / 16777216)) (b := (903543 / 2097152)) (x := (2011441 / 4194304)) (x1 := (1879471 / 8388608)) (x2 := (3680395 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1446.r2v]; norm_num) m b h

theorem G1446_bal_5 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111446498591376 Y) (h : tf G1446.A Y < -(26103970086912 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1446.ok.fr (G1446.chX d) G1446.tu id0 (ga := (1825697 / 16777216)) (nu := (45685 / 16777216)) (dY := (684927 / 4194304)) (dF := (2923401 / 16777216)) (b := (3744403 / 8388608)) (x := (8335681 / 16777216)) (x1 := (1950009 / 8388608)) (x2 := (953909 / 4194304))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1446.r2v]; norm_num) m b h

theorem G1446_bal_6 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111451996149515 Y) (h : tf G1446.A Y < -(26104868192256 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1446.ok.fr (G1446.chX d) G1446.tu id0 (ga := (1825697 / 16777216)) (nu := (45685 / 16777216)) (dY := (373191 / 2097152)) (dF := (2914265 / 16777216)) (b := (3862745 / 8388608)) (x := (4299565 / 8388608)) (x1 := (2014285 / 8388608)) (x2 := (3938699 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1446.r2v]; norm_num) m b h

theorem G1446_bal_7 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111457493707654 Y) (h : tf G1446.A Y < -(26105723142144 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1446.ok.fr (G1446.chX d) G1446.tu id0 (ga := (1825697 / 16777216)) (nu := (45685 / 16777216)) (dY := (3212593 / 16777216)) (dF := (90799 / 524288)) (b := (3971929 / 8388608)) (x := (552637 / 1048576)) (x1 := (2073737 / 8388608)) (x2 := (2026191 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1446.r2v]; norm_num) m b h

theorem G1446_bal_8 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111462991265792 Y) (h : tf G1446.A Y < -(26106543489024 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1446.ok.fr (G1446.chX d) G1446.tu id0 (ga := (1825697 / 16777216)) (nu := (45685 / 16777216)) (dY := (3424635 / 16777216)) (dF := (2897223 / 16777216)) (b := (8147555 / 16777216)) (x := (9068925 / 16777216)) (x1 := (2129325 / 8388608)) (x2 := (4158551 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1446.r2v]; norm_num) m b h

theorem G1446_bal_10 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111473986382070 Y) (h : tf G1446.A Y < -(26108103475200 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1446.ok.fr (G1446.chX d) G1446.tu id0 (ga := (1825697 / 16777216)) (nu := (45685 / 16777216)) (dY := (3813513 / 16777216)) (dF := (1440677 / 8388608)) (b := (2130141 / 4194304)) (x := (9484115 / 16777216)) (x1 := (4462891 / 16777216)) (x2 := (4353281 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1446.r2v]; norm_num) m b h

theorem G1446_bal_12 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111484981498348 Y) (h : tf G1446.A Y < -(26109580296192 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1446.ok.fr (G1446.chX d) G1446.tu id0 (ga := (1825697 / 16777216)) (nu := (45685 / 16777216)) (dY := (4166249 / 16777216)) (dF := (2866331 / 16777216)) (b := (8858277 / 16777216)) (x := (9860019 / 16777216)) (x1 := (1162135 / 4194304)) (x2 := (4529937 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1446.r2v]; norm_num) m b h

theorem G1446_bal_15 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111501474172765 Y) (h : tf G1446.A Y < -(26111680856064 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1446.ok.fr (G1446.chX d) G1446.tu id0 (ga := (1825697 / 16777216)) (nu := (45685 / 16777216)) (dY := (4645401 / 16777216)) (dF := (2844963 / 16777216)) (b := (9316061 / 16777216)) (x := (10369571 / 16777216)) (x1 := (4901317 / 16777216)) (x2 := (4769941 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1446.r2v]; norm_num) m b h

theorem G1446_bal_20 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111528961963459 Y) (h : tf G1446.A Y < -(26114964897792 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1446.ok.fr (G1446.chX d) G1446.tu id0 (ga := (1825697 / 16777216)) (nu := (45685 / 16777216)) (dY := (5349451 / 16777216)) (dF := (702889 / 4194304)) (b := (624169 / 1048576)) (x := (5558027 / 8388608)) (x1 := (2636991 / 8388608)) (x2 := (5122677 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1446.r2v]; norm_num) m b h

theorem G1446_bal_23 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111545454637876 Y) (h : tf G1446.A Y < -(26116840439808 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1446.ok.fr (G1446.chX d) G1446.tu id0 (ga := (1825697 / 16777216)) (nu := (45685 / 16777216)) (dY := (5730511 / 16777216)) (dF := (2792477 / 16777216)) (b := (10348685 / 16777216)) (x := (5759485 / 8388608)) (x1 := (1369075 / 4194304)) (x2 := (2656817 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1446.r2v]; norm_num) m b h

/-- **The tube of the chart `G1446`, its width depends on the balance.** -/
theorem G1446.coupled {X Y : Config} (d : Dones X) (m : Min X Y) (bal : InB T0 rBw Y)
    (test : 16 + tf G1446.A Y / 98304 + (6125 / 49152) * balanceValue T0 Y < (345944980323304649 / 27021597764222976)) : Good X Y := by
  have low := balance_floor id0 m.unit
  by_cases b1 : balanceValue T0 Y ≤ (111424508358820 : ℝ) / 2 ^ 40
  · exact G1446_bal_1 d m b1 (by linarith only [test, low])
  have low := lt_of_not_ge b1
  by_cases b2 : balanceValue T0 Y ≤ (111430005916959 : ℝ) / 2 ^ 40
  · exact G1446_bal_2 d m b2 (by linarith only [test, low])
  have low := lt_of_not_ge b2
  by_cases b3 : balanceValue T0 Y ≤ (111435503475098 : ℝ) / 2 ^ 40
  · exact G1446_bal_3 d m b3 (by linarith only [test, low])
  have low := lt_of_not_ge b3
  by_cases b4 : balanceValue T0 Y ≤ (111441001033237 : ℝ) / 2 ^ 40
  · exact G1446_bal_4 d m b4 (by linarith only [test, low])
  have low := lt_of_not_ge b4
  by_cases b5 : balanceValue T0 Y ≤ (111446498591376 : ℝ) / 2 ^ 40
  · exact G1446_bal_5 d m b5 (by linarith only [test, low])
  have low := lt_of_not_ge b5
  by_cases b6 : balanceValue T0 Y ≤ (111451996149515 : ℝ) / 2 ^ 40
  · exact G1446_bal_6 d m b6 (by linarith only [test, low])
  have low := lt_of_not_ge b6
  by_cases b7 : balanceValue T0 Y ≤ (111457493707654 : ℝ) / 2 ^ 40
  · exact G1446_bal_7 d m b7 (by linarith only [test, low])
  have low := lt_of_not_ge b7
  by_cases b8 : balanceValue T0 Y ≤ (111462991265792 : ℝ) / 2 ^ 40
  · exact G1446_bal_8 d m b8 (by linarith only [test, low])
  have low := lt_of_not_ge b8
  by_cases b10 : balanceValue T0 Y ≤ (111473986382070 : ℝ) / 2 ^ 40
  · exact G1446_bal_10 d m b10 (by linarith only [test, low])
  have low := lt_of_not_ge b10
  by_cases b12 : balanceValue T0 Y ≤ (111484981498348 : ℝ) / 2 ^ 40
  · exact G1446_bal_12 d m b12 (by linarith only [test, low])
  have low := lt_of_not_ge b12
  by_cases b15 : balanceValue T0 Y ≤ (111501474172765 : ℝ) / 2 ^ 40
  · exact G1446_bal_15 d m b15 (by linarith only [test, low])
  have low := lt_of_not_ge b15
  by_cases b20 : balanceValue T0 Y ≤ (111528961963459 : ℝ) / 2 ^ 40
  · exact G1446_bal_20 d m b20 (by linarith only [test, low])
  have low := lt_of_not_ge b20
  exact G1446_bal_23 d m (le_trans bal (by norm_num [rBw])) (by linarith only [test, low])

end N19.Quartic
