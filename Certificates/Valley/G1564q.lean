import Certificates.Valley.Coupled
import Certificates.Valley.G1564c

/-! # The tube of the chart `G1564` with a width that depends on the balance

The range of the balance is divided into finitely many parts; in each part the theorem of a tube with a constant width is used. Written by the search programs. -/

noncomputable section
namespace N19.Quartic
open N19.Near N19.Slab CAP CAP.Quartic CAP.Quartic.V
set_option maxHeartbeats 0

theorem G1564_bal_1 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111424508358820 Y) (h : tf G1564.A Y < -(26078240096256 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1564.ok.fr (G1564.chX d) G1564.tu id0 (ga := (57691 / 2097152)) (nu := (11533 / 16777216)) (dY := (684927 / 8388608)) (dF := (796285 / 4194304)) (b := (2508261 / 8388608)) (x := (5148603 / 16777216)) (x1 := (2570817 / 16777216)) (x2 := (317389 / 2097152))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1564.r2v]; norm_num) m b h

theorem G1564_bal_2 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111430005916959 Y) (h : tf G1564.A Y < -(26079329599488 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1564.ok.fr (G1564.chX d) G1564.tu id0 (ga := (57691 / 2097152)) (nu := (11533 / 16777216)) (dY := (1812147 / 16777216)) (dF := (3174057 / 16777216)) (b := (1361933 / 4194304)) (x := (2795583 / 8388608)) (x1 := (2797797 / 16777216)) (x2 := (1380183 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1564.r2v]; norm_num) m b h

theorem G1564_bal_3 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111435503475098 Y) (h : tf G1564.A Y < -(26080266633216 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1564.ok.fr (G1564.chX d) G1564.tu id0 (ga := (57691 / 2097152)) (nu := (11533 / 16777216)) (dY := (1082965 / 8388608)) (dF := (3164525 / 16777216)) (b := (5791983 / 16777216)) (x := (5944481 / 16777216)) (x1 := (2979705 / 16777216)) (x2 := (2937357 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1564.r2v]; norm_num) m b h

theorem G1564_bal_4 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111441001033237 Y) (h : tf G1564.A Y < -(26081117257728 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1564.ok.fr (G1564.chX d) G1564.tu id0 (ga := (57691 / 2097152)) (nu := (11533 / 16777216)) (dY := (617385 / 4194304)) (dF := (98621 / 524288)) (b := (1521735 / 4194304)) (x := (1561801 / 4194304)) (x1 := (3136063 / 16777216)) (x2 := (1544629 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1564.r2v]; norm_num) m b h

theorem G1564_bal_5 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111446498591376 Y) (h : tf G1564.A Y < -(26081910276096 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1564.ok.fr (G1564.chX d) G1564.tu id0 (ga := (57691 / 2097152)) (nu := (11533 / 16777216)) (dY := (684927 / 4194304)) (dF := (3147805 / 16777216)) (b := (6349041 / 16777216)) (x := (3258103 / 8388608)) (x1 := (3275391 / 16777216)) (x2 := (3224435 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1564.r2v]; norm_num) m b h

theorem G1564_bal_6 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111451996149515 Y) (h : tf G1564.A Y < -(26082661416960 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1564.ok.fr (G1564.chX d) G1564.tu id0 (ga := (57691 / 2097152)) (nu := (11533 / 16777216)) (dY := (373191 / 2097152)) (dF := (785041 / 4194304)) (b := (1646805 / 4194304)) (x := (422541 / 1048576)) (x1 := (212645 / 1048576)) (x2 := (836859 / 4194304))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1564.r2v]; norm_num) m b h

theorem G1564_bal_7 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111457493707654 Y) (h : tf G1564.A Y < -(26083380215808 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1564.ok.fr (G1564.chX d) G1564.tu id0 (ga := (57691 / 2097152)) (nu := (11533 / 16777216)) (dY := (3212593 / 16777216)) (dF := (783213 / 4194304)) (b := (6806973 / 16777216)) (x := (3493097 / 8388608)) (x1 := (3519699 / 16777216)) (x2 := (865265 / 4194304))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1564.r2v]; norm_num) m b h

theorem G1564_bal_8 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111462991265792 Y) (h : tf G1564.A Y < -(26084073160704 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1564.ok.fr (G1564.chX d) G1564.tu id0 (ga := (57691 / 2097152)) (nu := (11533 / 16777216)) (dY := (3424635 / 16777216)) (dF := (3125803 / 16777216)) (b := (3505983 / 8388608)) (x := (7196585 / 16777216)) (x1 := (3629427 / 16777216)) (x2 := (891793 / 4194304))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1564.r2v]; norm_num) m b h

theorem G1564_bal_9 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111468488823931 Y) (h : tf G1564.A Y < -(26084744871936 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1564.ok.fr (G1564.chX d) G1564.tu id0 (ga := (57691 / 2097152)) (nu := (11533 / 16777216)) (dY := (3624293 / 16777216)) (dF := (1559485 / 8388608)) (b := (7204791 / 16777216)) (x := (7394487 / 16777216)) (x1 := (3732849 / 16777216)) (x2 := (1833545 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1564.r2v]; norm_num) m b h

theorem G1564_bal_11 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111479483940209 Y) (h : tf G1564.A Y < -(26086036881408 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1564.ok.fr (G1564.chX d) G1564.tu id0 (ga := (57691 / 2097152)) (nu := (11533 / 16777216)) (dY := (3993777 / 16777216)) (dF := (3105827 / 16777216)) (b := (1890283 / 4194304)) (x := (3880105 / 8388608)) (x1 := (981125 / 4194304)) (x2 := (963003 / 4194304))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1564.r2v]; norm_num) m b h

theorem G1564_bal_13 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111490479056487 Y) (h : tf G1564.A Y < -(26087274823680 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1564.ok.fr (G1564.chX d) G1564.tu id0 (ga := (57691 / 2097152)) (nu := (11533 / 16777216)) (dY := (4331859 / 16777216)) (dF := (1546617 / 8388608)) (b := (7886621 / 16777216)) (x := (8094269 / 16777216)) (x1 := (64065 / 262144)) (x2 := (2010617 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1564.r2v]; norm_num) m b h

theorem G1564_bal_16 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111506971730904 Y) (h : tf G1564.A Y < -(26089055305728 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1564.ok.fr (G1564.chX d) G1564.tu id0 (ga := (57691 / 2097152)) (nu := (11533 / 16777216)) (dY := (4794489 / 16777216)) (dF := (1537561 / 8388608)) (b := (8331139 / 16777216)) (x := (4275245 / 8388608)) (x1 := (16957 / 65536)) (x2 := (4252821 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1564.r2v]; norm_num) m b h

theorem G1564_bal_21 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111534459521598 Y) (h : tf G1564.A Y < -(26091874861056 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1564.ok.fr (G1564.chX d) G1564.tu id0 (ga := (57691 / 2097152)) (nu := (11533 / 16777216)) (dY := (684927 / 2097152)) (dF := (380805 / 2097152)) (b := (1123423 / 2097152)) (x := (4612007 / 8388608)) (x1 := (4698519 / 16777216)) (x2 := (143617 / 524288))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1564.r2v]; norm_num) m b h

theorem G1564_bal_23 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111545454637876 Y) (h : tf G1564.A Y < -(26092963381248 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1564.ok.fr (G1564.chX d) G1564.tu id0 (ga := (57691 / 2097152)) (nu := (11533 / 16777216)) (dY := (5730511 / 16777216)) (dF := (3035367 / 16777216)) (b := (4613703 / 8388608)) (x := (9470355 / 16777216)) (x1 := (4829879 / 16777216)) (x2 := (4721479 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1564.r2v]; norm_num) m b h

/-- **The tube of the chart `G1564`, its width depends on the balance.** -/
theorem G1564.coupled {X Y : Config} (d : Dones X) (m : Min X Y) (bal : InB T0 rBw Y)
    (test : 16 + tf G1564.A Y / 98304 + (625 / 6144) * balanceValue T0 Y < (35452662220587133 / 3377699720527872)) : Good X Y := by
  have low := balance_floor id0 m.unit
  by_cases b1 : balanceValue T0 Y ≤ (111424508358820 : ℝ) / 2 ^ 40
  · exact G1564_bal_1 d m b1 (by linarith only [test, low])
  have low := lt_of_not_ge b1
  by_cases b2 : balanceValue T0 Y ≤ (111430005916959 : ℝ) / 2 ^ 40
  · exact G1564_bal_2 d m b2 (by linarith only [test, low])
  have low := lt_of_not_ge b2
  by_cases b3 : balanceValue T0 Y ≤ (111435503475098 : ℝ) / 2 ^ 40
  · exact G1564_bal_3 d m b3 (by linarith only [test, low])
  have low := lt_of_not_ge b3
  by_cases b4 : balanceValue T0 Y ≤ (111441001033237 : ℝ) / 2 ^ 40
  · exact G1564_bal_4 d m b4 (by linarith only [test, low])
  have low := lt_of_not_ge b4
  by_cases b5 : balanceValue T0 Y ≤ (111446498591376 : ℝ) / 2 ^ 40
  · exact G1564_bal_5 d m b5 (by linarith only [test, low])
  have low := lt_of_not_ge b5
  by_cases b6 : balanceValue T0 Y ≤ (111451996149515 : ℝ) / 2 ^ 40
  · exact G1564_bal_6 d m b6 (by linarith only [test, low])
  have low := lt_of_not_ge b6
  by_cases b7 : balanceValue T0 Y ≤ (111457493707654 : ℝ) / 2 ^ 40
  · exact G1564_bal_7 d m b7 (by linarith only [test, low])
  have low := lt_of_not_ge b7
  by_cases b8 : balanceValue T0 Y ≤ (111462991265792 : ℝ) / 2 ^ 40
  · exact G1564_bal_8 d m b8 (by linarith only [test, low])
  have low := lt_of_not_ge b8
  by_cases b9 : balanceValue T0 Y ≤ (111468488823931 : ℝ) / 2 ^ 40
  · exact G1564_bal_9 d m b9 (by linarith only [test, low])
  have low := lt_of_not_ge b9
  by_cases b11 : balanceValue T0 Y ≤ (111479483940209 : ℝ) / 2 ^ 40
  · exact G1564_bal_11 d m b11 (by linarith only [test, low])
  have low := lt_of_not_ge b11
  by_cases b13 : balanceValue T0 Y ≤ (111490479056487 : ℝ) / 2 ^ 40
  · exact G1564_bal_13 d m b13 (by linarith only [test, low])
  have low := lt_of_not_ge b13
  by_cases b16 : balanceValue T0 Y ≤ (111506971730904 : ℝ) / 2 ^ 40
  · exact G1564_bal_16 d m b16 (by linarith only [test, low])
  have low := lt_of_not_ge b16
  by_cases b21 : balanceValue T0 Y ≤ (111534459521598 : ℝ) / 2 ^ 40
  · exact G1564_bal_21 d m b21 (by linarith only [test, low])
  have low := lt_of_not_ge b21
  exact G1564_bal_23 d m (le_trans bal (by norm_num [rBw])) (by linarith only [test, low])

end N19.Quartic
