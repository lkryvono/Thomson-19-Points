import Certificates.Valley.Coupled
import Certificates.Valley.G1228c

/-! # The tube of the chart `G1228` with a width that depends on the balance

The range of the balance is divided into finitely many parts; in each part the theorem of a tube with a constant width is used. Written by the search programs. -/

noncomputable section
namespace N19.Quartic
open N19.Near N19.Slab CAP CAP.Quartic CAP.Quartic.V
set_option maxHeartbeats 0

theorem G1228_bal_1 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111424508358820 Y) (h : tf G1228.A Y < -(26105663078400 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1228.ok.fr (G1228.chX d) G1228.tu id0 (ga := (2563793 / 16777216)) (nu := (63337 / 16777216)) (dY := (684927 / 8388608)) (dF := (2906179 / 16777216)) (b := (3419913 / 8388608)) (x := (1991005 / 4194304)) (x1 := (1778189 / 8388608)) (x2 := (217471 / 1048576))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1228.r2v]; norm_num) m b h

theorem G1228_bal_2 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111430005916959 Y) (h : tf G1228.A Y < -(26107168997376 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1228.ok.fr (G1228.chX d) G1228.tu id0 (ga := (2563793 / 16777216)) (nu := (63337 / 16777216)) (dY := (1812147 / 16777216)) (dF := (722715 / 4194304)) (b := (454175 / 1048576)) (x := (2115293 / 4194304)) (x1 := (3787819 / 16777216)) (x2 := (231309 / 1048576))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1228.r2v]; norm_num) m b h

theorem G1228_bal_3 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111435503475098 Y) (h : tf G1228.A Y < -(26108440657920 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1228.ok.fr (G1228.chX d) G1228.tu id0 (ga := (2563793 / 16777216)) (nu := (63337 / 16777216)) (dY := (1082965 / 8388608)) (dF := (719481 / 4194304)) (b := (7607647 / 16777216)) (x := (1107255 / 2097152)) (x1 := (1986703 / 8388608)) (x2 := (3878067 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1228.r2v]; norm_num) m b h

theorem G1228_bal_4 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111441001033237 Y) (h : tf G1228.A Y < -(26109579509760 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1228.ok.fr (G1228.chX d) G1228.tu id0 (ga := (2563793 / 16777216)) (nu := (63337 / 16777216)) (dY := (617385 / 4194304)) (dF := (2866339 / 16777216)) (b := (987459 / 2097152)) (x := (4599031 / 8388608)) (x1 := (4133001 / 16777216)) (x2 := (4030089 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1228.r2v]; norm_num) m b h

theorem G1228_bal_5 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111446498591376 Y) (h : tf G1228.A Y < -(26110629888000 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1228.ok.fr (G1228.chX d) G1228.tu id0 (ga := (2563793 / 16777216)) (nu := (63337 / 16777216)) (dY := (684927 / 4194304)) (dF := (1427827 / 8388608)) (b := (8159155 / 16777216)) (x := (4750097 / 8388608)) (x1 := (4275271 / 16777216)) (x2 := (1041345 / 4194304))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1228.r2v]; norm_num) m b h

theorem G1228_bal_6 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111451996149515 Y) (h : tf G1228.A Y < -(26111615778816 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1228.ok.fr (G1228.chX d) G1228.tu id0 (ga := (2563793 / 16777216)) (nu := (63337 / 16777216)) (dY := (373191 / 2097152)) (dF := (2845625 / 16777216)) (b := (4197473 / 8388608)) (x := (2443685 / 4194304)) (x1 := (68827 / 262144)) (x2 := (4288491 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1228.r2v]; norm_num) m b h

theorem G1228_bal_7 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111457493707654 Y) (h : tf G1228.A Y < -(26112552026112 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1228.ok.fr (G1228.chX d) G1228.tu id0 (ga := (2563793 / 16777216)) (nu := (63337 / 16777216)) (dY := (3212593 / 16777216)) (dF := (2836101 / 16777216)) (b := (8612487 / 16777216)) (x := (2507009 / 4194304)) (x1 := (2262435 / 8388608)) (x2 := (4402219 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1228.r2v]; norm_num) m b h

theorem G1228_bal_8 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111462991265792 Y) (h : tf G1228.A Y < -(26113448558592 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1228.ok.fr (G1228.chX d) G1228.tu id0 (ga := (2563793 / 16777216)) (nu := (63337 / 16777216)) (dY := (3424635 / 16777216)) (dF := (2826981 / 16777216)) (b := (8815409 / 16777216)) (x := (5132155 / 8388608)) (x1 := (4637029 / 16777216)) (x2 := (281777 / 1048576))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1228.r2v]; norm_num) m b h

theorem G1228_bal_10 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111473986382070 Y) (h : tf G1228.A Y < -(26115148529664 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1228.ok.fr (G1228.chX d) G1228.tu id0 (ga := (2563793 / 16777216)) (nu := (63337 / 16777216)) (dY := (3813513 / 16777216)) (dF := (351211 / 2097152)) (b := (4593497 / 8388608)) (x := (10696969 / 16777216)) (x1 := (4843109 / 16777216)) (x2 := (4703247 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1228.r2v]; norm_num) m b h

theorem G1228_bal_12 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111484981498348 Y) (h : tf G1228.A Y < -(26116752949248 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1228.ok.fr (G1228.chX d) G1228.tu id0 (ga := (2563793 / 16777216)) (nu := (63337 / 16777216)) (dY := (4166249 / 16777216)) (dF := (2793367 / 16777216)) (b := (9523409 / 16777216)) (x := (11088677 / 16777216)) (x1 := (5030467 / 16777216)) (x2 := (304999 / 1048576))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1228.r2v]; norm_num) m b h

theorem G1228_bal_16 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111506971730904 Y) (h : tf G1228.A Y < -(26119757709312 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1228.ok.fr (G1228.chX d) G1228.tu id0 (ga := (2563793 / 16777216)) (nu := (63337 / 16777216)) (dY := (4794489 / 16777216)) (dF := (2762801 / 16777216)) (b := (10121083 / 16777216)) (x := (11784585 / 16777216)) (x1 := (5365175 / 16777216)) (x2 := (5194829 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1228.r2v]; norm_num) m b h

theorem G1228_bal_22 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111539957079737 Y) (h : tf G1228.A Y < -(26123920490496 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1228.ok.fr (G1228.chX d) G1228.tu id0 (ga := (2563793 / 16777216)) (nu := (63337 / 16777216)) (dY := (5606369 / 16777216)) (dF := (2720455 / 16777216)) (b := (10890617 / 16777216)) (x := (12680599 / 16777216)) (x1 := (2899825 / 8388608)) (x2 := (1400461 / 4194304))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1228.r2v]; norm_num) m b h

theorem G1228_bal_23 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111545454637876 Y) (h : tf G1228.A Y < -(26124584828928 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1228.ok.fr (G1228.chX d) G1228.tu id0 (ga := (2563793 / 16777216)) (nu := (63337 / 16777216)) (dY := (5730511 / 16777216)) (dF := (2713697 / 16777216)) (b := (11008001 / 16777216)) (x := (3204319 / 4194304)) (x1 := (5866275 / 16777216)) (x2 := (2832047 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1228.r2v]; norm_num) m b h

/-- **The tube of the chart `G1228`, its width depends on the balance.** -/
theorem G1228.coupled {X Y : Config} (d : Dones X) (m : Min X Y) (bal : InB T0 rBw Y)
    (test : 16 + tf G1228.A Y / 98304 + (1125 / 8192) * balanceValue T0 Y < (63443506294685921 / 4503599627370496)) : Good X Y := by
  have low := balance_floor id0 m.unit
  by_cases b1 : balanceValue T0 Y ≤ (111424508358820 : ℝ) / 2 ^ 40
  · exact G1228_bal_1 d m b1 (by linarith only [test, low])
  have low := lt_of_not_ge b1
  by_cases b2 : balanceValue T0 Y ≤ (111430005916959 : ℝ) / 2 ^ 40
  · exact G1228_bal_2 d m b2 (by linarith only [test, low])
  have low := lt_of_not_ge b2
  by_cases b3 : balanceValue T0 Y ≤ (111435503475098 : ℝ) / 2 ^ 40
  · exact G1228_bal_3 d m b3 (by linarith only [test, low])
  have low := lt_of_not_ge b3
  by_cases b4 : balanceValue T0 Y ≤ (111441001033237 : ℝ) / 2 ^ 40
  · exact G1228_bal_4 d m b4 (by linarith only [test, low])
  have low := lt_of_not_ge b4
  by_cases b5 : balanceValue T0 Y ≤ (111446498591376 : ℝ) / 2 ^ 40
  · exact G1228_bal_5 d m b5 (by linarith only [test, low])
  have low := lt_of_not_ge b5
  by_cases b6 : balanceValue T0 Y ≤ (111451996149515 : ℝ) / 2 ^ 40
  · exact G1228_bal_6 d m b6 (by linarith only [test, low])
  have low := lt_of_not_ge b6
  by_cases b7 : balanceValue T0 Y ≤ (111457493707654 : ℝ) / 2 ^ 40
  · exact G1228_bal_7 d m b7 (by linarith only [test, low])
  have low := lt_of_not_ge b7
  by_cases b8 : balanceValue T0 Y ≤ (111462991265792 : ℝ) / 2 ^ 40
  · exact G1228_bal_8 d m b8 (by linarith only [test, low])
  have low := lt_of_not_ge b8
  by_cases b10 : balanceValue T0 Y ≤ (111473986382070 : ℝ) / 2 ^ 40
  · exact G1228_bal_10 d m b10 (by linarith only [test, low])
  have low := lt_of_not_ge b10
  by_cases b12 : balanceValue T0 Y ≤ (111484981498348 : ℝ) / 2 ^ 40
  · exact G1228_bal_12 d m b12 (by linarith only [test, low])
  have low := lt_of_not_ge b12
  by_cases b16 : balanceValue T0 Y ≤ (111506971730904 : ℝ) / 2 ^ 40
  · exact G1228_bal_16 d m b16 (by linarith only [test, low])
  have low := lt_of_not_ge b16
  by_cases b22 : balanceValue T0 Y ≤ (111539957079737 : ℝ) / 2 ^ 40
  · exact G1228_bal_22 d m b22 (by linarith only [test, low])
  have low := lt_of_not_ge b22
  exact G1228_bal_23 d m (le_trans bal (by norm_num [rBw])) (by linarith only [test, low])

end N19.Quartic
