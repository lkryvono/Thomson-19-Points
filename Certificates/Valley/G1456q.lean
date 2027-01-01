import Certificates.Valley.Coupled
import Certificates.Valley.G1456c

/-! # The tube of the chart `G1456` with a width that depends on the balance

The range of the balance is divided into finitely many parts; in each part the theorem of a tube with a constant width is used. Written by the search programs. -/

noncomputable section
namespace N19.Quartic
open N19.Near N19.Slab CAP CAP.Quartic CAP.Quartic.V
set_option maxHeartbeats 0

theorem G1456_bal_1 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111424508358820 Y) (h : tf G1456.A Y < -(26107507949568 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1456.ok.fr (G1456.chX d) G1456.tu id0 (ga := (995215 / 8388608)) (nu := (49505 / 16777216)) (dY := (684927 / 8388608)) (dF := (721853 / 4194304)) (b := (390481 / 1048576)) (x := (7021501 / 16777216)) (x1 := (3232653 / 16777216)) (x2 := (3173017 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1456.r2v]; norm_num) m b h

theorem G1456_bal_2 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111430005916959 Y) (h : tf G1456.A Y < -(26108878012416 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1456.ok.fr (G1456.chX d) G1456.tu id0 (ga := (995215 / 8388608)) (nu := (49505 / 16777216)) (dY := (1812147 / 16777216)) (dF := (2873475 / 16777216)) (b := (1669013 / 4194304)) (x := (7502911 / 16777216)) (x1 := (108205 / 524288)) (x2 := (1697183 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1456.r2v]; norm_num) m b h

theorem G1456_bal_3 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111435503475098 Y) (h : tf G1456.A Y < -(26110040457216 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1456.ok.fr (G1456.chX d) G1456.tu id0 (ga := (995215 / 8388608)) (nu := (49505 / 16777216)) (dY := (1082965 / 8388608)) (dF := (1430825 / 8388608)) (b := (3509005 / 8388608)) (x := (3943611 / 8388608)) (x1 := (3646887 / 16777216)) (x2 := (223215 / 1048576))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1456.r2v]; norm_num) m b h

theorem G1456_bal_4 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111441001033237 Y) (h : tf G1456.A Y < -(26111085330432 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1456.ok.fr (G1456.chX d) G1456.tu id0 (ga := (995215 / 8388608)) (nu := (49505 / 16777216)) (dY := (617385 / 4194304)) (dF := (2851021 / 16777216)) (b := (7310991 / 16777216)) (x := (4108245 / 8388608)) (x1 := (59459 / 262144)) (x2 := (465427 / 2097152))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1456.r2v]; norm_num) m b h

theorem G1456_bal_5 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111446498591376 Y) (h : tf G1456.A Y < -(26112051757056 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1456.ok.fr (G1456.chX d) G1456.tu id0 (ga := (995215 / 8388608)) (nu := (49505 / 16777216)) (dY := (684927 / 4194304)) (dF := (1420595 / 8388608)) (b := (59151 / 131072)) (x := (8509071 / 16777216)) (x1 := (3946643 / 16777216)) (x2 := (3858665 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1456.r2v]; norm_num) m b h

theorem G1456_bal_6 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111451996149515 Y) (h : tf G1456.A Y < -(26112961167360 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1456.ok.fr (G1456.chX d) G1456.tu id0 (ga := (995215 / 8388608)) (nu := (49505 / 16777216)) (dY := (373191 / 2097152)) (dF := (2831939 / 16777216)) (b := (7807897 / 16777216)) (x := (2193735 / 4194304)) (x1 := (1018843 / 4194304)) (x2 := (1990867 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1456.r2v]; norm_num) m b h

theorem G1456_bal_7 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111457493707654 Y) (h : tf G1456.A Y < -(26113826635776 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1456.ok.fr (G1456.chX d) G1456.tu id0 (ga := (995215 / 8388608)) (nu := (49505 / 16777216)) (dY := (3212593 / 16777216)) (dF := (2823135 / 16777216)) (b := (4013079 / 8388608)) (x := (9020233 / 16777216)) (x1 := (4194443 / 16777216)) (x2 := (63991 / 262144))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1456.r2v]; norm_num) m b h

theorem G1456_bal_8 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111462991265792 Y) (h : tf G1456.A Y < -(26114656813056 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1456.ok.fr (G1456.chX d) G1456.tu id0 (ga := (995215 / 8388608)) (nu := (49505 / 16777216)) (dY := (3424635 / 16777216)) (dF := (1407345 / 8388608)) (b := (8229755 / 16777216)) (x := (9249047 / 16777216)) (x1 := (4305779 / 16777216)) (x2 := (4201599 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1456.r2v]; norm_num) m b h

theorem G1456_bal_9 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111468488823931 Y) (h : tf G1456.A Y < -(26115458088960 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1456.ok.fr (G1456.chX d) G1456.tu id0 (ga := (995215 / 8388608)) (nu := (49505 / 16777216)) (dY := (3624293 / 16777216)) (dF := (2806539 / 16777216)) (b := (4210631 / 8388608)) (x := (9464273 / 16777216)) (x1 := (275671 / 1048576)) (x2 := (4301581 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1456.r2v]; norm_num) m b h

theorem G1456_bal_11 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111479483940209 Y) (h : tf G1456.A Y < -(26116990746624 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1456.ok.fr (G1456.chX d) G1456.tu id0 (ga := (995215 / 8388608)) (nu := (49505 / 16777216)) (dY := (3993777 / 16777216)) (dF := (697737 / 4194304)) (b := (8775155 / 16777216)) (x := (9861997 / 16777216)) (x1 := (4605289 / 16777216)) (x2 := (140207 / 524288))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1456.r2v]; norm_num) m b h

theorem G1456_bal_14 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111495976614626 Y) (h : tf G1456.A Y < -(26119157071872 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1456.ok.fr (G1456.chX d) G1456.tu id0 (ga := (995215 / 8388608)) (nu := (49505 / 16777216)) (dY := (4491367 / 16777216)) (dF := (2768911 / 16777216)) (b := (2312677 / 4194304)) (x := (10396449 / 16777216)) (x1 := (2433977 / 8388608)) (x2 := (4735865 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1456.r2v]; norm_num) m b h

theorem G1456_bal_18 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111517966847181 Y) (h : tf G1456.A Y < -(26121869475840 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1456.ok.fr (G1456.chX d) G1456.tu id0 (ga := (995215 / 8388608)) (nu := (49505 / 16777216)) (dY := (5079555 / 16777216)) (dF := (2741319 / 16777216)) (b := (1226413 / 2097152)) (x := (5513239 / 8388608)) (x1 := (5179417 / 16777216)) (x2 := (2515275 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1456.r2v]; norm_num) m b h

theorem G1456_bal_23 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111545454637876 Y) (h : tf G1456.A Y < -(26125062979584 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G1456.ok.fr (G1456.chX d) G1456.tu id0 (ga := (995215 / 8388608)) (nu := (49505 / 16777216)) (dY := (5730511 / 16777216)) (dF := (2708833 / 16777216)) (b := (5214887 / 8388608)) (x := (2930387 / 4194304)) (x1 := (2762673 / 8388608)) (x2 := (5356767 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G1456.r2v]; norm_num) m b h

/-- **The tube of the chart `G1456`, its width depends on the balance.** -/
theorem G1456.coupled {X Y : Config} (d : Dones X) (m : Min X Y) (bal : InB T0 rBw Y)
    (test : 16 + tf G1456.A Y / 98304 + (6125 / 49152) * balanceValue T0 Y < (345812771566257353 / 27021597764222976)) : Good X Y := by
  have low := balance_floor id0 m.unit
  by_cases b1 : balanceValue T0 Y ≤ (111424508358820 : ℝ) / 2 ^ 40
  · exact G1456_bal_1 d m b1 (by linarith only [test, low])
  have low := lt_of_not_ge b1
  by_cases b2 : balanceValue T0 Y ≤ (111430005916959 : ℝ) / 2 ^ 40
  · exact G1456_bal_2 d m b2 (by linarith only [test, low])
  have low := lt_of_not_ge b2
  by_cases b3 : balanceValue T0 Y ≤ (111435503475098 : ℝ) / 2 ^ 40
  · exact G1456_bal_3 d m b3 (by linarith only [test, low])
  have low := lt_of_not_ge b3
  by_cases b4 : balanceValue T0 Y ≤ (111441001033237 : ℝ) / 2 ^ 40
  · exact G1456_bal_4 d m b4 (by linarith only [test, low])
  have low := lt_of_not_ge b4
  by_cases b5 : balanceValue T0 Y ≤ (111446498591376 : ℝ) / 2 ^ 40
  · exact G1456_bal_5 d m b5 (by linarith only [test, low])
  have low := lt_of_not_ge b5
  by_cases b6 : balanceValue T0 Y ≤ (111451996149515 : ℝ) / 2 ^ 40
  · exact G1456_bal_6 d m b6 (by linarith only [test, low])
  have low := lt_of_not_ge b6
  by_cases b7 : balanceValue T0 Y ≤ (111457493707654 : ℝ) / 2 ^ 40
  · exact G1456_bal_7 d m b7 (by linarith only [test, low])
  have low := lt_of_not_ge b7
  by_cases b8 : balanceValue T0 Y ≤ (111462991265792 : ℝ) / 2 ^ 40
  · exact G1456_bal_8 d m b8 (by linarith only [test, low])
  have low := lt_of_not_ge b8
  by_cases b9 : balanceValue T0 Y ≤ (111468488823931 : ℝ) / 2 ^ 40
  · exact G1456_bal_9 d m b9 (by linarith only [test, low])
  have low := lt_of_not_ge b9
  by_cases b11 : balanceValue T0 Y ≤ (111479483940209 : ℝ) / 2 ^ 40
  · exact G1456_bal_11 d m b11 (by linarith only [test, low])
  have low := lt_of_not_ge b11
  by_cases b14 : balanceValue T0 Y ≤ (111495976614626 : ℝ) / 2 ^ 40
  · exact G1456_bal_14 d m b14 (by linarith only [test, low])
  have low := lt_of_not_ge b14
  by_cases b18 : balanceValue T0 Y ≤ (111517966847181 : ℝ) / 2 ^ 40
  · exact G1456_bal_18 d m b18 (by linarith only [test, low])
  have low := lt_of_not_ge b18
  exact G1456_bal_23 d m (le_trans bal (by norm_num [rBw])) (by linarith only [test, low])

end N19.Quartic
