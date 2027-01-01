import Certificates.Valley.Coupled

/-! # The tube of the chart `D11` with a width that depends on the balance

The range of the balance is divided into finitely many parts; in each part the theorem of a tube with a constant width is used. Written by the search programs. -/

noncomputable section
namespace N19.Quartic
open N19.Near N19.Slab CAP CAP.Quartic CAP.Quartic.V
set_option maxHeartbeats 0

theorem D11_bal_1 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111424508358820 Y) (h : tf D11.A Y < -(26138055819264 : ℝ) / 2 ^ 24) : Good X Y :=
  tube D11.ok.fr ((tubes d).d11) D11.tu id0 (ga := (1307199 / 8388608)) (nu := (64577 / 16777216)) (dY := (684927 / 8388608)) (dF := (2576663 / 16777216)) (b := (6560915 / 16777216)) (x := (7663963 / 16777216)) (x1 := (3406297 / 16777216)) (x2 := (3335221 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [D11.r2v]; norm_num) m b h

theorem D11_bal_2 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111430005916959 Y) (h : tf D11.A Y < -(26139501772800 : ℝ) / 2 ^ 24) : Good X Y :=
  tube D11.ok.fr ((tubes d).d11) D11.tu id0 (ga := (1307199 / 8388608)) (nu := (64577 / 16777216)) (dY := (1812147 / 16777216)) (dF := (1280977 / 8388608)) (b := (6988499 / 16777216)) (x := (4081717 / 8388608)) (x1 := (3637383 / 16777216)) (x2 := (1778305 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [D11.r2v]; norm_num) m b h

theorem D11_bal_3 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111435503475098 Y) (h : tf D11.A Y < -(26140725460992 : ℝ) / 2 ^ 24) : Good X Y :=
  tube D11.ok.fr ((tubes d).d11) D11.tu id0 (ga := (1307199 / 8388608)) (nu := (64577 / 16777216)) (dY := (1082965 / 8388608)) (dF := (1274753 / 8388608)) (b := (3664917 / 8388608)) (x := (2140539 / 4194304)) (x1 := (3822689 / 16777216)) (x2 := (3733717 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [D11.r2v]; norm_num) m b h

theorem D11_bal_4 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111441001033237 Y) (h : tf D11.A Y < -(26141823123456 : ℝ) / 2 ^ 24) : Good X Y :=
  tube D11.ok.fr ((tubes d).d11) D11.tu id0 (ga := (1307199 / 8388608)) (nu := (64577 / 16777216)) (dY := (617385 / 4194304)) (dF := (634585 / 4194304)) (b := (3811139 / 8388608)) (x := (8903767 / 16777216)) (x1 := (1991023 / 8388608)) (x2 := (3885725 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [D11.r2v]; norm_num) m b h

theorem D11_bal_5 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111446498591376 Y) (h : tf D11.A Y < -(26142836834304 : ℝ) / 2 ^ 24) : Good X Y :=
  tube D11.ok.fr ((tubes d).d11) D11.tu id0 (ga := (1307199 / 8388608)) (nu := (64577 / 16777216)) (dY := (684927 / 4194304)) (dF := (632007 / 4194304)) (b := (3941067 / 8388608)) (x := (9207311 / 16777216)) (x1 := (4124105 / 16777216)) (x2 := (4021003 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [D11.r2v]; norm_num) m b h

theorem D11_bal_6 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111451996149515 Y) (h : tf D11.A Y < -(26143789400064 : ℝ) / 2 ^ 24) : Good X Y :=
  tube D11.ok.fr ((tubes d).d11) D11.tu id0 (ga := (1307199 / 8388608)) (nu := (64577 / 16777216)) (dY := (373191 / 2097152)) (dF := (1259169 / 8388608)) (b := (1014783 / 2097152)) (x := (2370785 / 4194304)) (x1 := (1063393 / 4194304)) (x2 := (2072051 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [D11.r2v]; norm_num) m b h

theorem D11_bal_7 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111457493707654 Y) (h : tf D11.A Y < -(26144694878208 : ℝ) / 2 ^ 24) : Good X Y :=
  tube D11.ok.fr ((tubes d).d11) D11.tu id0 (ga := (1307199 / 8388608)) (nu := (64577 / 16777216)) (dY := (3212593 / 16777216)) (dF := (2509127 / 16777216)) (b := (4168059 / 8388608)) (x := (2434405 / 4194304)) (x1 := (2186669 / 8388608)) (x2 := (2128909 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [D11.r2v]; norm_num) m b h

theorem D11_bal_8 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111462991265792 Y) (h : tf D11.A Y < -(26145562607616 : ℝ) / 2 ^ 24) : Good X Y :=
  tube D11.ok.fr ((tubes d).d11) D11.tu id0 (ga := (1307199 / 8388608)) (nu := (64577 / 16777216)) (dY := (3424635 / 16777216)) (dF := (625075 / 4194304)) (b := (8539333 / 16777216)) (x := (9975001 / 16777216)) (x1 := (4485335 / 16777216)) (x2 := (4364021 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [D11.r2v]; norm_num) m b h

theorem D11_bal_10 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111473986382070 Y) (h : tf D11.A Y < -(26147209887744 : ℝ) / 2 ^ 24) : Good X Y :=
  tube D11.ok.fr ((tubes d).d11) D11.tu id0 (ga := (1307199 / 8388608)) (nu := (64577 / 16777216)) (dY := (3813513 / 16777216)) (dF := (2483543 / 16777216)) (b := (4455727 / 8388608)) (x := (2602421 / 4194304)) (x1 := (293195 / 1048576)) (x2 := (4558815 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [D11.r2v]; norm_num) m b h

theorem D11_bal_12 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111484981498348 Y) (h : tf D11.A Y < -(26148766433280 : ℝ) / 2 ^ 24) : Good X Y :=
  tube D11.ok.fr ((tubes d).d11) D11.tu id0 (ga := (1307199 / 8388608)) (nu := (64577 / 16777216)) (dY := (4166249 / 16777216)) (dF := (2467709 / 16777216)) (b := (2312089 / 4194304)) (x := (2700807 / 4194304)) (x1 := (4878213 / 16777216)) (x2 := (4735533 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [D11.r2v]; norm_num) m b h

theorem D11_bal_15 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111501474172765 Y) (h : tf D11.A Y < -(26150976208896 : ℝ) / 2 ^ 24) : Good X Y :=
  tube D11.ok.fr ((tubes d).d11) D11.tu id0 (ga := (1307199 / 8388608)) (nu := (64577 / 16777216)) (dY := (4645401 / 16777216)) (dF := (1222615 / 8388608)) (b := (9705029 / 16777216)) (x := (5668339 / 8388608)) (x1 := (5133017 / 16777216)) (x2 := (2487813 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [D11.r2v]; norm_num) m b h

theorem D11_bal_20 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111528961963459 Y) (h : tf D11.A Y < -(26154422157312 : ℝ) / 2 ^ 24) : Good X Y :=
  tube D11.ok.fr ((tubes d).d11) D11.tu id0 (ga := (1307199 / 8388608)) (nu := (64577 / 16777216)) (dY := (5349451 / 16777216)) (dF := (37659 / 262144)) (b := (10374025 / 16777216)) (x := (12118149 / 16777216)) (x1 := (2754401 / 8388608)) (x2 := (1332127 / 4194304))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [D11.r2v]; norm_num) m b h

theorem D11_bal_23 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111545454637876 Y) (h : tf D11.A Y < -(26156386271232 : ℝ) / 2 ^ 24) : Good X Y :=
  tube D11.ok.fr ((tubes d).d11) D11.tu id0 (ga := (1307199 / 8388608)) (nu := (64577 / 16777216)) (dY := (5730511 / 16777216)) (dF := (597549 / 4194304)) (b := (10735105 / 16777216)) (x := (12539935 / 16777216)) (x1 := (2856439 / 8388608)) (x2 := (2759775 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [D11.r2v]; norm_num) m b h

/-- **The tube of the chart `D11`, its width depends on the balance.** -/
theorem D11.coupled {X Y : Config} (d : Dones X) (m : Min X Y) (bal : InB T0 rBw Y)
    (test : 16 + tf D11.A Y / 98304 + (1625 / 12288) * balanceValue T0 Y < (91550830116733253 / 6755399441055744)) : Good X Y := by
  have low := balance_floor id0 m.unit
  by_cases b1 : balanceValue T0 Y ≤ (111424508358820 : ℝ) / 2 ^ 40
  · exact D11_bal_1 d m b1 (by linarith only [test, low])
  have low := lt_of_not_ge b1
  by_cases b2 : balanceValue T0 Y ≤ (111430005916959 : ℝ) / 2 ^ 40
  · exact D11_bal_2 d m b2 (by linarith only [test, low])
  have low := lt_of_not_ge b2
  by_cases b3 : balanceValue T0 Y ≤ (111435503475098 : ℝ) / 2 ^ 40
  · exact D11_bal_3 d m b3 (by linarith only [test, low])
  have low := lt_of_not_ge b3
  by_cases b4 : balanceValue T0 Y ≤ (111441001033237 : ℝ) / 2 ^ 40
  · exact D11_bal_4 d m b4 (by linarith only [test, low])
  have low := lt_of_not_ge b4
  by_cases b5 : balanceValue T0 Y ≤ (111446498591376 : ℝ) / 2 ^ 40
  · exact D11_bal_5 d m b5 (by linarith only [test, low])
  have low := lt_of_not_ge b5
  by_cases b6 : balanceValue T0 Y ≤ (111451996149515 : ℝ) / 2 ^ 40
  · exact D11_bal_6 d m b6 (by linarith only [test, low])
  have low := lt_of_not_ge b6
  by_cases b7 : balanceValue T0 Y ≤ (111457493707654 : ℝ) / 2 ^ 40
  · exact D11_bal_7 d m b7 (by linarith only [test, low])
  have low := lt_of_not_ge b7
  by_cases b8 : balanceValue T0 Y ≤ (111462991265792 : ℝ) / 2 ^ 40
  · exact D11_bal_8 d m b8 (by linarith only [test, low])
  have low := lt_of_not_ge b8
  by_cases b10 : balanceValue T0 Y ≤ (111473986382070 : ℝ) / 2 ^ 40
  · exact D11_bal_10 d m b10 (by linarith only [test, low])
  have low := lt_of_not_ge b10
  by_cases b12 : balanceValue T0 Y ≤ (111484981498348 : ℝ) / 2 ^ 40
  · exact D11_bal_12 d m b12 (by linarith only [test, low])
  have low := lt_of_not_ge b12
  by_cases b15 : balanceValue T0 Y ≤ (111501474172765 : ℝ) / 2 ^ 40
  · exact D11_bal_15 d m b15 (by linarith only [test, low])
  have low := lt_of_not_ge b15
  by_cases b20 : balanceValue T0 Y ≤ (111528961963459 : ℝ) / 2 ^ 40
  · exact D11_bal_20 d m b20 (by linarith only [test, low])
  have low := lt_of_not_ge b20
  exact D11_bal_23 d m (le_trans bal (by norm_num [rBw])) (by linarith only [test, low])

end N19.Quartic
