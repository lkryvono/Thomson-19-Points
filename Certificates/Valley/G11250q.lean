import Certificates.Valley.Coupled
import Certificates.Valley.G11250c

/-! # The tube of the chart `G11250` with a width that depends on the balance

The range of the balance is divided into finitely many parts; in each part the theorem of a tube with a constant width is used. Written by the search programs. -/

noncomputable section
namespace N19.Quartic
open N19.Near N19.Slab CAP CAP.Quartic CAP.Quartic.V
set_option maxHeartbeats 0

theorem G11250_bal_1 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111424508358820 Y) (h : tf G11250.A Y < -(26098764595200 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11250.ok.fr (G11250.chX d) G11250.tu id0 (ga := (2064571 / 16777216)) (nu := (3213 / 1048576)) (dY := (684927 / 8388608)) (dF := (1488177 / 8388608)) (b := (6410779 / 16777216)) (x := (3619533 / 8388608)) (x1 := (3320703 / 16777216)) (x2 := (814319 / 4194304))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11250.r2v]; norm_num) m b h

theorem G11250_bal_2 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111430005916959 Y) (h : tf G11250.A Y < -(26100170932224 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11250.ok.fr (G11250.chX d) G11250.tu id0 (ga := (2064571 / 16777216)) (nu := (3213 / 1048576)) (dY := (1812147 / 16777216)) (dF := (23141 / 131072)) (b := (3419383 / 8388608)) (x := (3861175 / 8388608)) (x1 := (3550923 / 16777216)) (x2 := (3478637 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11250.r2v]; norm_num) m b h

theorem G11250_bal_3 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111435503475098 Y) (h : tf G11250.A Y < -(26101362376704 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11250.ok.fr (G11250.chX d) G11250.tu id0 (ga := (2064571 / 16777216)) (nu := (3213 / 1048576)) (dY := (1082965 / 8388608)) (dF := (368741 / 2097152)) (b := (7180429 / 16777216)) (x := (8108157 / 16777216)) (x1 := (3735505 / 16777216)) (x2 := (1827861 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11250.r2v]; norm_num) m b h

theorem G11250_bal_4 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111441001033237 Y) (h : tf G11250.A Y < -(26102432219136 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11250.ok.fr (G11250.chX d) G11250.tu id0 (ga := (2064571 / 16777216)) (nu := (3213 / 1048576)) (dY := (617385 / 4194304)) (dF := (2939045 / 16777216)) (b := (1868289 / 4194304)) (x := (8438705 / 16777216)) (x1 := (3894217 / 16777216)) (x2 := (951927 / 4194304))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11250.r2v]; norm_num) m b h

theorem G11250_bal_5 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111446498591376 Y) (h : tf G11250.A Y < -(26103420960768 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11250.ok.fr (G11250.chX d) G11250.tu id0 (ga := (2064571 / 16777216)) (nu := (3213 / 1048576)) (dY := (684927 / 4194304)) (dF := (2928987 / 16777216)) (b := (3866633 / 8388608)) (x := (4366211 / 8388608)) (x1 := (1008921 / 4194304)) (x2 := (3942965 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11250.r2v]; norm_num) m b h

theorem G11250_bal_6 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111451996149515 Y) (h : tf G11250.A Y < -(26104350621696 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11250.ok.fr (G11250.chX d) G11250.tu id0 (ga := (2064571 / 16777216)) (nu := (3213 / 1048576)) (dY := (373191 / 2097152)) (dF := (1459765 / 8388608)) (b := (7969629 / 16777216)) (x := (8999323 / 16777216)) (x1 := (2082299 / 8388608)) (x2 := (1016511 / 4194304))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11250.r2v]; norm_num) m b h

theorem G11250_bal_7 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111457493707654 Y) (h : tf G11250.A Y < -(26105234767872 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11250.ok.fr (G11250.chX d) G11250.tu id0 (ga := (2064571 / 16777216)) (nu := (3213 / 1048576)) (dY := (3212593 / 16777216)) (dF := (363817 / 2097152)) (b := (2046925 / 4194304)) (x := (4622785 / 8388608)) (x1 := (4283841 / 16777216)) (x2 := (2089871 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11250.r2v]; norm_num) m b h

theorem G11250_bal_8 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111462991265792 Y) (h : tf G11250.A Y < -(26106082541568 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11250.ok.fr (G11250.chX d) G11250.tu id0 (ga := (2064571 / 16777216)) (nu := (3213 / 1048576)) (dY := (3424635 / 16777216)) (dF := (362739 / 2097152)) (b := (4195559 / 8388608)) (x := (4737635 / 8388608)) (x1 := (2197669 / 8388608)) (x2 := (4285925 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11250.r2v]; norm_num) m b h

theorem G11250_bal_10 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111473986382070 Y) (h : tf G11250.A Y < -(26107692859392 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11250.ok.fr (G11250.chX d) G11250.tu id0 (ga := (2064571 / 16777216)) (nu := (3213 / 1048576)) (dY := (3813513 / 16777216)) (dF := (2885531 / 16777216)) (b := (8763615 / 16777216)) (x := (4947947 / 8388608)) (x1 := (4600179 / 16777216)) (x2 := (2240341 / 8388608))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11250.r2v]; norm_num) m b h

theorem G11250_bal_12 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111484981498348 Y) (h : tf G11250.A Y < -(26109215490048 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11250.ok.fr (G11250.chX d) G11250.tu id0 (ga := (2064571 / 16777216)) (nu := (3213 / 1048576)) (dY := (4166249 / 16777216)) (dF := (1435021 / 8388608)) (b := (4550431 / 8388608)) (x := (5138357 / 8388608)) (x1 := (4786385 / 16777216)) (x2 := (4657365 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11250.r2v]; norm_num) m b h

theorem G11250_bal_15 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111501474172765 Y) (h : tf G11250.A Y < -(26111378571264 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11250.ok.fr (G11250.chX d) G11250.tu id0 (ga := (2064571 / 16777216)) (nu := (3213 / 1048576)) (dY := (4645401 / 16777216)) (dF := (1424019 / 8388608)) (b := (4779005 / 8388608)) (x := (10792927 / 16777216)) (x1 := (5039939 / 16777216)) (x2 := (4897407 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11250.r2v]; norm_num) m b h

theorem G11250_bal_20 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111528961963459 Y) (h : tf G11250.A Y < -(26114755018752 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11250.ok.fr (G11250.chX d) G11250.tu id0 (ga := (2064571 / 16777216)) (nu := (3213 / 1048576)) (dY := (5349451 / 16777216)) (dF := (2813691 / 16777216)) (b := (10227713 / 16777216)) (x := (11549157 / 16777216)) (x1 := (5413785 / 16777216)) (x2 := (5250203 / 16777216))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11250.r2v]; norm_num) m b h

theorem G11250_bal_23 {X Y : Config} (d : Dones X) (m : Min X Y)
    (b : InB T0 111545454637876 Y) (h : tf G11250.A Y < -(26116680794112 : ℝ) / 2 ^ 24) : Good X Y :=
  tube G11250.ok.fr (G11250.chX d) G11250.tu id0 (ga := (2064571 / 16777216)) (nu := (3213 / 1048576)) (dY := (5730511 / 16777216)) (dF := (2794101 / 16777216)) (b := (10589183 / 16777216)) (x := (5978665 / 8388608)) (x1 := (2808381 / 8388608)) (x2 := (1360299 / 4194304))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [G11250.r2v]; norm_num) m b h

/-- **The tube of the chart `G11250`, its width depends on the balance.** -/
theorem G11250.coupled {X Y : Config} (d : Dones X) (m : Min X Y) (bal : InB T0 rBw Y)
    (test : 16 + tf G11250.A Y / 98304 + (2125 / 16384) * balanceValue T0 Y < (119961327358706089 / 9007199254740992)) : Good X Y := by
  have low := balance_floor id0 m.unit
  by_cases b1 : balanceValue T0 Y ≤ (111424508358820 : ℝ) / 2 ^ 40
  · exact G11250_bal_1 d m b1 (by linarith only [test, low])
  have low := lt_of_not_ge b1
  by_cases b2 : balanceValue T0 Y ≤ (111430005916959 : ℝ) / 2 ^ 40
  · exact G11250_bal_2 d m b2 (by linarith only [test, low])
  have low := lt_of_not_ge b2
  by_cases b3 : balanceValue T0 Y ≤ (111435503475098 : ℝ) / 2 ^ 40
  · exact G11250_bal_3 d m b3 (by linarith only [test, low])
  have low := lt_of_not_ge b3
  by_cases b4 : balanceValue T0 Y ≤ (111441001033237 : ℝ) / 2 ^ 40
  · exact G11250_bal_4 d m b4 (by linarith only [test, low])
  have low := lt_of_not_ge b4
  by_cases b5 : balanceValue T0 Y ≤ (111446498591376 : ℝ) / 2 ^ 40
  · exact G11250_bal_5 d m b5 (by linarith only [test, low])
  have low := lt_of_not_ge b5
  by_cases b6 : balanceValue T0 Y ≤ (111451996149515 : ℝ) / 2 ^ 40
  · exact G11250_bal_6 d m b6 (by linarith only [test, low])
  have low := lt_of_not_ge b6
  by_cases b7 : balanceValue T0 Y ≤ (111457493707654 : ℝ) / 2 ^ 40
  · exact G11250_bal_7 d m b7 (by linarith only [test, low])
  have low := lt_of_not_ge b7
  by_cases b8 : balanceValue T0 Y ≤ (111462991265792 : ℝ) / 2 ^ 40
  · exact G11250_bal_8 d m b8 (by linarith only [test, low])
  have low := lt_of_not_ge b8
  by_cases b10 : balanceValue T0 Y ≤ (111473986382070 : ℝ) / 2 ^ 40
  · exact G11250_bal_10 d m b10 (by linarith only [test, low])
  have low := lt_of_not_ge b10
  by_cases b12 : balanceValue T0 Y ≤ (111484981498348 : ℝ) / 2 ^ 40
  · exact G11250_bal_12 d m b12 (by linarith only [test, low])
  have low := lt_of_not_ge b12
  by_cases b15 : balanceValue T0 Y ≤ (111501474172765 : ℝ) / 2 ^ 40
  · exact G11250_bal_15 d m b15 (by linarith only [test, low])
  have low := lt_of_not_ge b15
  by_cases b20 : balanceValue T0 Y ≤ (111528961963459 : ℝ) / 2 ^ 40
  · exact G11250_bal_20 d m b20 (by linarith only [test, low])
  have low := lt_of_not_ge b20
  exact G11250_bal_23 d m (le_trans bal (by norm_num [rBw])) (by linarith only [test, low])

end N19.Quartic
