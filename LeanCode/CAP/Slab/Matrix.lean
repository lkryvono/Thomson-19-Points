module

public import CAP.Slab.Form

/-! # The final matrix of a slab at a vector is the function `QF` -/

@[expose] public section

namespace CAP.Slab.K
open Finset CAP

variable (D : Dat) (d : ℕ → ℕ → ℝ)

/-- a symmetrization -/
theorem sum_sym (n : ℕ) (f : ℕ → ℕ → ℝ) : ∑ i ∈ range n, ∑ j ∈ range n, f j i = ∑ i ∈ range n, ∑ j ∈ range n, f i j := sum_comm
theorem ite_sym (n : ℕ) (f : ℕ → ℕ → ℝ) : ∑ i ∈ range n, ∑ j ∈ range n, (if i = j then 0 else f j i) = ∑ i ∈ range n, ∑ j ∈ range n, (if i = j then 0 else f i j) := by
  rw [← sum_sym]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by by_cases h : i = j <;> simp [h, eq_comm]

/-- the pairs -/
theorem pairs_eq (he : ∀ i < D.n, (en D i : ℝ) = 2 ^ 40 * ep (cR D) i) :
    2 ^ 169 * ∑ i ∈ range D.n, ∑ j ∈ range D.n, (if i = j then 0 else pf (cR D) (uR D) (v3R D) (v5R D) (v8R D) d i j) =
      ∑ i ∈ range D.n, ∑ j ∈ range D.n, (if i = j then 0 else Sp D d i j) + ∑ i ∈ range D.n, ∑ j ∈ range D.n, (if i = j then 0 else Op D d i j) +
        2 * ∑ i ∈ range D.n, ∑ j ∈ range D.n, (if i = j then 0 else Lp D d i j) + ∑ i ∈ range D.n, ∑ j ∈ range D.n, (if i = j then 0 else Kp D i j) := by
  have a : 2 ^ 169 * ∑ i ∈ range D.n, ∑ j ∈ range D.n, (if i = j then 0 else pf (cR D) (uR D) (v3R D) (v5R D) (v8R D) d i j) =
      ∑ i ∈ range D.n, ∑ j ∈ range D.n, ((if i = j then 0 else Sp D d i j) / 2 + (if i = j then 0 else Sp D d j i) / 2 + (if i = j then 0 else Op D d i j) / 2 + (if i = j then 0 else Op D d j i) / 2 +
        (if i = j then 0 else Lp D d i j) + (if i = j then 0 else Lp D d j i) + (if i = j then 0 else Kp D i j)) := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    by_cases h : i = j
    · simp [h]
    · simp only [if_neg h]
      rw [pf_eq D d (he i (mem_range.mp hi)) (he j (mem_range.mp hj))]; ring
  rw [a]
  simp only [sum_add_distrib, ← sum_div]
  rw [ite_sym D.n (Sp D d), ite_sym D.n (Op D d), ite_sym D.n (Lp D d)]
  ring

/-- the mixed forms -/
theorem mixed_eq (dn : ∀ a, d D.n a = 0) (lam : ℝ) :
    ∑ i ∈ range (D.n + 1), ∑ j ∈ range (D.n + 1), yp (fm (cR D) (aR D) (bR D)) (eR D) (fun i a => 2 * d i a - lam * eR D i a) i j ^ 2 * 2 ^ 124 =
      8 * ∑ i ∈ range D.n, ∑ k ∈ range (D.n + 1), Gp D d i k ^ 2 + 8 * ∑ i ∈ range D.n, ∑ j ∈ range D.n, (if i = j then 0 else Gp D d i j * Gp D d j i) -
        8 * lam * ∑ i ∈ range D.n, ∑ k ∈ range (D.n + 1), Gp D d i k * eb D i k + lam ^ 2 * ∑ i ∈ range (D.n + 1), ∑ j ∈ range (D.n + 1), (eb D i j : ℝ) ^ 2 := by
  have G0 : ∀ k, Gp D d D.n k = 0 := fun k => by unfold Gp; simp [dn]
  have Gd : ∀ i, Gp D d i i = 0 := fun i => by
    have : ∀ a, bb D i i a = 0 := fun a => by have := bb_neg D i i a; omega
    unfold Gp; simp [this]
  have a : ∀ i j, yp (fm (cR D) (aR D) (bR D)) (eR D) (fun i a => 2 * d i a - lam * eR D i a) i j ^ 2 * 2 ^ 124 =
      4 * Gp D d i j ^ 2 + 4 * Gp D d j i ^ 2 + 8 * (Gp D d i j * Gp D d j i) - 4 * lam * (Gp D d i j * eb D i j) - 4 * lam * (Gp D d j i * eb D j i) + lam ^ 2 * (eb D i j : ℝ) ^ 2 := fun i j => by
    rw [yp_eq, eb_comm D i j]; ring
  simp only [a, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [sum_sym (D.n + 1) fun i j => Gp D d i j ^ 2, sum_sym (D.n + 1) fun i j => Gp D d i j * (eb D i j : ℝ)]
  have e1 : ∑ i ∈ range (D.n + 1), ∑ j ∈ range (D.n + 1), Gp D d i j ^ 2 = ∑ i ∈ range D.n, ∑ k ∈ range (D.n + 1), Gp D d i k ^ 2 := by
    rw [sum_range_succ]; simp [G0]
  have e2 : ∑ i ∈ range (D.n + 1), ∑ j ∈ range (D.n + 1), Gp D d i j * (eb D i j : ℝ) = ∑ i ∈ range D.n, ∑ k ∈ range (D.n + 1), Gp D d i k * eb D i k := by
    rw [sum_range_succ]; simp [G0]
  have e3 : ∑ i ∈ range (D.n + 1), ∑ j ∈ range (D.n + 1), Gp D d i j * Gp D d j i = ∑ i ∈ range D.n, ∑ j ∈ range D.n, (if i = j then 0 else Gp D d i j * Gp D d j i) := by
    rw [sum_range_succ]
    simp only [G0, zero_mul, sum_const_zero, add_zero]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_range_succ, G0, mul_zero, add_zero]
    exact sum_congr rfl fun j _ => by by_cases h : i = j <;> simp [h, Gd]
  rw [e1, e2, e3]; ring

/-- the matrix of the lifting lemma -/
theorem qf_split (lam : ℝ) : qf D.n (kR D) (fun i a => d i a - lam * eR D i a) =
    qf D.n (kR D) d - 2 * lam * ∑ i ∈ range D.n, ∑ a ∈ range 3, (ke D i a : ℝ) * d i a + lam ^ 2 * ∑ i ∈ range D.n, ∑ a ∈ range 3, eR D i a * ke D i a := by
  have a : ∑ i ∈ range D.n, ∑ a ∈ range 3, ∑ j ∈ range D.n, ∑ b ∈ range 3, kR D i a j b * d i a * eR D j b = ∑ i ∈ range D.n, ∑ a ∈ range 3, (ke D i a : ℝ) * d i a := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun a _ => ?_
    rw [ke_eq, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun b _ => by ring
  have b : ∑ i ∈ range D.n, ∑ a ∈ range 3, ∑ j ∈ range D.n, ∑ b ∈ range 3, kR D i a j b * eR D i a * d j b = ∑ i ∈ range D.n, ∑ a ∈ range 3, (ke D i a : ℝ) * d i a := by
    rw [← a, swap4, swap4, sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by unfold kR; rw [mK_comm]; ring
  have c : ∑ i ∈ range D.n, ∑ a ∈ range 3, ∑ j ∈ range D.n, ∑ b ∈ range 3, kR D i a j b * eR D i a * eR D j b = ∑ i ∈ range D.n, ∑ a ∈ range 3, eR D i a * ke D i a := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun a _ => ?_
    rw [ke_eq, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun b _ => by ring
  rw [← c]
  have e : qf D.n (kR D) (fun i a => d i a - lam * eR D i a) = ∑ i ∈ range D.n, ∑ a ∈ range 3, ∑ j ∈ range D.n, ∑ b ∈ range 3, (kR D i a j b * d i a * d j b -
      lam * (kR D i a j b * d i a * eR D j b) - lam * (kR D i a j b * eR D i a * d j b) + lam ^ 2 * (kR D i a j b * eR D i a * eR D j b)) := by
    unfold qf
    exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => sum_congr rfl fun j _ => sum_congr rfl fun b _ => by ring
  rw [e]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [a, b]
  unfold qf; ring

theorem ga_eq (p q : ℕ) (h : p < 3 ∧ q < 3 ∧ p ≠ q) : ga D.n (cR D) d p q * 2 ^ 20 = dt D.n (fun i a => (gg D p q i a : ℝ)) d := by
  unfold ga dt
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have e : ∀ a, (gg D p q i a : ℝ) = (if a = q then (cc D i p : ℝ) else 0) - (if a = p then (cc D i q : ℝ) else 0) := fun a => by rw [gg_eq]; push_cast; rfl
  simp only [e, sub_mul, sum_sub_distrib, ite_mul, zero_mul]
  rw [sum_ite_eq', sum_ite_eq', if_pos (mem_range.mpr h.2.1), if_pos (mem_range.mpr h.1)]
  unfold cR; ring

/-- the part of the matrix with products of two vectors -/
theorem cm_sum : ∑ i ∈ range D.n, ∑ j ∈ range D.n, ∑ a ∈ range 3, ∑ b ∈ range 3, (cm D i a j b : ℝ) * d i a * d j b =
    D.PN * dt D.n (lR D) d ^ 2 - D.TH * 2 ^ 53 * qf D.n (kR D) d + D.OM * 2 ^ 169 * (ga D.n (cR D) d 0 1 ^ 2 + ga D.n (cR D) d 1 2 ^ 2 + ga D.n (cR D) d 2 0 ^ 2) := by
  have g := fun p q h => congrArg (fun x => x ^ 2 * 2 ^ 129) (ga_eq D d p q h)
  have g01 := g 0 1 (by norm_num)
  have g12 := g 1 2 (by norm_num)
  have g20 := g 2 0 (by norm_num)
  have p := prod4 D.n
  have k : qf D.n (kR D) d = ∑ i ∈ range D.n, ∑ j ∈ range D.n, ∑ a ∈ range 3, ∑ b ∈ range 3, kR D i a j b * d i a * d j b := swap4 _ _
  have e : ∑ i ∈ range D.n, ∑ j ∈ range D.n, ∑ a ∈ range 3, ∑ b ∈ range 3, (cm D i a j b : ℝ) * d i a * d j b =
      ∑ i ∈ range D.n, ∑ j ∈ range D.n, ∑ a ∈ range 3, ∑ b ∈ range 3, (D.PN * (lR D i a * lR D j b * d i a * d j b) - D.TH * 2 ^ 53 * (kR D i a j b * d i a * d j b) +
        D.OM * 2 ^ 129 * ((gg D 0 1 i a : ℝ) * gg D 0 1 j b * d i a * d j b) + D.OM * 2 ^ 129 * ((gg D 1 2 i a : ℝ) * gg D 1 2 j b * d i a * d j b) +
        D.OM * 2 ^ 129 * ((gg D 2 0 i a : ℝ) * gg D 2 0 j b * d i a * d j b)) :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
      rw [cm_eq]; push_cast; unfold lR kR; ring
  rw [e]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [p, ← k, p (fun i a => (gg D 0 1 i a : ℝ)) (fun i a => (gg D 0 1 i a : ℝ)), p (fun i a => (gg D 1 2 i a : ℝ)) (fun i a => (gg D 1 2 i a : ℝ)),
    p (fun i a => (gg D 2 0 i a : ℝ)) (fun i a => (gg D 2 0 i a : ℝ))]
  linear_combination -(D.OM : ℝ) * g01 - D.OM * g12 - D.OM * g20

/-- **The final matrix is the matrix of the quadratic function**, times `2^169`. -/
theorem form_eq (he : ∀ i < D.n, (en D i : ℝ) = 2 ^ 40 * ep (cR D) i) (dn : ∀ a, d D.n a = 0) (lam : ℝ) :
    2 ^ 169 * QF D.n (cR D) (uR D) (v3R D) (v5R D) (v8R D) (aR D) (bR D) (D.MU / 2 ^ 10) D.OM (kR D) (eR D) (lR D) (D.TH / 2 ^ 116) (D.CB / 2 ^ 45) (D.PN / 2 ^ 169) (kdR D)
        (D.KC / 2 ^ 50) (D.T0 / 2 ^ 89) (D.LM / 2 ^ 40) (D.ET / 2 ^ 60) d lam =
      ∑ i ∈ range D.n, ∑ j ∈ range D.n, ∑ a ∈ range 3, ∑ b ∈ range 3, (mdd D i a j b : ℝ) * d i a * d j b + 2 * lam * ∑ i ∈ range D.n, ∑ a ∈ range 3, (mdl D i a : ℝ) * d i a +
        2 * ∑ i ∈ range D.n, ∑ a ∈ range 3, (mdc D i a : ℝ) * d i a + lam ^ 2 * mll D + mcc D := by
  -- the blocks
  have B : ∑ i ∈ range D.n, ∑ j ∈ range D.n, ∑ a ∈ range 3, ∑ b ∈ range 3, (mdd D i a j b : ℝ) * d i a * d j b =
      (D.PN * dt D.n (lR D) d ^ 2 - D.TH * 2 ^ 53 * qf D.n (kR D) d + D.OM * 2 ^ 169 * (ga D.n (cR D) d 0 1 ^ 2 + ga D.n (cR D) d 1 2 ^ 2 + ga D.n (cR D) d 2 0 ^ 2)) +
        (∑ i ∈ range D.n, ∑ j ∈ range D.n, (if i = j then 0 else Sp D d i j) - 8 * D.CB * ∑ i ∈ range D.n, ∑ k ∈ range (D.n + 1), Gp D d i k ^ 2 +
          D.MU * 2 ^ 124 * ∑ i ∈ range D.n, Mp D d i ^ 2 + dgR D * dt D.n d d + ∑ i ∈ range D.n, ∑ j ∈ range D.n, (if i = j then 0 else Op D d i j) -
          8 * D.CB * ∑ i ∈ range D.n, ∑ j ∈ range D.n, (if i = j then 0 else Gp D d i j * Gp D d j i)) := by
    rw [← cm_sum]
    simp only [mdd_block, sum_add_distrib]
    congr 1
    have h : ∀ i ∈ range D.n, ∑ j ∈ range D.n, (if i = j then Dp D d i else Op D d i j - 8 * D.CB * (Gp D d i j * Gp D d j i)) =
        Dp D d i + ∑ j ∈ range D.n, (if i = j then 0 else Op D d i j) - 8 * D.CB * ∑ j ∈ range D.n, (if i = j then 0 else Gp D d i j * Gp D d j i) := fun i hi => by
      have e : ∀ j, (if i = j then Dp D d i else Op D d i j - 8 * D.CB * (Gp D d i j * Gp D d j i)) = (if i = j then Dp D d i else 0) + (if i = j then 0 else Op D d i j) -
          8 * D.CB * (if i = j then 0 else Gp D d i j * Gp D d j i) := fun j => by split <;> ring
      simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum]
      rw [sum_ite_eq, if_pos hi]
    rw [sum_congr rfl h]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
    unfold Dp dt
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sq]
  -- the column of the soft coordinate
  have L : ∑ i ∈ range D.n, ∑ a ∈ range 3, (mdl D i a : ℝ) * d i a = D.TH * 2 ^ 53 * ∑ i ∈ range D.n, ∑ a ∈ range 3, (ke D i a : ℝ) * d i a - D.PN * (dt D.n (lR D) (eR D) * dt D.n (lR D) d) +
      4 * D.CB * ∑ i ∈ range D.n, ∑ k ∈ range (D.n + 1), Gp D d i k * eb D i k := by
    have e : ∀ i a, (mdl D i a : ℝ) = D.TH * 2 ^ 53 * ke D i a - D.PN * (dt D.n (lR D) (eR D) * lR D i a) + 4 * D.CB * ∑ k ∈ range (D.n + 1), (eb D i k : ℝ) * bb D i k a := fun i a => by
      unfold mdl
      simp only [ia_eq, is_eq, im_eq, of_eq, sh_eq, si_eq]
      rw [← le_eq, show Nat.succ D.n = D.n + 1 from rfl, nmul]
      push_cast; unfold lR; ring
    have g : ∑ i ∈ range D.n, ∑ a ∈ range 3, (∑ k ∈ range (D.n + 1), (eb D i k : ℝ) * bb D i k a) * d i a = ∑ i ∈ range D.n, ∑ k ∈ range (D.n + 1), Gp D d i k * eb D i k := by
      refine sum_congr rfl fun i _ => ?_
      simp only [sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      unfold Gp
      rw [sum_mul]
      exact sum_congr rfl fun a _ => by ring
    rw [← g]
    obtain ⟨w, hw⟩ : ∃ w : ℕ → ℕ → ℝ, ∀ i a, ∑ k ∈ range (D.n + 1), (eb D i k : ℝ) * bb D i k a = w i a := ⟨_, fun _ _ => rfl⟩
    simp only [e, hw, sub_mul, add_mul, sum_add_distrib, sum_sub_distrib]
    unfold dt
    simp only [mul_sum, mul_assoc]
  -- the column of the constant
  have C : ∑ i ∈ range D.n, ∑ a ∈ range 3, (mdc D i a : ℝ) * d i a = ∑ i ∈ range D.n, ∑ j ∈ range D.n, (if i = j then 0 else Lp D d i j) := by
    refine sum_congr rfl fun i _ => ?_
    have e : ∀ a, (mdc D i a : ℝ) = ∑ k ∈ range D.n, (if i = k then 0 else (uu D i k : ℝ) * 2 ^ 107 * cc D i a - (v8 D i k : ℝ) * 2 ^ 89 * xx D i k a) := fun a => by
      unfold mdc
      simp only [is_eq, im_eq, of_eq, sh_eq, si_eq, cond_beq]
      push_cast
      exact sum_congr rfl fun k _ => by split <;> push_cast <;> norm_num
    simp only [e, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    split
    · simp
    · rfl
  have E : (mll D : ℝ) = D.PN * dt D.n (lR D) (eR D) ^ 2 - D.TH * 2 ^ 53 * ∑ i ∈ range D.n, ∑ a ∈ range 3, eR D i a * ke D i a + D.T0 * 2 ^ 80 -
      D.CB * ∑ i ∈ range (D.n + 1), ∑ j ∈ range (D.n + 1), (eb D i j : ℝ) ^ 2 := by
    unfold mll
    simp only [ia_eq, is_eq, im_eq, of_eq, sh_eq, si_eq, s3_eq]
    rw [← le_eq, show Nat.succ D.n = D.n + 1 from rfl]
    push_cast
    simp only [sq]
    unfold eR; ring
  have K : (mcc D : ℝ) = ∑ i ∈ range D.n, ∑ j ∈ range D.n, (if i = j then 0 else Kp D i j) + 2 ^ 119 * D.KC - D.T0 * D.LM ^ 2 - 24 * D.ET * 2 ^ 109 - D.n ^ 2 * 2 ^ 133 - D.n * 2 ^ 135 := by
    have a : ((sn D.n fun i => sn D.n fun k => cond (Nat.beq i k) 0 (Nat.mul (Nat.mul 12 (uu D i k)) (Nat.pow 2 125)) : ℕ) : ℝ) -
        ((sn D.n fun i => sn D.n fun k => cond (Nat.beq i k) 0 (sh (Nat.mul (Nat.mul 3 (Nat.add (en D i) (en D k))) (uu D i k)) 85) : ℕ) : ℝ) =
        ∑ i ∈ range D.n, ∑ j ∈ range D.n, (if i = j then 0 else Kp D i j) := by
      simp only [sn_eq, cond_beq, sh_eq, nmul, nadd]
      push_cast
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      split
      · simp
      · unfold Kp; push_cast; norm_num
    rw [← a]
    unfold mcc
    simp only [ia_eq, is_eq, im_eq, of_eq, sh_eq, nmul, nadd]
    push_cast
    norm_num
    ring
  have P := pairs_eq D d he
  have Y := mixed_eq D d dn lam
  have Q := qf_split D d lam
  have M : ∑ i ∈ range D.n, ip (cR D i) (d i) ^ 2 * 2 ^ 40 = ∑ i ∈ range D.n, Mp D d i ^ 2 := sum_congr rfl fun i _ => by
    unfold Mp ip cR; simp only [sum_range_succ, range_zero, sum_empty, zero_add]; ring
  rw [← sum_mul] at M
  simp only [← sum_mul] at Y
  rw [B, L, C, E, K]
  unfold QF
  rw [Q]
  unfold dgR
  linear_combination P - (D.CB : ℝ) * Y + (D.MU : ℝ) * 2 ^ 124 * M
end CAP.Slab.K
