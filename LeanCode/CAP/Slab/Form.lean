module

public import CAP.Slab.Cast

/-!
# The final matrix is the matrix of the quadratic function

`form_eq`: the integer matrix of the kernel, at the vector of the displacement `d`, the soft coordinate `lam` and `1`, is `2^169` times the function `QF` of `CAP/Slab/Real.lean`.
-/

@[expose] public section

namespace CAP.Slab.K
open Finset CAP

variable (D : Dat)

/-! ### The numbers of the certificate as real numbers -/
noncomputable def cR (i a : ℕ) : ℝ := (cc D i a : ℝ) / 2 ^ 20
noncomputable def uR (i j : ℕ) : ℝ := (uu D i j : ℝ) / 2 ^ 44
noncomputable def v3R (i j : ℕ) : ℝ := (v3 D i j : ℝ) / 2 ^ 60
noncomputable def v5R (i j : ℕ) : ℝ := (v5 D i j : ℝ) / 2 ^ 60
noncomputable def v8R (i j : ℕ) : ℝ := (v8 D i j : ℝ) / 2 ^ 60
noncomputable def aR (i j : ℕ) : ℝ := (aa D i j : ℝ) / 2 ^ 22
noncomputable def bR (i j : ℕ) : ℝ := (be D i j : ℝ) / 2 ^ 22
noncomputable def tR (i j : ℕ) : ℝ := (ta D i j : ℝ) / 2 ^ 20
noncomputable def kR (i a j b : ℕ) : ℝ := (mK D i a j b : ℝ)
noncomputable def nR (i a j b : ℕ) : ℝ := (mN D i a j b : ℝ)
noncomputable def eR (i a : ℕ) : ℝ := (ev D i a : ℝ)
noncomputable def lR (i a : ℕ) : ℝ := (lv' D i a : ℝ)
/-- the multiple of `|d|²` -/
noncomputable def kdR : ℝ := (if D.kd then (D.KD : ℝ) else -D.KD) / 2 ^ 20

/-! ### Sums -/
theorem ex3 (m : ℕ) (f : ℕ → ℕ → ℕ → ℝ) : ∑ a ∈ range 3, ∑ b ∈ range 3, ∑ k ∈ range m, f k a b = ∑ k ∈ range m, ∑ a ∈ range 3, ∑ b ∈ range 3, f k a b := by
  rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
theorem swap4 (n : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    ∑ i ∈ range n, ∑ a ∈ range 3, ∑ j ∈ range n, ∑ b ∈ range 3, f i a j b = ∑ i ∈ range n, ∑ j ∈ range n, ∑ a ∈ range 3, ∑ b ∈ range 3, f i a j b :=
  sum_congr rfl fun _ _ => sum_comm
theorem sum3 (n : ℕ) (f : ℕ → ℕ → ℝ) : ∑ r ∈ range (3 * n), f (r / 3) (r % 3) = ∑ i ∈ range n, ∑ a ∈ range 3, f i a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← ih, show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_succ]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    rw [show (3 * n) / 3 = n by omega, show (3 * n) % 3 = 0 by omega, show (3 * n + 1) / 3 = n by omega, show (3 * n + 1) % 3 = 1 by omega,
      show (3 * n + 1 + 1) / 3 = n by omega, show (3 * n + 1 + 1) % 3 = 2 by omega]
    ring
/-- a product of two linear functions -/
theorem prod4 (n : ℕ) (x y d : ℕ → ℕ → ℝ) : ∑ i ∈ range n, ∑ j ∈ range n, ∑ a ∈ range 3, ∑ b ∈ range 3, x i a * y j b * d i a * d j b = dt n x d * dt n y d := by
  rw [← swap4]
  unfold dt
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun b _ => by ring

section
variable (d : ℕ → ℕ → ℝ)
/-- the parts of a pair in the final matrix -/
noncomputable def Sp (i j : ℕ) : ℝ := ∑ a ∈ range 3, ∑ b ∈ range 3, (pd D i j a b : ℝ) * d i a * d i b
noncomputable def Op (i j : ℕ) : ℝ := ∑ a ∈ range 3, ∑ b ∈ range 3, (po D i j a b : ℝ) * d i a * d j b
noncomputable def Lp (i j : ℕ) : ℝ := ∑ a ∈ range 3, ((uu D i j : ℝ) * 2 ^ 107 * cc D i a - (v8 D i j : ℝ) * 2 ^ 89 * xx D i j a) * d i a
noncomputable def Kp (i j : ℕ) : ℝ := 12 * uu D i j * 2 ^ 125 - 3 * (en D i + en D j) * uu D i j * 2 ^ 85
noncomputable def Gp (i j : ℕ) : ℝ := ∑ a ∈ range 3, (bb D i j a : ℝ) * d i a

theorem xx_real (i j a : ℕ) : (xx D i j a : ℝ) = cc D i a - cc D j a := by unfold xx; rw [is_eq]; push_cast; rfl

/-- the quadratic function of a pair -/
theorem pf_eq {i j : ℕ} (hi : (en D i : ℝ) = 2 ^ 40 * ep (cR D) i) (hj : (en D j : ℝ) = 2 ^ 40 * ep (cR D) j) :
    2 ^ 169 * pf (cR D) (uR D) (v3R D) (v5R D) (v8R D) d i j = (Sp D d i j + Sp D d j i + Op D d i j + Op D d j i) / 2 + Lp D d i j + Lp D d j i + Kp D i j := by
  have e1 : ep (cR D) i = en D i / 2 ^ 40 := by rw [hi]; ring
  have e2 : ep (cR D) j = en D j / 2 ^ 40 := by rw [hj]; ring
  unfold pf pq Sp Op Lp Kp
  rw [e1, e2]
  simp only [pd_eq, po_eq, sum_range_succ, range_zero, sum_empty, zero_add, if_pos, Nat.zero_ne_one, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
    one_ne_zero, if_false]
  rw [uu_comm D j i, v3_comm D j i, v5_comm D j i, v8_comm D j i]
  push_cast
  simp only [xx_real]
  unfold ip df cR uR v3R v5R v8R
  ring

/-- the mixed form of a pair -/
theorem yp_eq (lam : ℝ) (i j : ℕ) : yp (fm (cR D) (aR D) (bR D)) (eR D) (fun i a => 2 * d i a - lam * eR D i a) i j = (2 * (Gp D d i j + Gp D d j i) - lam * eb D i j) / 2 ^ 62 := by
  have w : ∀ a, (wv D i j a : ℝ) = ev D i a - ev D j a := fun a => by unfold wv; rw [is_eq]; push_cast; rfl
  unfold yp fm Gp
  simp only [bb_neg D i j, eb_eq, bb_eq, sum_range_succ, range_zero, sum_empty, zero_add, if_pos, Nat.zero_ne_one, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, OfNat.ofNat_ne_zero,
    OfNat.ofNat_ne_one, one_ne_zero, if_false]
  push_cast
  simp only [w, xx_real]
  unfold df cR aR bR eR
  ring

theorem s3_eq (f : ℕ → ℕ → ℤ) : s3 D f = ∑ i ∈ range D.n, ∑ a ∈ range 3, f i a := by
  unfold s3
  rw [si_eq]
  exact sum_congr rfl fun i _ => by rw [i3_eq]; simp only [sum_range_succ, range_zero, sum_empty, zero_add]
theorem ke_eq (i a : ℕ) : (ke D i a : ℝ) = ∑ j ∈ range D.n, ∑ b ∈ range 3, kR D i a j b * eR D j b := by
  unfold ke
  rw [s3_eq]
  push_cast
  exact sum_congr rfl fun j _ => sum_congr rfl fun b _ => by rw [im_eq]; push_cast; rfl
theorem le_eq : (le D : ℝ) = dt D.n (lR D) (eR D) := by
  unfold le dt
  rw [s3_eq]
  push_cast
  exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => by rw [im_eq]; push_cast; rfl

/-- the multiple of `|d|²` in the matrix -/
noncomputable def dgR : ℝ := 2 ^ 169 * kdR D - D.n * 2 ^ 144 - 2 ^ 156
theorem nadd (a b : ℕ) : Nat.add a b = a + b := rfl
theorem nmul (a b : ℕ) : Nat.mul a b = a * b := rfl
theorem cond_ite' {α : Type} (b : Bool) (x y : α) : cond b x y = if b = true then x else y := by cases b <;> rfl
theorem dg_eq : (dg D : ℝ) = dgR D := by
  unfold dg dgR kdR
  rw [is_eq, cond_ite', nn_eq, of_eq, of_eq, nadd, sh_eq D.KD, sh_eq D.n, sh_eq 1]
  split <;> push_cast <;> ring

/-- `⟪c i, d i⟫` in the units of the certificate -/
noncomputable def Mp (i : ℕ) : ℝ := ∑ a ∈ range 3, (cc D i a : ℝ) * d i a
/-- the block of a point -/
noncomputable def Dp (i : ℕ) : ℝ :=
  ∑ k ∈ range D.n, (if i = k then 0 else Sp D d i k) - 8 * D.CB * ∑ k ∈ range (D.n + 1), Gp D d i k ^ 2 + D.MU * 2 ^ 124 * Mp D d i ^ 2 + dgR D * ∑ a ∈ range 3, d i a ^ 2

theorem sq3 (x y : ℕ → ℝ) : (∑ a ∈ range 3, x a) * (∑ a ∈ range 3, y a) = ∑ a ∈ range 3, ∑ b ∈ range 3, x a * y b := by rw [sum_mul_sum]

/-- a block of the matrix -/
theorem mdd_block (i j : ℕ) : ∑ a ∈ range 3, ∑ b ∈ range 3, (mdd D i a j b : ℝ) * d i a * d j b =
    ∑ a ∈ range 3, ∑ b ∈ range 3, (cm D i a j b : ℝ) * d i a * d j b + (if i = j then Dp D d i else Op D d i j - 8 * D.CB * (Gp D d i j * Gp D d j i)) := by
  by_cases h : i = j
  · subst h
    rw [if_pos rfl]
    have e : ∀ a b, (mdd D i a i b : ℝ) = cm D i a i b + (∑ k ∈ range D.n, (if i = k then 0 else (pd D i k a b : ℝ)) - 8 * D.CB * ∑ k ∈ range (D.n + 1), (bb D i k a : ℝ) * bb D i k b +
        (D.MU * 2 ^ 124 * (cc D i a * cc D i b) + if a = b then dgR D else 0)) := fun a b => by
      unfold mdd
      simp only [ia_eq, im_eq, nn_eq, of_eq, sh_eq, dl_eq, si_eq, cond_beq, if_pos]
      rw [show Nat.mul 8 D.CB = 8 * D.CB from rfl, show Nat.succ D.n = D.n + 1 from rfl, ← dg_eq]
      push_cast
      split <;> ring
    have g : ∑ a ∈ range 3, ∑ b ∈ range 3, (∑ k ∈ range D.n, (if i = k then 0 else (pd D i k a b : ℝ))) * d i a * d i b = ∑ k ∈ range D.n, (if i = k then 0 else Sp D d i k) := by
      simp only [sum_mul]
      rw [ex3 D.n fun k a b => (if i = k then 0 else (pd D i k a b : ℝ)) * d i a * d i b]
      refine sum_congr rfl fun k _ => ?_
      split
      · simp
      · rfl
    have g2 : ∑ a ∈ range 3, ∑ b ∈ range 3, (∑ k ∈ range (D.n + 1), (bb D i k a : ℝ) * bb D i k b) * d i a * d i b = ∑ k ∈ range (D.n + 1), Gp D d i k ^ 2 := by
      simp only [sum_mul]
      rw [ex3 (D.n + 1) fun k a b => (bb D i k a : ℝ) * bb D i k b * d i a * d i b]
      refine sum_congr rfl fun k _ => ?_
      unfold Gp
      rw [sq, sq3]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    unfold Dp
    rw [← g, ← g2]
    simp only [e, Mp, sum_range_succ (n := 0), sum_range_succ (n := 1), sum_range_succ (n := 2), range_zero, sum_empty, zero_add, if_pos, Nat.zero_ne_one, OfNat.zero_ne_ofNat,
      OfNat.one_ne_ofNat, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, one_ne_zero, if_false]
    ring
  · rw [if_neg h]
    have e : ∀ a b, (mdd D i a j b : ℝ) = cm D i a j b + (po D i j a b + 8 * D.CB * (bb D i j a * bb D i j b)) := fun a b => by
      unfold mdd
      simp only [ia_eq, im_eq, of_eq, cond_beq, if_neg h]
      rw [show Nat.mul 8 D.CB = 8 * D.CB from rfl]
      push_cast; ring
    have g : Gp D d i j * Gp D d j i = -∑ a ∈ range 3, ∑ b ∈ range 3, (bb D i j a : ℝ) * bb D i j b * d i a * d j b := by
      unfold Gp
      rw [sq3, ← sum_neg_distrib]
      refine sum_congr rfl fun a _ => ?_
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun b _ => by rw [bb_neg D i j]; push_cast; ring
    rw [g]
    unfold Op
    simp only [e, sum_range_succ, range_zero, sum_empty, zero_add]
    ring
end
end CAP.Slab.K
