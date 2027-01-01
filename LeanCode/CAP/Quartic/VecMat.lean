module

public import CAP.Quartic.VecLane
public import CAP.Quartic.Sound

/-!
# Products of matrices in lanes

`MatOk w n A v`: the numbers of `A` stand for the matrix `v`. The products of a condition with its multiplier are the coefficients of the product of the two quadratic forms (`cp_cm`).
-/

@[expose] public section
namespace CAP.Quartic.V
open Finset CAP CAP.Slab.K CAP.Quartic.K

/-- a difference that is not negative -/
theorem sub_cast {P Q : ℕ} {z : ℤ} (h : (P : ℤ) - Q = z) (h0 : 0 ≤ z) : ((P - Q : ℕ) : ℤ) = z := by omega

structure MatOk (w n : ℕ) (A : Mat) (v : ℕ → ℕ → ℤ) : Prop where
  e : ∀ x < n, ∀ y < n, (A.e x y : ℤ) = v x y + A.o
  r1 : ∀ x < n, (A.r1 x : ℤ) = ∑ y ∈ range n, (v x y + A.o) * 2 ^ (w * y)
  rn : ∀ x < n, (A.rn x : ℤ) = ∑ y ∈ range n, (v x y + A.o) * 2 ^ (w * n * y)
  fu : (A.fu : ℤ) = V2 w n fun x y => v x y + A.o
  bd : ∀ x < n, ∀ y < n, |v x y| ≤ A.o
  sy : ∀ x y, v y x = v x y

section
variable {w n : ℕ}
theorem on1 (hw : 0 < w) : (on w 1 n : ℤ) = ∑ d ∈ range n, 1 * 2 ^ (w * d) := by
  rw [on_eq (by omega)]; push_cast; exact sum_congr rfl fun d _ => by rw [mul_one, one_mul]
theorem onn (hw : 0 < w) : (on w n n : ℤ) = ∑ d ∈ range n, 1 * 2 ^ (w * n * d) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold on; simp
  · rw [on_eq (Nat.mul_pos hw hn)]; push_cast; exact sum_congr rfl fun d _ => by rw [one_mul]
/-- **A condition times its multiplier.** -/
theorem cp_cm {A S : Mat} {u v : ℕ → ℕ → ℤ} (hw : 0 < w) (hA : MatOk w n A u) (hS : MatOk w n S v) {a b : ℕ} (ha : a < n) (hb : b < n) :
    (cp w n A S a b : ℤ) - cm w n A S a b = V2 w n fun c d => m6 u v a b c d := by
  unfold cp cm ct
  simp only [Nat.add_eq, Nat.mul_eq]
  push_cast
  rw [hA.fu, hS.fu, hA.e a ha b hb, hS.e a ha b hb, V2_ones hw, hA.r1 a ha, hA.r1 b hb, hS.r1 a ha, hS.r1 b hb, hA.rn a ha, hA.rn b hb, hS.rn a ha, hS.rn b hb, onn hw, on1 hw]
  simp only [mul_add (∑ d ∈ range n, (1 : ℤ) * 2 ^ (w * n * d)), add_mul _ _ (∑ d ∈ range n, (1 : ℤ) * 2 ^ (w * d)), V2_mul, V2_smul, V2_add, V2_sub]
  refine V2_congr fun c _ d _ => ?_
  rw [m6_eq]; ring

/-! ### The two kinds of matrices -/
theorem sv1 (m : ℕ) (f : ℕ → ℕ) : (sv w 1 m f : ℤ) = ∑ d ∈ range m, (f d : ℤ) * 2 ^ (w * d) := by rw [sv_eq]; push_cast; simp only [mul_one]
theorem svn (m : ℕ) (f : ℕ → ℕ) : (sv w n m f : ℤ) = ∑ d ∈ range m, (f d : ℤ) * 2 ^ (w * n * d) := by rw [sv_eq]; push_cast; rfl
theorem sv2 (f : ℕ → ℕ → ℕ) : (sv w n n (fun a => sv w 1 n (f a)) : ℤ) = V2 w n fun c d => (f c d : ℤ) := by
  rw [svn]; unfold V2
  refine sum_congr rfl fun c _ => ?_
  rw [sv1, sum_mul]
  exact sum_congr rfl fun d _ => by rw [mul_assoc, ← pow_add]; congr 2; ring
/-- a lane minus its offset -/
theorem lane_abs {u : ℕ} (hu : 0 < u) (X i : ℕ) : |(slot u X i : ℤ) - 2 ^ (u - 1)| ≤ 2 ^ (u - 1) := by
  have h := slot_lt u X i
  have e : (2 : ℕ) ^ u = 2 * 2 ^ (u - 1) := two_pow_pred hu
  have h : ((slot u X i : ℕ) : ℤ) < 2 * 2 ^ (u - 1) := by rw [e] at h; exact_mod_cast h
  rw [abs_le]; constructor <;> have := Int.natCast_nonneg (slot u X i) <;> linarith
theorem tm_comm (n k a b : ℕ) : tm n k b a = tm n k a b := by
  unfold tm
  rw [show (cond (Nat.ble b a) (tr b a) (tr a b)) = K.tr (min b a) (max b a) from tr_mm b a, show (cond (Nat.ble a b) (tr a b) (tr b a)) = K.tr (min a b) (max a b) from tr_mm a b, min_comm, max_comm]
/-- the entries of a stored matrix -/
noncomputable def dv (n u X k a b : ℕ) : ℤ := (de n u X k a b : ℤ) - 2 ^ (u - 1)
theorem mD_ok {u X k : ℕ} (hu : 0 < u) : MatOk w n (mD w n u X k) (dv n u X k) where
  e x _ y _ := by show (de n u X k x y : ℤ) = dv n u X k x y + ((2 ^ (u - 1) : ℕ) : ℤ); unfold dv; push_cast; ring
  r1 x _ := by
    show (sv w 1 n (de n u X k x) : ℤ) = ∑ y ∈ range n, (dv n u X k x y + ((2 ^ (u - 1) : ℕ) : ℤ)) * 2 ^ (w * y)
    rw [sv1]; exact sum_congr rfl fun y _ => by unfold dv; push_cast; ring
  rn x _ := by
    show (sv w n n (de n u X k x) : ℤ) = ∑ y ∈ range n, (dv n u X k x y + ((2 ^ (u - 1) : ℕ) : ℤ)) * 2 ^ (w * n * y)
    rw [svn]; exact sum_congr rfl fun y _ => by unfold dv; push_cast; ring
  fu := by
    show (sv w n n (fun a => sv w 1 n (de n u X k a)) : ℤ) = V2 w n fun x y => dv n u X k x y + ((2 ^ (u - 1) : ℕ) : ℤ)
    rw [sv2]; exact V2_congr fun x _ y _ => by unfold dv; push_cast; ring
  bd x _ y _ := by show |dv n u X k x y| ≤ ((2 ^ (u - 1) : ℕ) : ℤ); push_cast; exact lane_abs hu _ _
  sy x y := by unfold dv de; rw [tm_comm]

/-- the entries of a factor -/
noncomputable def kv (n u X j a k : ℕ) : ℤ := (ke n u X j a k : ℤ) - 2 ^ (u - 1)
/-- `K Kᵀ` -/
noncomputable def kk (n u X j a b : ℕ) : ℤ := ∑ k ∈ range n, kv n u X j a k * kv n u X j b k
theorem kk_abs {u X j : ℕ} (hu : 0 < u) (a b : ℕ) : |kk n u X j a b| ≤ n * (2 ^ (u - 1) * 2 ^ (u - 1)) := by
  unfold kk
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _k ∈ range n, (2 : ℤ) ^ (u - 1) * 2 ^ (u - 1) := sum_le_sum fun k _ => by
        rw [abs_mul]; exact mul_le_mul (lane_abs hu _ _) (lane_abs hu _ _) (abs_nonneg _) (by positivity)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
/-- a sum over the columns of products with offsets -/
theorem off_sum (o : ℤ) (x y : ℕ → ℤ) (n : ℕ) : ∑ k ∈ range n, (x k + o) * (y k + o) + 2 * n * (o * o) - o * (∑ k ∈ range n, (y k + o) + ∑ k ∈ range n, (x k + o)) = ∑ k ∈ range n, x k * y k + n * (o * o) := by
  simp only [add_mul, mul_add, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, ← sum_mul]; ring
theorem kc_eq (s u X j k : ℕ) : (kc w s n u X j k : ℤ) = ∑ y ∈ range n, (kv n u X j y k + 2 ^ (u - 1)) * 2 ^ (w * s * y) := by
  unfold kc; rw [sv_eq]; push_cast; exact sum_congr rfl fun y _ => by unfold kv; ring
theorem kr_eq {s u X j a : ℕ} (hu : 0 < u) (hs : 0 < w * s) :
    (kr w s n u X j a : ℤ) = ∑ y ∈ range n, (kk n u X j a y + n * (2 ^ (u - 1) * 2 ^ (u - 1))) * 2 ^ (w * s * y) := by
  unfold kr
  refine sub_cast (P := (sn n fun k => Nat.mul (ke n u X j a k) (kc w s n u X j k)) + 2 * n * (2 ^ (u - 1) * 2 ^ (u - 1)) * on w s n)
    (Q := 2 ^ (u - 1) * (ks w s n u X j + (sn n fun k => ke n u X j a k) * on w s n)) ?_ (sum_nonneg fun y _ => mul_nonneg ?_ (by positivity))
  · have e1 : ((sn n fun k => Nat.mul (ke n u X j a k) (kc w s n u X j k) : ℕ) : ℤ) = ∑ y ∈ range n, (∑ k ∈ range n, (kv n u X j a k + 2 ^ (u - 1)) * (kv n u X j y k + 2 ^ (u - 1))) * 2 ^ (w * s * y) := by
      rw [sn_eq]; push_cast
      simp only [sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [show (Nat.mul (ke n u X j a k) (kc w s n u X j k) : ℤ) = (ke n u X j a k : ℤ) * kc w s n u X j k from Nat.cast_mul _ _, kc_eq, mul_sum]
      exact sum_congr rfl fun y _ => by unfold kv; ring
    have e2 : (ks w s n u X j : ℤ) = ∑ y ∈ range n, (∑ k ∈ range n, (kv n u X j y k + 2 ^ (u - 1))) * 2 ^ (w * s * y) := by
      unfold ks; rw [sn_eq]; push_cast
      simp only [sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun k _ => kc_eq _ _ _ _ _
    have e3 : ((sn n fun k => ke n u X j a k : ℕ) : ℤ) = ∑ k ∈ range n, (kv n u X j a k + 2 ^ (u - 1)) := by
      rw [sn_eq]; push_cast; exact sum_congr rfl fun k _ => by unfold kv; ring
    have e4 : (on w s n : ℤ) = ∑ y ∈ range n, 2 ^ (w * s * y) := by rw [on_eq hs]; push_cast; rfl
    push_cast
    rw [e1, e2, e3, e4, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    have := off_sum (2 ^ (u - 1)) (kv n u X j a) (kv n u X j y) n
    unfold kk; rw [← this]; ring
  · have := (abs_le.mp (kk_abs (n := n) (X := X) (j := j) hu a y)).1; linarith
theorem mK_ok {u X j : ℕ} (hw : 0 < w) (hu : 0 < u) (hb : 2 * (n * (2 ^ (u - 1) * 2 ^ (u - 1))) < 2 ^ w) : MatOk w n (mK w n u X j) (kk n u X j) := by
  have o : ((mK w n u X j).o : ℤ) = n * (2 ^ (u - 1) * 2 ^ (u - 1)) := by show ((n * (2 ^ (u - 1) * 2 ^ (u - 1)) : ℕ) : ℤ) = _; push_cast; rfl
  have r1 : ∀ x, ((mK w n u X j).r1 x : ℤ) = ∑ y ∈ range n, (kk n u X j x y + (mK w n u X j).o) * 2 ^ (w * y) := fun x => by
    rw [o]; show (kr w 1 n u X j x : ℤ) = _
    rw [kr_eq hu (by omega)]; simp only [mul_one]
  refine ⟨fun x hx y hy => ?_, fun x _ => r1 x, fun x _ => ?_, ?_, fun x _ y _ => by rw [o]; exact kk_abs hu x y, fun x y => by unfold kk; exact sum_congr rfl fun k _ => mul_comm _ _⟩
  · have p : ∀ y, 0 ≤ kk n u X j x y + (mK w n u X j).o := fun y => by rw [o]; have := (abs_le.mp (kk_abs (n := n) (X := X) (j := j) hu x y)).1; linarith
    have t : ((kr w 1 n u X j x : ℕ) : ℤ) = (packSum w n fun y => (kk n u X j x y + (mK w n u X j).o).toNat : ℕ) := by
      have := r1 x
      rw [show (mK w n u X j).r1 x = kr w 1 n u X j x from rfl] at this
      rw [this]; unfold packSum; push_cast
      exact sum_congr rfl fun y _ => by rw [Int.toNat_of_nonneg (p y)]
    show (slot w (kr w 1 n u X j x) y : ℤ) = _
    rw [Nat.cast_inj.mp t, slot_packSum w n _ (fun y _ => ?_) y hy, Int.toNat_of_nonneg (p y)]
    have a := (abs_le.mp (kk_abs (n := n) (X := X) (j := j) hu x y)).2
    have b : (2 : ℤ) * (n * (2 ^ (u - 1) * 2 ^ (u - 1))) < 2 ^ w := by exact_mod_cast hb
    have : ((kk n u X j x y + (mK w n u X j).o).toNat : ℤ) < 2 ^ w := by rw [Int.toNat_of_nonneg (p y), o]; linarith
    exact_mod_cast this
  · rw [o]; show (kr w n n u X j x : ℤ) = _
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · unfold kr on sn ks; simp
    · exact kr_eq hu (Nat.mul_pos hw hn)
  · rw [o]
    refine sub_cast (P := (sn n fun k => Nat.mul (kc w n n u X j k) (kc w 1 n u X j k)) + 2 * n * (2 ^ (u - 1) * 2 ^ (u - 1)) * on w 1 (n * n))
      (Q := 2 ^ (u - 1) * (on w n n * ks w 1 n u X j + ks w n n u X j * on w 1 n)) ?_ ?_
    · have k1 : ∀ k, (kc w 1 n u X j k : ℤ) = ∑ y ∈ range n, (kv n u X j y k + 2 ^ (u - 1)) * 2 ^ (w * y) := fun k => by rw [kc_eq]; simp only [mul_one]
      have e1 : ((sn n fun k => Nat.mul (kc w n n u X j k) (kc w 1 n u X j k) : ℕ) : ℤ) = V2 w n fun c d => ∑ k ∈ range n, (kv n u X j c k + 2 ^ (u - 1)) * (kv n u X j d k + 2 ^ (u - 1)) := by
        rw [sn_eq]; push_cast
        rw [← V2_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [show (Nat.mul (kc w n n u X j k) (kc w 1 n u X j k) : ℤ) = (kc w n n u X j k : ℤ) * kc w 1 n u X j k from Nat.cast_mul _ _, kc_eq, k1, V2_mul]
      have e2 : (on w n n : ℤ) * ks w 1 n u X j = V2 w n fun _ d => ∑ k ∈ range n, (kv n u X j d k + 2 ^ (u - 1)) := by
        unfold ks; rw [sn_eq, onn hw]; push_cast
        rw [mul_sum, ← V2_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [k1, V2_mul]; exact V2_congr fun c _ d _ => one_mul _
      have e3 : (ks w n n u X j : ℤ) * on w 1 n = V2 w n fun c _ => ∑ k ∈ range n, (kv n u X j c k + 2 ^ (u - 1)) := by
        unfold ks; rw [sn_eq, on1 hw]; push_cast
        rw [sum_mul, ← V2_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [kc_eq, V2_mul]; exact V2_congr fun c _ d _ => mul_one _
      push_cast
      rw [e1, e2, e3, V2_ones hw, V2_smul, V2_add, V2_add, V2_smul, V2_sub]
      refine V2_congr fun c _ d _ => ?_
      have := off_sum (2 ^ (u - 1)) (kv n u X j c) (kv n u X j d) n
      unfold kk; rw [← this]; ring
    · unfold V2
      refine sum_nonneg fun c _ => sum_nonneg fun d _ => mul_nonneg ?_ (by positivity)
      have := (abs_le.mp (kk_abs (n := n) (X := X) (j := j) hu c d)).1; linarith
end
end CAP.Quartic.V
