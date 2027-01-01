module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Quartic forms and their certificates

`T4 n F z` is the form `∑ F a b c d z_a z_b z_c z_d` over all `a, b, c, d < n`. A certificate writes three times such a form as the sum of a Gram form in the products
`z_a z_b`, products of two quadratic forms (a condition and its multiplier) and products of a linear and a cubic form. Because the order of the variables does not matter, it is
enough to compare the sums `S3` over the three ways to divide four indices into two pairs.
-/

@[expose] public section

namespace CAP.Quartic
open Finset

/-- The quartic form with the coefficients `F`. -/
def T4 (n : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℝ) (z : ℕ → ℝ) : ℝ :=
  ∑ a ∈ range n, ∑ b ∈ range n, ∑ c ∈ range n, ∑ d ∈ range n, F a b c d * (z a * z b * z c * z d)
/-- The quadratic form with the coefficients `A`. -/
def T2 (n : ℕ) (A : ℕ → ℕ → ℝ) (z : ℕ → ℝ) : ℝ := ∑ a ∈ range n, ∑ b ∈ range n, A a b * (z a * z b)
/-- The sum over the three pairings. -/
def S3 (F : ℕ → ℕ → ℕ → ℕ → ℝ) (a b c d : ℕ) : ℝ := F a b c d + F a c b d + F a d b c

variable {n : ℕ} {F G : ℕ → ℕ → ℕ → ℕ → ℝ} {z : ℕ → ℝ}

theorem T4_congr (h : ∀ a < n, ∀ b < n, ∀ c < n, ∀ d < n, F a b c d = G a b c d) : T4 n F z = T4 n G z := by
  unfold T4
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => sum_congr rfl fun c hc => sum_congr rfl fun d hd => ?_
  rw [h a (mem_range.mp ha) b (mem_range.mp hb) c (mem_range.mp hc) d (mem_range.mp hd)]
theorem T4_add (F G : ℕ → ℕ → ℕ → ℕ → ℝ) (z : ℕ → ℝ) : T4 n (fun a b c d => F a b c d + G a b c d) z = T4 n F z + T4 n G z := by
  unfold T4; simp only [add_mul, sum_add_distrib]
theorem T4_smul (x : ℝ) (F : ℕ → ℕ → ℕ → ℕ → ℝ) (z : ℕ → ℝ) : T4 n (fun a b c d => x * F a b c d) z = x * T4 n F z := by
  unfold T4; simp only [mul_sum, mul_assoc]
theorem T4_sum {ι : Type*} (s : Finset ι) (F : ι → ℕ → ℕ → ℕ → ℕ → ℝ) (z : ℕ → ℝ) : T4 n (fun a b c d => ∑ i ∈ s, F i a b c d) z = ∑ i ∈ s, T4 n (F i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => unfold T4; simp
  | insert i s h ih => simp only [sum_insert h]; rw [T4_add, ih]

/-- the names of the summation variables do not matter -/
theorem T4_132 (F : ℕ → ℕ → ℕ → ℕ → ℝ) (z : ℕ → ℝ) : T4 n (fun a b c d => F a c b d) z = T4 n F z := by
  unfold T4
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun d _ => by ring
theorem T4_1243 (F : ℕ → ℕ → ℕ → ℕ → ℝ) (z : ℕ → ℝ) : T4 n (fun a b c d => F a b d c) z = T4 n F z := by
  unfold T4
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun c _ => sum_congr rfl fun d _ => by ring
theorem T4_2134 (F : ℕ → ℕ → ℕ → ℕ → ℝ) (z : ℕ → ℝ) : T4 n (fun a b c d => F b a c d) z = T4 n F z := by
  unfold T4
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun d _ => by ring
theorem T4_S3 (F : ℕ → ℕ → ℕ → ℕ → ℝ) (z : ℕ → ℝ) : T4 n (S3 F) z = 3 * T4 n F z := by
  have e : S3 F = fun a b c d => (F a b c d + F a c b d) + F a d b c := rfl
  rw [e, T4_add, T4_add F fun a b c d => F a c b d, T4_132 F z]
  have : T4 n (fun a b c d => F a d b c) z = T4 n F z := by
    rw [← T4_132 F z, ← T4_1243 (fun a b c d => F a c b d) z]
  rw [this]; ring

/-- the product of two quadratic forms -/
theorem T2_mul (A B : ℕ → ℕ → ℝ) (z : ℕ → ℝ) : T2 n A z * T2 n B z = T4 n (fun a b c d => A a b * B c d) z := by
  unfold T2 T4
  rw [sum_mul]; refine sum_congr rfl fun a _ => ?_
  rw [sum_mul]; refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]; refine sum_congr rfl fun c _ => ?_
  rw [mul_sum]; exact sum_congr rfl fun d _ => by ring

/-- A form with small coefficients is small. -/
theorem T4_abs {η : ℝ} (h : ∀ a < n, ∀ b < n, ∀ c < n, ∀ d < n, |F a b c d| ≤ η) (z : ℕ → ℝ) : |T4 n F z| ≤ η * (∑ a ∈ range n, |z a|) ^ 4 := by
  have e : η * (∑ a ∈ range n, |z a|) ^ 4 = ∑ a ∈ range n, ∑ b ∈ range n, ∑ c ∈ range n, ∑ d ∈ range n, η * (|z a| * |z b| * |z c| * |z d|) := by
    rw [show (∑ a ∈ range n, |z a|) ^ 4 = (∑ a ∈ range n, |z a|) * ((∑ a ∈ range n, |z a|) * ((∑ a ∈ range n, |z a|) * ∑ a ∈ range n, |z a|)) by ring]
    simp only [sum_mul_sum, sum_mul, mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun d _ => by ring
  rw [e]; unfold T4
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a ha => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b hb => (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun c hc => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_))))
  rw [abs_mul, abs_mul, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (h a (mem_range.mp ha) b (mem_range.mp hb) c (mem_range.mp hc) d (mem_range.mp hd)) (by positivity)

/-- A property of four indices that does not depend on their order holds everywhere if it holds for ordered indices. -/
theorem sorted {P : ℕ → ℕ → ℕ → ℕ → Prop} (s1 : ∀ a b c d, P a b c d → P b a c d) (s2 : ∀ a b c d, P a b c d → P a c b d) (s3 : ∀ a b c d, P a b c d → P a b d c)
    (h : ∀ a b c d, a ≤ b → b ≤ c → c ≤ d → d < n → P a b c d) (a b c d : ℕ) (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n) : P a b c d := by
  -- first the three last indices are ordered, then the first one is inserted
  have ins : ∀ a b c d, b ≤ c → c ≤ d → a < n → d < n → P a b c d := fun a b c d h1 h2 ha hd => by
    rcases le_total a b with x | x
    · exact h a b c d x h1 h2 hd
    · refine s1 _ _ _ _ ?_
      rcases le_total a c with y | y
      · exact h b a c d x y h2 hd
      · refine s2 _ _ _ _ ?_
        rcases le_total a d with w | w
        · exact h b c a d h1 y w hd
        · exact s3 _ _ _ _ (h b c d a h1 h2 w ha)
  have two : ∀ a b c d, c ≤ d → a < n → b < n → d < n → P a b c d := fun a b c d h1 ha hb hd => by
    rcases le_total b c with x | x
    · exact ins a b c d x h1 ha hd
    · refine s2 _ _ _ _ ?_
      rcases le_total b d with y | y
      · exact ins a c b d x y ha hd
      · exact s3 _ _ _ _ (ins a c d b h1 y ha hb)
  rcases le_total c d with x | x
  · exact two a b c d x ha hb hd
  · exact s3 _ _ _ _ (two a b d c x ha hb hc)

/-- the coefficients do not depend on the order of the indices -/
structure Sym (F : ℕ → ℕ → ℕ → ℕ → ℝ) : Prop where
  s1 : ∀ a b c d, F b a c d = F a b c d
  s2 : ∀ a b c d, F a c b d = F a b c d
  s3 : ∀ a b c d, F a b d c = F a b c d
/-- the symmetries of a product of two pairs -/
structure Pai (F : ℕ → ℕ → ℕ → ℕ → ℝ) : Prop where
  p1 : ∀ a b c d, F b a c d = F a b c d
  p2 : ∀ a b c d, F a b d c = F a b c d
  p3 : ∀ a b c d, F c d a b = F a b c d
theorem Pai.sym (h : Pai F) : Sym (S3 F) where
  s1 a b c d := by unfold S3; rw [h.p1 a b, show F b c a d = F a d b c by rw [h.p3 a d b c], show F b d a c = F a c b d by rw [h.p3 a c b d]]; ring
  s2 a b c d := by unfold S3; rw [h.p2 a d b c]; ring
  s3 a b c d := by unfold S3; rw [h.p2 a b c d]; ring
theorem Sym.add (h : Sym F) (g : Sym G) : Sym fun a b c d => F a b c d + G a b c d :=
  ⟨fun a b c d => by simp only [h.s1 a b, g.s1 a b], fun a b c d => by simp only [h.s2 a b, g.s2 a b], fun a b c d => by simp only [h.s3 a b, g.s3 a b]⟩
theorem Sym.sub (h : Sym F) (g : Sym G) : Sym fun a b c d => F a b c d - G a b c d :=
  ⟨fun a b c d => by simp only [h.s1 a b, g.s1 a b], fun a b c d => by simp only [h.s2 a b, g.s2 a b], fun a b c d => by simp only [h.s3 a b, g.s3 a b]⟩
theorem Sym.smul (h : Sym F) (x : ℝ) : Sym fun a b c d => x * F a b c d :=
  ⟨fun a b c d => by simp only [h.s1 a b], fun a b c d => by simp only [h.s2 a b], fun a b c d => by simp only [h.s3 a b]⟩
theorem Pai.add (h : Pai F) (g : Pai G) : Pai fun a b c d => F a b c d + G a b c d :=
  ⟨fun a b c d => by simp only [h.p1 a b, g.p1 a b], fun a b c d => by simp only [h.p2 a b, g.p2 a b], fun a b c d => by simp only [h.p3 a b, g.p3 a b]⟩
/-- a condition and its multiplier, symmetrised -/
noncomputable def pr (A B : ℕ → ℕ → ℝ) (a b c d : ℕ) : ℝ := (A a b * B c d + B a b * A c d) / 2
theorem pr_pai {A B : ℕ → ℕ → ℝ} (hA : ∀ a b, A b a = A a b) (hB : ∀ a b, B b a = B a b) : Pai (pr A B) :=
  ⟨fun a b c d => by unfold pr; rw [hA a b, hB a b], fun a b c d => by unfold pr; rw [hA c d, hB c d], fun a b c d => by unfold pr; ring⟩
theorem T4_pr (A B : ℕ → ℕ → ℝ) (z : ℕ → ℝ) : T4 n (pr A B) z = T2 n A z * T2 n B z := by
  have e : pr A B = fun a b c d => 1 / 2 * (A a b * B c d + B a b * A c d) := by funext a b c d; unfold pr; ring
  rw [e, T4_smul, T4_add (fun a b c d => A a b * B c d) fun a b c d => B a b * A c d, ← T2_mul, ← T2_mul]; ring
/-- A small difference of symmetric coefficients is tested on ordered indices. -/
theorem Sym.small (h : Sym F) {η : ℝ} (t : ∀ a b c d, a ≤ b → b ≤ c → c ≤ d → d < n → |F a b c d| ≤ η) : ∀ a < n, ∀ b < n, ∀ c < n, ∀ d < n, |F a b c d| ≤ η :=
  fun a ha b hb c hc d hd => sorted (P := fun a b c d => |F a b c d| ≤ η) (fun a b c d x => by rw [h.s1 a b]; exact x) (fun a b c d x => by rw [h.s2 a b]; exact x)
    (fun a b c d x => by rw [h.s3 a b]; exact x) t a b c d ha hb hc hd

/-! ### Gram forms -/
/-- the number of an unordered pair -/
def ix (a b : ℕ) : ℕ := max a b * (max a b + 1) / 2 + min a b
theorem ix_comm (a b : ℕ) : ix a b = ix b a := by unfold ix; rw [max_comm, min_comm]
/-- the coefficients of a Gram form in the products of two variables -/
def gm (g : ℕ → ℕ → ℝ) (a b c d : ℕ) : ℝ := g (ix a b) (ix c d)
theorem gm_pai {g : ℕ → ℕ → ℝ} (hg : ∀ p q, g q p = g p q) : Pai (gm g) :=
  ⟨fun a b c d => by unfold gm; rw [ix_comm], fun a b c d => by unfold gm; rw [ix_comm c d], fun a b c d => hg _ _⟩
/-- a Gram form is the value of its matrix at the vector of the products -/
theorem T4_gm {g : ℕ → ℕ → ℝ} {N : ℕ} (hN : ∀ a < n, ∀ b < n, ix a b < N) (z : ℕ → ℝ) :
    T4 n (gm g) z = ∑ p ∈ range N, ∑ q ∈ range N, g p q * (∑ a ∈ range n, ∑ b ∈ range n, if ix a b = p then z a * z b else 0) * ∑ a ∈ range n, ∑ b ∈ range n, if ix a b = q then z a * z b else 0 := by
  have one : ∀ f : ℕ → ℝ, ∑ a ∈ range n, ∑ b ∈ range n, f (ix a b) * (z a * z b) = ∑ p ∈ range N, f p * ∑ a ∈ range n, ∑ b ∈ range n, if ix a b = p then z a * z b else 0 := fun f => by
    have x : ∑ p ∈ range N, f p * ∑ a ∈ range n, ∑ b ∈ range n, (if ix a b = p then z a * z b else 0) = ∑ a ∈ range n, ∑ b ∈ range n, ∑ p ∈ range N, f p * (if ix a b = p then z a * z b else 0) := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_comm
    rw [x]
    refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
    simp only [mul_ite, mul_zero]
    rw [sum_ite_eq (range N) (ix a b), if_pos (mem_range.mpr (hN a (mem_range.mp ha) b (mem_range.mp hb)))]
  have e1 : T4 n (gm g) z = ∑ a ∈ range n, ∑ b ∈ range n, (fun p => ∑ c ∈ range n, ∑ d ∈ range n, g p (ix c d) * (z c * z d)) (ix a b) * (z a * z b) := by
    unfold T4 gm
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    show _ = (∑ c ∈ range n, ∑ d ∈ range n, g (ix a b) (ix c d) * (z c * z d)) * (z a * z b)
    rw [sum_mul]; refine sum_congr rfl fun c _ => ?_
    rw [sum_mul]; exact sum_congr rfl fun d _ => by ring
  rw [e1, one fun p => ∑ c ∈ range n, ∑ d ∈ range n, g p (ix c d) * (z c * z d)]
  refine sum_congr rfl fun p _ => ?_
  rw [one (g p), sum_mul]
  exact sum_congr rfl fun q _ => by ring
theorem T4_gm_nonneg {g : ℕ → ℕ → ℝ} {N : ℕ} (hN : ∀ a < n, ∀ b < n, ix a b < N) (h : ∀ v : ℕ → ℝ, 0 ≤ ∑ p ∈ range N, ∑ q ∈ range N, g p q * v p * v q) (z : ℕ → ℝ) : 0 ≤ T4 n (gm g) z := by
  rw [T4_gm hN]; exact h _

/-- the product of a linear and a cubic form, in symmetric coefficients -/
def lc (A : ℕ → ℝ) (C : ℕ → ℕ → ℕ → ℝ) (a b c d : ℕ) : ℝ := A a * C b c d + A b * C a c d + A c * C a b d + A d * C a b c
theorem lc_sym {A : ℕ → ℝ} {C : ℕ → ℕ → ℕ → ℝ} (h1 : ∀ a b c, C b a c = C a b c) (h2 : ∀ a b c, C a c b = C a b c) : Sym (lc A C) :=
  ⟨fun a b c d => by unfold lc; rw [h1 a b c, h1 a b d]; ring, fun a b c d => by unfold lc; rw [h1 b c d, h2 a b c]; ring, fun a b c d => by unfold lc; rw [h2 b c d, h2 a c d]; ring⟩
theorem T4_lc (A : ℕ → ℝ) (C : ℕ → ℕ → ℕ → ℝ) (z : ℕ → ℝ) :
    T4 n (lc A C) z = 4 * ((∑ a ∈ range n, A a * z a) * ∑ b ∈ range n, ∑ c ∈ range n, ∑ d ∈ range n, C b c d * (z b * z c * z d)) := by
  have m : T4 n (fun a b c d => A a * C b c d) z = (∑ a ∈ range n, A a * z a) * ∑ b ∈ range n, ∑ c ∈ range n, ∑ d ∈ range n, C b c d * (z b * z c * z d) := by
    unfold T4
    rw [sum_mul]; refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun b _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun c _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun d _ => by ring
  let F : ℕ → ℕ → ℕ → ℕ → ℝ := fun a b c d => A a * C b c d
  have e : lc A C = fun a b c d => (F a b c d + F b a c d) + (F c a b d + F d a b c) := by funext a b c d; show A a * C b c d + A b * C a c d + A c * C a b d + A d * C a b c = _; ring
  have f2 : T4 n (fun a b c d => F b a c d) z = T4 n F z := T4_2134 F z
  have f3 : T4 n (fun a b c d => F c a b d) z = T4 n F z := by rw [← f2, ← T4_132 (fun a b c d => F b a c d) z]
  have f4 : T4 n (fun a b c d => F d a b c) z = T4 n F z := by rw [← f3, ← T4_1243 (fun a b c d => F c a b d) z]
  rw [e, T4_add (fun a b c d => F a b c d + F b a c d) fun a b c d => F c a b d + F d a b c, T4_add F fun a b c d => F b a c d, T4_add (fun a b c d => F c a b d) fun a b c d => F d a b c, f2, f3, f4, ← m]
  ring

/-- **The certificate of a quartic form.** `Q` is the sum of the products of the conditions with their multipliers, `R` a further symmetric term. -/
theorem cert {g : ℕ → ℕ → ℝ} {N : ℕ} {T Q R : ℕ → ℕ → ℕ → ℕ → ℝ} {η q r : ℝ} (hN : ∀ a < n, ∀ b < n, ix a b < N) (hg : ∀ p q, g q p = g p q)
    (h : ∀ v : ℕ → ℝ, 0 ≤ ∑ p ∈ range N, ∑ q ∈ range N, g p q * v p * v q) (hT : Sym T) (hQ : Pai Q) (hR : Sym R)
    (t : ∀ a b c d, a ≤ b → b ≤ c → c ≤ d → d < n → |T a b c d - (S3 (gm g) a b c d + S3 Q a b c d + R a b c d)| ≤ η) (hq : q ≤ T4 n Q z) (hr : r ≤ T4 n R z) :
    3 * q + r - η * (∑ a ∈ range n, |z a|) ^ 4 ≤ T4 n T z := by
  have a1 := T4_abs ((hT.sub (((gm_pai hg).sym.add hQ.sym).add hR)).small t) z
  have a2 : T4 n (fun a b c d => T a b c d - (S3 (gm g) a b c d + S3 Q a b c d + R a b c d)) z = T4 n T z - (3 * T4 n (gm g) z + 3 * T4 n Q z + T4 n R z) := by
    have e : (fun a b c d => T a b c d - (S3 (gm g) a b c d + S3 Q a b c d + R a b c d)) = fun a b c d => T a b c d + -1 * ((S3 (gm g) a b c d + S3 Q a b c d) + R a b c d) := by funext a b c d; ring
    rw [e, T4_add T fun a b c d => -1 * ((S3 (gm g) a b c d + S3 Q a b c d) + R a b c d), T4_smul, T4_add (fun a b c d => S3 (gm g) a b c d + S3 Q a b c d) R, T4_add (S3 (gm g)) (S3 Q), T4_S3, T4_S3]; ring
  rw [a2] at a1
  have a3 := T4_gm_nonneg hN h z
  have := (abs_le.mp a1).1
  linarith

/-! ### A form in some of the variables -/
/-- `g` names the variables of the small form, `l` finds the name of a variable (`m` or more: it does not occur). -/
structure Emb (m n : ℕ) (g l : ℕ → ℕ) : Prop where
  lt : ∀ x < m, g x < n
  lg : ∀ x < m, l (g x) = x
  gl : ∀ a < n, l a < m → g (l a) = a
/-- the coefficients of the small form for the names of the large one -/
def ext (m : ℕ) (l : ℕ → ℕ) (P : ℕ → ℕ → ℕ → ℕ → ℝ) (a b c d : ℕ) : ℝ := if l a < m ∧ l b < m ∧ l c < m ∧ l d < m then P (l a) (l b) (l c) (l d) else 0
theorem ext_sym {P : ℕ → ℕ → ℕ → ℕ → ℝ} (h : Sym P) (m : ℕ) (l : ℕ → ℕ) : Sym (ext m l P) :=
  ⟨fun a b c d => by unfold ext; rw [h.s1 (l a) (l b)]; exact if_congr ⟨fun x => ⟨x.2.1, x.1, x.2.2⟩, fun x => ⟨x.2.1, x.1, x.2.2⟩⟩ rfl rfl,
   fun a b c d => by unfold ext; rw [h.s2 (l a) (l b)]; exact if_congr ⟨fun x => ⟨x.1, x.2.2.1, x.2.1, x.2.2.2⟩, fun x => ⟨x.1, x.2.2.1, x.2.1, x.2.2.2⟩⟩ rfl rfl,
   fun a b c d => by unfold ext; rw [h.s3 (l a) (l b)]; exact if_congr ⟨fun x => ⟨x.1, x.2.1, x.2.2.2, x.2.2.1⟩, fun x => ⟨x.1, x.2.1, x.2.2.2, x.2.2.1⟩⟩ rfl rfl⟩
theorem Emb.sum {m n : ℕ} {g l : ℕ → ℕ} (h : Emb m n g l) {f : ℕ → ℝ} (z : ∀ a, ¬l a < m → f a = 0) : ∑ a ∈ range n, f a = ∑ x ∈ range m, f (g x) := by
  rw [← sum_filter_add_sum_filter_not (range n) fun a => l a < m, sum_eq_zero (s := {a ∈ range n | ¬l a < m}) fun a ha => z a (mem_filter.mp ha).2, add_zero]
  refine sum_nbij' l g (fun a ha => ?_) (fun x hx => ?_) (fun a ha => ?_) (fun x hx => ?_) fun a ha => ?_
  · exact mem_range.mpr (mem_filter.mp ha).2
  · have hx := mem_range.mp hx; exact mem_filter.mpr ⟨mem_range.mpr (h.lt x hx), by rw [h.lg x hx]; exact hx⟩
  · obtain ⟨h1, h2⟩ := mem_filter.mp ha; exact h.gl a (mem_range.mp h1) h2
  · exact h.lg x (mem_range.mp hx)
  · obtain ⟨h1, h2⟩ := mem_filter.mp ha; rw [h.gl a (mem_range.mp h1) h2]
theorem T4_ext {m n : ℕ} {g l : ℕ → ℕ} (h : Emb m n g l) (P : ℕ → ℕ → ℕ → ℕ → ℝ) (z : ℕ → ℝ) : T4 n (ext m l P) z = T4 m P fun x => z (g x) := by
  have o : ∀ {a b c d}, ¬(l a < m ∧ l b < m ∧ l c < m ∧ l d < m) → ext m l P a b c d = 0 := fun x => if_neg x
  unfold T4
  rw [h.sum fun a ha => sum_eq_zero fun b _ => sum_eq_zero fun c _ => sum_eq_zero fun d _ => by rw [o fun x => ha x.1, zero_mul]]
  refine sum_congr rfl fun x1 h1 => ?_
  rw [h.sum fun a ha => sum_eq_zero fun c _ => sum_eq_zero fun d _ => by rw [o fun x => ha x.2.1, zero_mul]]
  refine sum_congr rfl fun x2 h2 => ?_
  rw [h.sum fun a ha => sum_eq_zero fun d _ => by rw [o fun x => ha x.2.2.1, zero_mul]]
  refine sum_congr rfl fun x3 h3 => ?_
  rw [h.sum fun a ha => by rw [o fun x => ha x.2.2.2, zero_mul]]
  refine sum_congr rfl fun x4 h4 => ?_
  have h1 := mem_range.mp h1
  have h2 := mem_range.mp h2
  have h3 := mem_range.mp h3
  have h4 := mem_range.mp h4
  unfold ext
  rw [h.lg x1 h1, h.lg x2 h2, h.lg x3 h3, h.lg x4 h4, if_pos ⟨h1, h2, h3, h4⟩]
end CAP.Quartic
