module

public import CAP.TaylorModel.Pos
public import CAP.TaylorModel.TwoSound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Taylor models in three variables: the pattern and the test of positivity

* `Pat.addVar P Nz`: a pattern with one more variable of the order `Nz`; its points are `X × [-1, 1]`.
* `three Nx Ny Nz S B W`: the pattern of `mkCtx3`, with the points `([-1, 1]²) × [-1, 1]`. Its context is `mkCtx3` by
  definition, so all theorems of `PatSound.lean` and `Sem.lean` hold for the models in three variables.
* `Pat.PRep.coef`: `coefZ` reads the signed coefficient of a kept slot.
* `pd2_sound`, `pd3_sound`, `pd4_sound`: the elimination proves that the quadratic form is positive.
* `pos3_sound`: a function with a model that passes `pos3` is positive on the cube.
-/

@[expose] public section

namespace CAP.TaylorModel
open Nat

/-! ## One more variable -/

/-- **A pattern with one more variable** of the order `Nz`. The slot `i + n l` holds the coefficient of the monomial of
the slot `i` times `uˡ`. -/
noncomputable def Pat.addVar {X : Type*} (P : Pat X) (Nz : ℕ) : Pat (X × ℝ) where
  S := P.S
  B := P.B
  W := P.W
  n := P.n * (2 * Nz + 1)
  m := P.m * (Nz + 1)
  N := P.N + P.n * Nz
  ℓ := P.ℓ + P.n * Nz
  kp := fun k => P.kp (k % P.n) && decide (k / P.n ≤ Nz)
  pat := patX P.W P.n P.pat Nz
  D := {z | z.1 ∈ P.D ∧ z.2 ∈ Set.Icc (-1 : ℝ) 1}
  mon := fun z k => P.mon z.1 (k % P.n) * z.2 ^ (k / P.n)
  B1 := P.B1
  BW := P.BW
  SW := P.SW
  hn := by
    have h1 := P.hn
    have h2 : P.n * (2 * Nz + 1) = 2 * (P.n * Nz) + P.n := by ring
    omega
  hℓ := by
    intro k hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
    have h1 := P.hℓ _ hk.1
    have h2 := Nat.mod_add_div k P.n
    have h3 : P.n * (k / P.n) ≤ P.n * Nz := Nat.mul_le_mul_left _ hk.2
    omega
  h0 := by simp [P.h0]
  hpat := by
    have hn := P.n_pos
    have hg : pk (P.W * P.n) (2 * Nz + 1) (fun j => if j ≤ Nz then 1 else 0) = ones (P.W * P.n) (Nz + 1) := by
      rw [pk_ext (ℓ := Nz + 1) (by omega) (fun k hk => if_neg (by omega)),
        pk_congr (g := fun _ => 1) (fun k hk => if_pos (by omega)), pk_const (Nat.mul_pos P.W0 hn), one_mul]
    show P.pat * ones (P.W * P.n) (Nz + 1) = _
    rw [P.hpat, ← hg, ← pk_block P.W P.n _ _ hn]
    refine pk_congr (fun k _ => ?_)
    cases P.kp (k % P.n) <;> by_cases h : k / P.n ≤ Nz <;> simp [h]
  hm := by
    have hn := P.n_pos
    have hg : sm (2 * Nz + 1) (fun j => if j ≤ Nz then 1 else 0) = Nz + 1 := by
      rw [sm_ext (ℓ := Nz + 1) (by omega) (fun k hk => if_neg (by omega)),
        sm_congr (g := fun _ => 1) (fun k hk => if_pos (by omega))]
      simp [sm]
    have e : sm (P.n * (2 * Nz + 1)) (fun k => cond (P.kp (k % P.n) && decide (k / P.n ≤ Nz)) 1 0) =
        sm P.n (fun k => cond (P.kp k) 1 0) * (Nz + 1) := by
      rw [← hg, ← sm_block P.n _ _ hn]
      refine sm_congr (fun k _ => ?_)
      cases P.kp (k % P.n) <;> by_cases h : k / P.n ≤ Nz <;> simp [h]
    rw [e]
    exact Nat.mul_le_mul_right _ P.hm
  mon_le := by
    intro z hz k
    rw [abs_mul, abs_pow]
    have h2 : |z.2| ≤ 1 := abs_le.mpr hz.2
    calc _ ≤ 1 * 1 := mul_le_mul (P.mon_le z.1 hz.1 _) (pow_le_one₀ (abs_nonneg _) h2) (by positivity) zero_le_one
      _ = 1 := one_mul 1
  mon_zero := by
    intro z hz
    simp [P.mon_zero z.1 hz.1]
  mon_mul := by
    intro z hz i j hi hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hi hj
    have hn := P.n_pos
    have hlt : i % P.n + j % P.n < P.n := by
      have h1 := P.hℓ _ hi.1
      have h2 := P.hℓ _ hj.1
      have h3 := P.hn
      omega
    have e1 : (i + j) % P.n = i % P.n + j % P.n := by rw [Nat.add_mod, Nat.mod_eq_of_lt hlt]
    have e2 : (i + j) / P.n = i / P.n + j / P.n := by rw [Nat.add_div hn, if_neg (by omega), Nat.add_zero]
    rw [e1, e2, P.mon_mul z.1 hz.1 _ _ hi.1 hj.1, pow_add]
    ring

/-- **The models in three variables** on the cube: the pattern of `mkCtx3`. -/
noncomputable def three (Nx Ny Nz S B W : ℕ) (hg : Good2 Nx Ny S B W) : Pat ((ℝ × ℝ) × ℝ) :=
  (two Nx Ny S B W hg).addVar Nz

variable {Nx Ny Nz S B W : ℕ}

/-- The context of the pattern is the context of the kernel code. -/
theorem three_c (hg : Good2 Nx Ny S B W) : (three Nx Ny Nz S B W hg).c = mkCtx3 Nx Ny Nz S B W := rfl

/-- The slot of the monomial `xⁱ yʲ wˡ`. -/
def slot3 (Nx Ny i j l : ℕ) : ℕ := i + (2 * Nx + 1) * j + (2 * Nx + 1) * (2 * Ny + 1) * l

theorem slot3_mod {i j : ℕ} (l : ℕ) (hi : i ≤ 2 * Nx) (hj : j ≤ 2 * Ny) :
    slot3 Nx Ny i j l % ((2 * Nx + 1) * (2 * Ny + 1)) = i + (2 * Nx + 1) * j ∧
      slot3 Nx Ny i j l / ((2 * Nx + 1) * (2 * Ny + 1)) = l ∧ (i + (2 * Nx + 1) * j) % (2 * Nx + 1) = i ∧
      (i + (2 * Nx + 1) * j) / (2 * Nx + 1) = j := by
  have h1 : i + (2 * Nx + 1) * j < (2 * Nx + 1) * (2 * Ny + 1) := by
    have : (2 * Nx + 1) * j ≤ (2 * Nx + 1) * (2 * Ny) := Nat.mul_le_mul_left _ hj
    have e : (2 * Nx + 1) * (2 * Ny + 1) = (2 * Nx + 1) * (2 * Ny) + (2 * Nx + 1) := by ring
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [slot3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
  · rw [slot3, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h1, zero_add]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]

theorem three_kp (hg : Good2 Nx Ny S B W) {i j l : ℕ} (hi : i ≤ Nx) (hj : j ≤ Ny) (hl : l ≤ Nz) :
    (three Nx Ny Nz S B W hg).kp (slot3 Nx Ny i j l) = true := by
  obtain ⟨h1, h2, h3, h4⟩ := slot3_mod (Nx := Nx) (Ny := Ny) (i := i) (j := j) l (by omega) (by omega)
  show (kp2 Nx Ny (slot3 Nx Ny i j l % ((2 * Nx + 1) * (2 * Ny + 1))) &&
    decide (slot3 Nx Ny i j l / ((2 * Nx + 1) * (2 * Ny + 1)) ≤ Nz)) = true
  rw [h1, h2, kp2, h3, h4]
  simp [hi, hj, hl]

theorem three_mon (hg : Good2 Nx Ny S B W) {i j l : ℕ} (hi : i ≤ Nx) (hj : j ≤ Ny) (z : (ℝ × ℝ) × ℝ) :
    (three Nx Ny Nz S B W hg).mon z (slot3 Nx Ny i j l) = z.1.1 ^ i * z.1.2 ^ j * z.2 ^ l := by
  obtain ⟨h1, h2, h3, h4⟩ := slot3_mod (Nx := Nx) (Ny := Ny) (i := i) (j := j) l (by omega) (by omega)
  show z.1.1 ^ (slot3 Nx Ny i j l % ((2 * Nx + 1) * (2 * Ny + 1)) % (2 * Nx + 1)) *
    z.1.2 ^ (slot3 Nx Ny i j l % ((2 * Nx + 1) * (2 * Ny + 1)) / (2 * Nx + 1)) *
    z.2 ^ (slot3 Nx Ny i j l / ((2 * Nx + 1) * (2 * Ny + 1))) = _
  rw [h1, h2, h3, h4]

theorem three_lt (hg : Good2 Nx Ny S B W) {i j l : ℕ} (hi : i ≤ Nx) (hj : j ≤ Ny) (hl : l ≤ Nz) :
    slot3 Nx Ny i j l < (three Nx Ny Nz S B W hg).n :=
  lt_of_lt_of_le ((three Nx Ny Nz S B W hg).hℓ _ (three_kp hg hi hj hl)) (three Nx Ny Nz S B W hg).ℓ_le_n

/-! ## Reading a coefficient -/

/-- `coefZ` reads the signed coefficient of a kept slot. -/
theorem Pat.PRep.coef {X : Type*} {P : Pat X} {T : TM} {c : ℕ → ℤ} {α : ℕ → ℕ} (hR : P.PRep T c α) {k : ℕ} (hk : k < P.n)
    (hkp : P.kp k = true) : coefZ P.c (digits P.c T) k = c k := by
  obtain ⟨hb, hn⟩ := hR.biased
  have hq : P.q k = 1 := by simp [Pat.q, hkp]
  have hX : digits P.c T = pk P.W P.n (fun k => (c k + ((2 ^ (P.W - 1) * P.q k : ℕ) : ℤ)).toNat) := hb
  have hd : ((digits P.c T) >>> (P.W * k)) &&& (2 ^ P.W - 1) = (c k + ((2 ^ (P.W - 1) * P.q k : ℕ) : ℤ)).toNat := by
    rw [hX, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod, pk, digit_ofDigits, getD_map_range, if_pos hk]
    intro d hd
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hd
    have h1 := hn j (List.mem_range.mp hj)
    have e := Int.toNat_of_nonneg h1.1
    have : (((c j + ((2 ^ (P.W - 1) * P.q j : ℕ) : ℤ)).toNat : ℕ) : ℤ) < ((2 ^ P.W : ℕ) : ℤ) := by
      rw [e]; push_cast; push_cast at h1; exact h1.2
    exact_mod_cast this
  show Int.subNatNat (((digits P.c T) >>> (P.W * k)) &&& (2 ^ P.W - 1)) (2 ^ (P.W - 1)) = c k
  rw [hd, Int.subNatNat_eq_coe, Int.toNat_of_nonneg (hn k hk).1, hq, mul_one]
  ring

/-! ## Strict evaluation and signs -/

theorem withNat_apply {R : Type} (n : ℕ) (k : ℕ → R) : withNat n k = k n := by
  cases n <;> rfl

theorem withZ_apply {R : Type} (z : ℤ) (k : ℤ → R) : withZ z k = k z := by
  cases z with
  | ofNat n => exact withNat_apply (R := R) n (fun n => k (Int.ofNat n))
  | negSucc n => exact withNat_apply (R := R) n (fun n => k (Int.negSucc n))

theorem posZ_iff (z : ℤ) : posZ z = true ↔ 0 < z := by
  cases z with
  | ofNat n =>
    show Nat.blt 0 n = true ↔ _
    rw [Nat.blt_eq]
    exact Int.natCast_pos.symm
  | negSucc n =>
    show false = true ↔ _
    simp only [Bool.false_eq_true, false_iff, not_lt]
    exact (Int.negSucc_lt_zero n).le

theorem diagZ_ge (c x y z : ℤ) : 2 * c ≤ diagZ c x y z := by
  unfold diagZ
  rw [withZ_apply, withZ_apply]
  cases h : posZ (Int.sub (Int.ofNat (Nat.succ (Nat.add (Nat.add (Int.natAbs x) (Int.natAbs y)) (Int.natAbs z)))) (Int.add c c)) with
  | false => rw [cond_false]; exact (two_mul c).le
  | true =>
    rw [cond_true]
    have h1 := (posZ_iff _).mp h
    have h2 : 0 < Int.ofNat (Nat.succ (Nat.add (Nat.add (Int.natAbs x) (Int.natAbs y)) (Int.natAbs z))) - (c + c) := h1
    linarith

/-! ## The quadratic form -/

theorem pd2_sound {a11 a01 a00 : ℤ} (h : pd2 a11 a01 a00 = true) (x : ℝ) : 0 < (a00 : ℝ) + 2 * a01 * x + a11 * x ^ 2 := by
  rw [pd2, Bool.and_eq_true, posZ_iff, posZ_iff] at h
  have h1 : (0 : ℝ) < a11 := by exact_mod_cast h.1
  have h2 : (0 : ℤ) < a00 * a11 - a01 * a01 := h.2
  have h3 : (0 : ℝ) < a00 * a11 - a01 * a01 := by exact_mod_cast h2
  refine pos_of_mul_pos_right (a := (a11 : ℝ)) ?_ h1.le
  have e : (a11 : ℝ) * (a00 + 2 * a01 * x + a11 * x ^ 2) = (a11 * x + a01) ^ 2 + (a00 * a11 - a01 * a01) := by ring
  rw [e]
  positivity

theorem pd3_sound {a22 a12 a02 a11 a01 a00 : ℤ} (h : pd3 a22 a12 a02 a11 a01 a00 = true) (x y : ℝ) :
    0 < (a00 : ℝ) + 2 * a01 * x + 2 * a02 * y + a11 * x ^ 2 + 2 * a12 * x * y + a22 * y ^ 2 := by
  rw [pd3, Bool.and_eq_true, posZ_iff, withZ_apply, withZ_apply, withZ_apply] at h
  have h1 : (0 : ℝ) < a22 := by exact_mod_cast h.1
  have h2 := pd2_sound h.2 x
  refine pos_of_mul_pos_right (a := (a22 : ℝ)) ?_ h1.le
  have e : (a22 : ℝ) * (a00 + 2 * a01 * x + 2 * a02 * y + a11 * x ^ 2 + 2 * a12 * x * y + a22 * y ^ 2) =
      (a22 * y + a12 * x + a02) ^ 2 + (((a00 * a22 - a02 * a02 : ℤ) : ℝ) + 2 * ((a01 * a22 - a02 * a12 : ℤ) : ℝ) * x +
        ((a11 * a22 - a12 * a12 : ℤ) : ℝ) * x ^ 2) := by push_cast; ring
  rw [e]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) h2

theorem pd4_sound {a33 a23 a13 a03 a22 a12 a02 a11 a01 a00 : ℤ} (h : pd4 a33 a23 a13 a03 a22 a12 a02 a11 a01 a00 = true)
    (x y z : ℝ) : 0 < (a00 : ℝ) + 2 * a01 * x + 2 * a02 * y + 2 * a03 * z + a11 * x ^ 2 + a22 * y ^ 2 + a33 * z ^ 2 +
      2 * a12 * x * y + 2 * a13 * x * z + 2 * a23 * y * z := by
  rw [pd4, Bool.and_eq_true, posZ_iff, withZ_apply, withZ_apply, withZ_apply, withZ_apply, withZ_apply, withZ_apply] at h
  have h1 : (0 : ℝ) < a33 := by exact_mod_cast h.1
  have h2 := pd3_sound h.2 x y
  refine pos_of_mul_pos_right (a := (a33 : ℝ)) ?_ h1.le
  have e : (a33 : ℝ) * (a00 + 2 * a01 * x + 2 * a02 * y + 2 * a03 * z + a11 * x ^ 2 + a22 * y ^ 2 + a33 * z ^ 2 +
      2 * a12 * x * y + 2 * a13 * x * z + 2 * a23 * y * z) =
      (a33 * z + a23 * y + a13 * x + a03) ^ 2 + (((a00 * a33 - a03 * a03 : ℤ) : ℝ) +
        2 * ((a01 * a33 - a03 * a13 : ℤ) : ℝ) * x + 2 * ((a02 * a33 - a03 * a23 : ℤ) : ℝ) * y +
        ((a11 * a33 - a13 * a13 : ℤ) : ℝ) * x ^ 2 + 2 * ((a12 * a33 - a13 * a23 : ℤ) : ℝ) * x * y +
        ((a22 * a33 - a23 * a23 : ℤ) : ℝ) * y ^ 2) := by push_cast; ring
  rw [e]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) h2

/-! ## The test -/

/-- The ten slots of the terms up to the second order. -/
theorem sum_ten (Nx Ny : ℕ) (hNx : 2 ≤ Nx) (hNy : 2 ≤ Ny) (F : ℕ → ℝ) (n : ℕ) (F0 : ∀ k, 0 ≤ F k)
    (hn : slot3 Nx Ny 0 0 2 < n) :
    F (slot3 Nx Ny 0 0 0) + F (slot3 Nx Ny 1 0 0) + F (slot3 Nx Ny 0 1 0) + F (slot3 Nx Ny 0 0 1) +
      F (slot3 Nx Ny 2 0 0) + F (slot3 Nx Ny 0 2 0) + F (slot3 Nx Ny 0 0 2) + F (slot3 Nx Ny 1 1 0) +
      F (slot3 Nx Ny 1 0 1) + F (slot3 Nx Ny 0 1 1) ≤ ∑ k ∈ Finset.range n, F k := by
  unfold slot3 at *
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * Nx + 1 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (2 * Nx + 1) * (2 * Ny + 1) := ⟨_, rfl⟩
  have h5 : 5 ≤ a := by omega
  have h6 : 5 * a ≤ b := by rw [hb, ← ha, mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  rw [← hb] at hn ⊢
  rw [← ha] at hn ⊢
  simp only [mul_zero, mul_one, add_zero, zero_add] at hn ⊢
  have key : ∑ k ∈ ({0, 1, a, b, 2, a * 2, b * 2, 1 + a, 1 + b, a + b} : Finset ℕ), F k ≤ ∑ k ∈ Finset.range n, F k := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => F0 k)
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [Finset.mem_range]
    omega
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
    Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton] at key
  · linarith
  all_goals
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    omega

/-- The bound of `2 f` by the quadratic form. -/
theorem pos3_final {c0 b1 b2 b3 c11 c22 c33 c12 c13 c23 m1 m2 m3 : ℤ} {A e : ℕ} {E D f x y w : ℝ} (d1 : 2 * c11 ≤ m1) (d2 : 2 * c22 ≤ m2)
    (d3 : 2 * c33 ≤ m3) (x0 : -1 ≤ x) (x1 : x ≤ 1) (y0 : -1 ≤ y) (y1 : y ≤ 1) (w0 : -1 ≤ w) (w1 : w ≤ 1)
    (ten : (c0 : ℝ) * (x ^ 0 * y ^ 0 * w ^ 0) + |(c0 : ℝ)| + ((b1 : ℝ) * (x ^ 1 * y ^ 0 * w ^ 0) + |(b1 : ℝ)|) +
      ((b2 : ℝ) * (x ^ 0 * y ^ 1 * w ^ 0) + |(b2 : ℝ)|) + ((b3 : ℝ) * (x ^ 0 * y ^ 0 * w ^ 1) + |(b3 : ℝ)|) +
      ((c11 : ℝ) * (x ^ 2 * y ^ 0 * w ^ 0) + |(c11 : ℝ)|) + ((c22 : ℝ) * (x ^ 0 * y ^ 2 * w ^ 0) + |(c22 : ℝ)|) +
      ((c33 : ℝ) * (x ^ 0 * y ^ 0 * w ^ 2) + |(c33 : ℝ)|) + ((c12 : ℝ) * (x ^ 1 * y ^ 1 * w ^ 0) + |(c12 : ℝ)|) +
      ((c13 : ℝ) * (x ^ 1 * y ^ 0 * w ^ 1) + |(c13 : ℝ)|) + ((c23 : ℝ) * (x ^ 0 * y ^ 1 * w ^ 1) + |(c23 : ℝ)|) ≤ E + A)
    (fz : E - e ≤ D * f) (hD : 0 < D)
    (q : 0 < (((2 * (c0 - (((A + e : ℕ) : ℤ) - ((c0.natAbs + b1.natAbs + b2.natAbs + b3.natAbs + c11.natAbs + c22.natAbs +
      c33.natAbs + c12.natAbs + c13.natAbs + c23.natAbs : ℕ) : ℤ))) + 2 * (c11 + c22 + c33) - (m1 + m2 + m3) : ℤ)) : ℝ) +
      2 * b1 * x + 2 * b2 * y + 2 * b3 * w + m1 * x ^ 2 + m2 * y ^ 2 + m3 * w ^ 2 + 2 * c12 * x * y + 2 * c13 * x * w +
      2 * c23 * y * w) : 0 < f := by
  have d1' : (2 * c11 : ℝ) ≤ m1 := by exact_mod_cast d1
  have d2' : (2 * c22 : ℝ) ≤ m2 := by exact_mod_cast d2
  have d3' : (2 * c33 : ℝ) ≤ m3 := by exact_mod_cast d3
  have q1 := mul_nonneg (sub_nonneg.mpr d1') (show 0 ≤ 1 - x ^ 2 by nlinarith)
  have q2 := mul_nonneg (sub_nonneg.mpr d2') (show 0 ≤ 1 - y ^ 2 by nlinarith)
  have q3 := mul_nonneg (sub_nonneg.mpr d3') (show 0 ≤ 1 - w ^ 2 by nlinarith)
  simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs, Int.cast_ofNat, Int.cast_id] at q
  simp only [pow_zero, pow_one, one_mul, mul_one] at ten
  refine pos_of_mul_pos_right (lt_of_lt_of_le ?_ fz) hD.le
  linarith [q, q1, q2, q3, ten]

set_option maxHeartbeats 1000000 in
/-- **Soundness of the test**: a function with a model that passes `pos3` is positive on the cube. -/
theorem pos3_sound (hg : Good2 Nx Ny S B W) (hNx : 2 ≤ Nx) (hNy : 2 ≤ Ny) (hNz : 2 ≤ Nz) {T : TM} {f : (ℝ × ℝ) × ℝ → ℝ}
    (h : (three Nx Ny Nz S B W hg).Encl T f)
    (ok : pos3 (mkCtx3 Nx Ny Nz S B W) (2 * Nx + 1) ((2 * Nx + 1) * (2 * Ny + 1)) T = true) :
    ∀ z ∈ (three Nx Ny Nz S B W hg).D, 0 < f z := by
  intro z hz
  obtain ⟨P, hP⟩ : ∃ P, P = three Nx Ny Nz S B W hg := ⟨_, rfl⟩
  have hc : P.c = mkCtx3 Nx Ny Nz S B W := by rw [hP]; rfl
  rw [← hP] at h hz
  obtain ⟨c, α, hR, hf⟩ := h
  have rd : ∀ {i j l : ℕ}, i ≤ Nx → j ≤ Ny → l ≤ Nz →
      coefZ (mkCtx3 Nx Ny Nz S B W) (digits (mkCtx3 Nx Ny Nz S B W) T) (slot3 Nx Ny i j l) = c (slot3 Nx Ny i j l) := by
    intro i j l hi hj hl
    rw [← hc]
    exact hR.coef (by rw [hP]; exact three_lt hg hi hj hl) (by rw [hP]; exact three_kp hg hi hj hl)
  have hs : ssum (mkCtx3 Nx Ny Nz S B W) (pabs (mkCtx3 Nx Ny Nz S B W) T) = sm P.n (fun k => (c k).natAbs) := by
    rw [← hc]; exact hR.ssum_pabs
  have e0 : 0 = slot3 Nx Ny 0 0 0 := by simp [slot3]
  have e1 : 1 = slot3 Nx Ny 1 0 0 := by simp [slot3]
  have e2 : 2 * Nx + 1 = slot3 Nx Ny 0 1 0 := by simp [slot3]
  have e3 : (2 * Nx + 1) * (2 * Ny + 1) = slot3 Nx Ny 0 0 1 := by simp [slot3]
  have e4 : 2 = slot3 Nx Ny 2 0 0 := by simp [slot3]
  have e5 : Nat.mul 2 (2 * Nx + 1) = slot3 Nx Ny 0 2 0 := by
    show 2 * (2 * Nx + 1) = _
    simp only [slot3]; ring
  have e6 : Nat.mul 2 ((2 * Nx + 1) * (2 * Ny + 1)) = slot3 Nx Ny 0 0 2 := by
    show 2 * ((2 * Nx + 1) * (2 * Ny + 1)) = _
    simp only [slot3]; ring
  have e7 : Nat.add 1 (2 * Nx + 1) = slot3 Nx Ny 1 1 0 := by
    show 1 + (2 * Nx + 1) = _
    simp only [slot3]; ring
  have e8 : Nat.add 1 ((2 * Nx + 1) * (2 * Ny + 1)) = slot3 Nx Ny 1 0 1 := by
    show 1 + (2 * Nx + 1) * (2 * Ny + 1) = _
    simp only [slot3]; ring
  have e9 : Nat.add (2 * Nx + 1) ((2 * Nx + 1) * (2 * Ny + 1)) = slot3 Nx Ny 0 1 1 := by
    show (2 * Nx + 1) + (2 * Nx + 1) * (2 * Ny + 1) = _
    simp only [slot3]; ring
  simp only [pos3, withZ_apply, withNat_apply, Bool.and_eq_true] at ok
  obtain ⟨-, ok⟩ := ok
  rw [hs, show coefZ (mkCtx3 Nx Ny Nz S B W) (digits (mkCtx3 Nx Ny Nz S B W) T) 0 = c (slot3 Nx Ny 0 0 0) by
      conv_lhs => rw [e0]
      exact rd (by omega) (by omega) (by omega),
    show coefZ (mkCtx3 Nx Ny Nz S B W) (digits (mkCtx3 Nx Ny Nz S B W) T) 1 = c (slot3 Nx Ny 1 0 0) by
      conv_lhs => rw [e1]
      exact rd (by omega) (by omega) (by omega),
    show coefZ (mkCtx3 Nx Ny Nz S B W) (digits (mkCtx3 Nx Ny Nz S B W) T) (2 * Nx + 1) = c (slot3 Nx Ny 0 1 0) by
      conv_lhs => rw [e2]
      exact rd (by omega) (by omega) (by omega),
    show coefZ (mkCtx3 Nx Ny Nz S B W) (digits (mkCtx3 Nx Ny Nz S B W) T) ((2 * Nx + 1) * (2 * Ny + 1)) =
        c (slot3 Nx Ny 0 0 1) by
      conv_lhs => rw [e3]
      exact rd (by omega) (by omega) (by omega),
    show coefZ (mkCtx3 Nx Ny Nz S B W) (digits (mkCtx3 Nx Ny Nz S B W) T) 2 = c (slot3 Nx Ny 2 0 0) by
      conv_lhs => rw [e4]
      exact rd (by omega) (by omega) (by omega),
    e5, rd (by omega) (by omega) (by omega), e6, rd (by omega) (by omega) (by omega), e7, rd (by omega) (by omega) (by omega),
    e8, rd (by omega) (by omega) (by omega), e9, rd (by omega) (by omega) (by omega)] at ok
  -- the slots as real numbers
  have F0 : ∀ k, 0 ≤ (c k : ℝ) * P.mon z k + |(c k : ℝ)| := by
    intro k
    have h1 := P.mon_le z hz k
    have h2 : |(c k : ℝ) * P.mon z k| ≤ |(c k : ℝ)| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h1
    linarith [neg_abs_le ((c k : ℝ) * P.mon z k)]
  have ten := sum_ten Nx Ny hNx hNy (fun k => (c k : ℝ) * P.mon z k + |(c k : ℝ)|) P.n F0
    (by rw [hP]; exact three_lt hg (by omega) (by omega) (by omega))
  have mm : ∀ {i j l : ℕ}, i ≤ Nx → j ≤ Ny → P.mon z (slot3 Nx Ny i j l) = z.1.1 ^ i * z.1.2 ^ j * z.2 ^ l := by
    intro i j l hi hj; rw [hP]; exact three_mon hg hi hj z
  beta_reduce at ten
  rw [mm (by omega) (by omega), mm (by omega) (by omega), mm (by omega) (by omega), mm (by omega) (by omega),
    mm (by omega) (by omega), mm (by omega) (by omega), mm (by omega) (by omega), mm (by omega) (by omega),
    mm (by omega) (by omega), mm (by omega) (by omega), Finset.sum_add_distrib] at ten
  have hA : ((sm P.n (fun k => (c k).natAbs) : ℕ) : ℝ) = ∑ k ∈ Finset.range P.n, |(c k : ℝ)| := by
    rw [sm_eq_sum]; push_cast
    exact Finset.sum_congr rfl (fun k _ => by rw [Nat.cast_natAbs, Int.cast_abs])
  have hD : z.1.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ z.1.2 ∈ Set.Icc (-1 : ℝ) 1 ∧ z.2 ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [hP] at hz; exact ⟨hz.1.1, hz.1.2, hz.2⟩
  obtain ⟨⟨x0, x1⟩, ⟨y0, y1⟩, ⟨w0, w1⟩⟩ := hD
  generalize z.1.1 = x at *
  generalize z.1.2 = y at *
  generalize hw : z.2 = w at *
  have ev : ∑ k ∈ Finset.range P.n, (c k : ℝ) * P.mon z k = P.ev z c := rfl
  rw [ev, ← hA] at ten
  have fz := (abs_le.mp (hf z hz)).1
  have hS : (0 : ℝ) < 2 ^ P.S := by positivity
  have fz' : P.ev z c - T.e ≤ 2 ^ P.S * f z := by
    have e : (P.ev z c - T.e) / 2 ^ P.S ≤ f z := by rw [sub_div]; linarith
    rw [div_le_iff₀ hS] at e; linarith
  have d1 := diagZ_ge (c (slot3 Nx Ny 2 0 0)) (c (slot3 Nx Ny 1 0 0)) (c (slot3 Nx Ny 1 1 0)) (c (slot3 Nx Ny 1 0 1))
  have d2 := diagZ_ge (c (slot3 Nx Ny 0 2 0)) (c (slot3 Nx Ny 0 1 0)) (c (slot3 Nx Ny 1 1 0)) (c (slot3 Nx Ny 0 1 1))
  have d3 := diagZ_ge (c (slot3 Nx Ny 0 0 2)) (c (slot3 Nx Ny 0 0 1)) (c (slot3 Nx Ny 1 0 1)) (c (slot3 Nx Ny 0 1 1))
  generalize diagZ (c (slot3 Nx Ny 2 0 0)) (c (slot3 Nx Ny 1 0 0)) (c (slot3 Nx Ny 1 1 0)) (c (slot3 Nx Ny 1 0 1)) = m1 at *
  generalize diagZ (c (slot3 Nx Ny 0 2 0)) (c (slot3 Nx Ny 0 1 0)) (c (slot3 Nx Ny 1 1 0)) (c (slot3 Nx Ny 0 1 1)) = m2 at *
  generalize diagZ (c (slot3 Nx Ny 0 0 2)) (c (slot3 Nx Ny 0 0 1)) (c (slot3 Nx Ny 1 0 1)) (c (slot3 Nx Ny 0 1 1)) = m3 at *
  have q := pd4_sound ok x y w
  exact pos3_final d1 d2 d3 x0 x1 y0 y1 w0 w1 ten fz' hS q

end CAP.TaylorModel
