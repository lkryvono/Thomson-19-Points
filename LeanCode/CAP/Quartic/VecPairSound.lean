module

public import CAP.Quartic.VecPair

/-!
# The polynomial of a pair

`pairV_form`: if the test of a pair holds, then the polynomial in the distance minus the polynomial `P` is at least the sum of the conditions times nonnegative numbers and of the relations times
some numbers, up to a small error.
-/

@[expose] public section
namespace CAP.Quartic.V
open Finset CAP CAP.Slab.K CAP.Quartic.K CAP.Quartic

/-! ### A certificate with a sum of squares -/
/-- the coefficients of `∑ k, (∑ a b, l k a b z_a z_b)²` -/
def sq4 (N : ℕ) (l : ℕ → ℕ → ℕ → ℝ) (a b c d : ℕ) : ℝ := ∑ k ∈ range N, l k a b * l k c d
theorem sq4_pai {N : ℕ} {l : ℕ → ℕ → ℕ → ℝ} (h : ∀ k a b, l k b a = l k a b) : Pai (sq4 N l) :=
  ⟨fun a b c d => by unfold sq4; simp only [h _ a b], fun a b c d => by unfold sq4; simp only [h _ c d], fun a b c d => by unfold sq4; exact sum_congr rfl fun _ _ => mul_comm _ _⟩
theorem T4_sq4 (n N : ℕ) (l : ℕ → ℕ → ℕ → ℝ) (z : ℕ → ℝ) : T4 n (sq4 N l) z = ∑ k ∈ range N, T2 n (l k) z ^ 2 := by
  have e : ∀ k, T2 n (l k) z ^ 2 = T4 n (fun a b c d => l k a b * l k c d) z := fun k => by rw [sq, T2_mul]
  simp only [e]
  rw [← T4_sum]; rfl
/-- **The certificate of a quartic form**, the Gram form as a sum of squares. -/
theorem cert_sq {n N : ℕ} {l : ℕ → ℕ → ℕ → ℝ} {T Q R : ℕ → ℕ → ℕ → ℕ → ℝ} {η q r : ℝ} {z : ℕ → ℝ} (hl : ∀ k a b, l k b a = l k a b) (hT : Sym T) (hQ : Pai Q) (hR : Sym R)
    (t : ∀ a b c d, a ≤ b → b ≤ c → c ≤ d → d < n → |T a b c d - (S3 (sq4 N l) a b c d + S3 Q a b c d + R a b c d)| ≤ η) (hq : q ≤ T4 n Q z) (hr : r ≤ T4 n R z) :
    3 * q + r - η * (∑ a ∈ range n, |z a|) ^ 4 ≤ T4 n T z := by
  have a1 := T4_abs ((hT.sub (((sq4_pai (N := N) hl).sym.add hQ.sym).add hR)).small t) z
  have a2 : T4 n (fun a b c d => T a b c d - (S3 (sq4 N l) a b c d + S3 Q a b c d + R a b c d)) z = T4 n T z - (3 * T4 n (sq4 N l) z + 3 * T4 n Q z + T4 n R z) := by
    have e : (fun a b c d => T a b c d - (S3 (sq4 N l) a b c d + S3 Q a b c d + R a b c d)) = fun a b c d => T a b c d + -1 * ((S3 (sq4 N l) a b c d + S3 Q a b c d) + R a b c d) := by funext a b c d; ring
    rw [e, T4_add T fun a b c d => -1 * ((S3 (sq4 N l) a b c d + S3 Q a b c d) + R a b c d), T4_smul, T4_add (fun a b c d => S3 (sq4 N l) a b c d + S3 Q a b c d) R, T4_add (S3 (sq4 N l)) (S3 Q), T4_S3, T4_S3]; ring
  rw [a2] at a1
  have a3 : 0 ≤ T4 n (sq4 N l) z := by rw [T4_sq4]; exact sum_nonneg fun k _ => sq_nonneg _
  have := (abs_le.mp a1).1
  linarith

/-! ### Conditions and multipliers -/
/-- the products of the conditions with their multipliers, scaled by `x` -/
noncomputable def ql (x : ℝ) (l : List Cd) : List ((ℕ → ℕ → ℝ) × (ℕ → ℕ → ℝ)) := l.map fun y => (fun a b => (y.1 a b : ℝ), fun a b => 2 * (x * 2 ^ y.2.2) * (y.2.1 a b : ℝ))
def SymL (l : List Cd) : Prop := ∀ y ∈ l, (∀ a b, y.1 b a = y.1 a b) ∧ ∀ a b, y.2.1 b a = y.2.1 a b
theorem ql_sym {x : ℝ} {l : List Cd} (h : SymL l) : ∀ y ∈ ql x l, (∀ a b, y.1 b a = y.1 a b) ∧ ∀ a b, y.2 b a = y.2 a b := fun y hy => by
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
  have := h u hu
  exact ⟨fun a b => by show (u.1 b a : ℝ) = u.1 a b; rw [this.1], fun a b => by show 2 * (x * 2 ^ u.2.2) * (u.2.1 b a : ℝ) = 2 * (x * 2 ^ u.2.2) * (u.2.1 a b : ℝ); rw [this.2]⟩
theorem ql_m6 (x : ℝ) {l : List Cd} (h : SymL l) (a b c d : ℕ) : S3 (Ql (ql x l)) a b c d = x * (m6s l a b c d : ℝ) := by
  rw [Ql_S3]
  induction l with
  | nil => unfold ql m6s; simp
  | cons y l ih =>
    have := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
    have s := h y List.mem_cons_self
    unfold ql m6s at this ⊢
    rw [List.map_cons, List.map_cons, List.sum_cons, this, S3_pr y.1 y.2.1 s.1 s.2, List.map_cons, List.sum_cons]; push_cast; ring
/-- a quadratic form with integer coefficients -/
noncomputable def qz (n : ℕ) (A : ℕ → ℕ → ℤ) (z : ℕ → ℝ) : ℝ := T2 n (fun a b => (A a b : ℝ)) z
theorem ql_val (x : ℝ) (n : ℕ) (l : List Cd) (z : ℕ → ℝ) : T4 n (Ql (ql x l)) z = 2 * x * (l.map fun y => 2 ^ y.2.2 * (qz n y.1 z * qz n y.2.1 z)).sum := by
  rw [Ql_val]
  induction l with
  | nil => unfold ql; simp
  | cons y l ih =>
    unfold ql at ih ⊢
    rw [List.map_cons, List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]
    have : T2 n (fun a b => 2 * (x * 2 ^ y.2.2) * (y.2.1 a b : ℝ)) z = 2 * (x * 2 ^ y.2.2) * qz n y.2.1 z := by
      unfold qz T2; simp only [mul_sum, mul_assoc]
    show T2 n (fun a b => (y.1 a b : ℝ)) z * T2 n (fun a b => 2 * (x * 2 ^ y.2.2) * (y.2.1 a b : ℝ)) z + _ = _
    rw [this]; unfold qz; ring
/-- `K Kᵀ` is not negative -/
theorem kk_nonneg (n u X j : ℕ) (z : ℕ → ℝ) : 0 ≤ qz n (kk n u X j) z := by
  have e : qz n (kk n u X j) z = ∑ k ∈ range n, (∑ a ∈ range n, (kv n u X j a k : ℝ) * z a) ^ 2 := by
    unfold qz T2 kk
    simp only [sq, sum_mul_sum]
    rw [sum_comm' (s := range n) (t := fun _ => range n) (t' := range n) (s' := fun _ => range n) (by simp)]
    simp only [Int.cast_sum, Int.cast_mul, sum_mul]
    have : ∀ a, ∑ b ∈ range n, ∑ k ∈ range n, (kv n u X j b k : ℝ) * kv n u X j a k * (z b * z a) = ∑ k ∈ range n, ∑ b ∈ range n, (kv n u X j b k : ℝ) * kv n u X j a k * (z b * z a) := fun a => sum_comm
    simp only [this]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  rw [e]; exact sum_nonneg fun _ _ => sq_nonneg _

/-! ### The pair -/
/-- the conditions of a pair as integer matrices -/
noncomputable def pl (D : Pn) (U : Un) : List Cd :=
  [(dv 8 U.uC D.C 0, kk 8 U.uK D.K 0, U.s0), (dv 8 U.uC D.C 1, kk 8 U.uK D.K 1, U.s1), (dv 8 U.uC D.C 2, kk 8 U.uK D.K 2, U.s2), (dv 8 U.uC D.C 3, kk 8 U.uK D.K 3, U.s3),
    (dv 8 6 nrm 0, dv 8 48 D.H 0, U.s4), (dv 8 6 nrm 1, dv 8 48 D.H 1, U.s5), (dv 8 48 D.R 0, dv 8 48 D.H 2, U.s6)]
/-- the numbers of bits are as they should be -/
structure UOk (U : Un) : Prop where
  uL : 0 < U.uL
  uK : 0 < U.uK
  uC : 0 < U.uC
  lL : U.uL ≤ 128
  bL : 4 * (36 * (2 ^ (U.uL - 1) * 2 ^ (U.uL - 1))) < 2 ^ 128
  bK : 2 * (8 * (2 ^ (U.uK - 1) * 2 ^ (U.uK - 1))) < 2 ^ 128
  t : U.t ≤ 126
theorem pl_ok (D : Pn) {U : Un} (h : UOk U) : List.Forall₂ (COk 128 8) (pM D U) (pl D U) := by
  have k : ∀ j, MatOk 128 8 (mK 128 8 U.uK D.K j) (kk 8 U.uK D.K j) := fun j => mK_ok (by norm_num) h.uK h.bK
  exact .cons ⟨mD_ok h.uC, k 0, rfl⟩ (.cons ⟨mD_ok h.uC, k 1, rfl⟩ (.cons ⟨mD_ok h.uC, k 2, rfl⟩ (.cons ⟨mD_ok h.uC, k 3, rfl⟩
    (.cons ⟨mD_ok (by norm_num), mD_ok (by norm_num), rfl⟩ (.cons ⟨mD_ok (by norm_num), mD_ok (by norm_num), rfl⟩ (.cons ⟨mD_ok (by norm_num), mD_ok (by norm_num), rfl⟩ .nil))))))
theorem pl_sym (D : Pn) (U : Un) : SymL (pl D U) := by
  have a : ∀ u X k, ∀ a b, dv 8 u X k b a = dv 8 u X k a b := fun u X k a b => by unfold dv de; rw [tm_comm]
  have b : ∀ X j, ∀ a b, kk 8 U.uK X j b a = kk 8 U.uK X j a b := fun X j a b => sum_congr rfl fun k _ => mul_comm _ _
  intro y hy
  simp only [pl, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ⟨a _ _ _, b _ _⟩ | exact ⟨a _ _ _, a _ _ _⟩
theorem qr_eq (Q a b c d : ℕ) : (qr Q a b c d : ℤ) = qe Q a b c d + off := by
  unfold qr qe
  cases (and (and (z7 a) (z7 b)) (and (z7 c) (z7 d)))
  · show ((off : ℕ) : ℤ) = of 0 + off; rw [of_eq]; simp
  · show ((slot 48 Q _ : ℕ) : ℤ) = rd 48 off Q _ + off; rw [rd_eq]; ring
theorem po_eq' (P a b c d : ℕ) : (po P a b c d : ℤ) = pt P a b c d + off := by
  unfold po pt
  cases (and (and (Nat.blt a 5) (Nat.blt b 5)) (and (Nat.blt c 5) (Nat.blt d 5)))
  · show ((off : ℕ) : ℤ) = of 0 + off; rw [of_eq]; simp
  · show ((slot 48 P _ : ℕ) : ℤ) = pe P a b c d + off; unfold pe; rw [rd_eq]; ring
theorem off_eq : (off : ℤ) = 2 ^ 47 := by unfold off; norm_num
theorem qp_abs (Q P a b c d : ℕ) : |qe Q a b c d - pt P a b c d| ≤ ((2 ^ 48 : ℕ) : ℤ) := by
  have r : ∀ X i, |rd 48 off X i| ≤ 2 ^ 47 := fun X i => by rw [rd_eq, off_eq]; exact lane_abs (u := 48) (by norm_num) X i
  have h1 : |qe Q a b c d| ≤ 2 ^ 47 := by
    unfold qe
    cases (and (and (z7 a) (z7 b)) (and (z7 c) (z7 d)))
    · show |of 0| ≤ _; rw [of_eq]; norm_num
    · exact r _ _
  have h2 : |pt P a b c d| ≤ 2 ^ 47 := by
    unfold pt
    cases (and (and (Nat.blt a 5) (Nat.blt b 5)) (and (Nat.blt c 5) (Nat.blt d 5)))
    · show |of 0| ≤ _; rw [of_eq]; norm_num
    · unfold pe; exact r _ _
  have := abs_sub (qe Q a b c d) (pt P a b c d)
  norm_num at h1 h2 ⊢; linarith
/-- the entries of the factor as functions of two symbols -/
noncomputable def lt (w n u : ℕ) (L : List ℕ) (x : ℝ) (k a b : ℕ) : ℝ := x * (lw w u L (rx n (min a b) (max a b)) k : ℝ)
theorem lt_comm (w n u : ℕ) (L : List ℕ) (x : ℝ) (k a b : ℕ) : lt w n u L x k b a = lt w n u L x k a b := by unfold lt; rw [min_comm, max_comm]
theorem lt_S3 {w n N u : ℕ} {L : List ℕ} {x : ℝ} {a b c d : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ d) : S3 (sq4 N (lt w n u L x)) a b c d = x ^ 2 * (g3v w n N u L a b c d : ℝ) := by
  have e : ∀ {a b c d : ℕ}, a ≤ b → c ≤ d → sq4 N (lt w n u L x) a b c d = x ^ 2 * (gg w N u L (rx n a b) (rx n c d) : ℝ) := fun {a b c d} p q => by
    unfold sq4 lt gg
    rw [min_eq_left p, max_eq_right p, min_eq_left q, max_eq_right q]; push_cast; rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  unfold S3 g3v
  rw [e h1 h3, e (h1.trans h2) (h2.trans h3), e ((h1.trans h2).trans h3) h2]; push_cast; ring
/-- **The polynomial of a pair.** The Gram matrix has the unit `2^-(40 + e)`, `e` even: `s² = 2^-(40 + e)`. -/
theorem pairV_form {D : Pn} {U : Un} (hU : UOk U) (h : pairV D U = true) {z : ℕ → ℝ} (z0 : z 0 = 1) {s : ℝ} (hs : s ^ 2 = 1 / (2 ^ 40 * 2 ^ U.e)) :
    6 * s ^ 2 * ((pl D U).map fun y => 2 ^ y.2.2 * (qz 8 y.1 z * qz 8 y.2.1 z)).sum - 2 ^ U.t * s ^ 2 * (∑ a ∈ range 8, |z a|) ^ 4 ≤
      ((rd 48 off D.Q 0 : ℝ) + 4 * rd 48 off D.Q 1 * z 7 + 6 * rd 48 off D.Q 2 * z 7 ^ 2 + 4 * rd 48 off D.Q 3 * z 7 ^ 3 + rd 48 off D.Q 4 * z 7 ^ 4) / 2 ^ 40 - T4 5 (fun a b c d => (pe D.P a b c d : ℝ)) z / 2 ^ 40 := by
  obtain ⟨t1, t2⟩ := and_iff.mp h
  obtain ⟨t3, t4⟩ := and_iff.mp t1
  obtain ⟨t5, t6⟩ := and_iff.mp t2
  have hL : LOk 128 36 U.uL D.L := ⟨by norm_num, hU.uL, hU.lL, beq_iff.mp t3, t4, hU.bL⟩
  have hM := pl_ok D hU
  have p40 : (0 : ℝ) < 2 ^ 40 := by positivity
  have pe' : (0 : ℝ) < 2 ^ U.e := by positivity
  have key : ∀ a b c d, a ≤ b → b ≤ c → c ≤ d → d < 8 → |2 ^ U.e * (qe D.Q a b c d - pt D.P a b c d) - g3v 128 8 36 U.uL D.L a b c d - m6s (pl D U) a b c d - 0| ≤ (2 : ℤ) ^ U.t := fun a b c d h1 h2 h3 h4 => by
    have hb : b < 8 := by omega
    have t := al_iff.mp (al_iff.mp t6 b hb) a (Nat.lt_succ_of_le h1)
    refine main_test (n := 8) (T := fun c d => qe D.Q a b c d - pt D.P a b c d) (Z := fun _ _ => 0) (B1 := 2 ^ 48) (B2 := 0) hL (by norm_num) (by have := hU.t; omega) (by norm_num) hM (fun c _ d _ => qp_abs _ _ _ _ _ _) (fun _ _ _ _ => by simp) t5 h1 hb ?_ t h2 h3 h4
    rw [show ∀ x : ℕ, Nat.shiftLeft x U.e = x * 2 ^ U.e from fun x => Nat.shiftLeft_eq _ _, show ∀ x : ℕ, Nat.shiftLeft x U.e = x * 2 ^ U.e from fun x => Nat.shiftLeft_eq _ _, V2_zero]
    simp only [Nat.add_eq, Nat.mul_eq]
    push_cast
    rw [tv_eq, tv_eq]
    have a1 : V2 128 8 (fun c d => if b ≤ c ∧ c ≤ d then qe D.Q a b c d - pt D.P a b c d else 0) =
        V2 128 8 (fun c d => if b ≤ c ∧ c ≤ d then (qr D.Q a b c d : ℤ) else 0) - V2 128 8 fun c d => if b ≤ c ∧ c ≤ d then (po D.P a b c d : ℤ) else 0 := by
      rw [V2_sub]; exact V2_congr fun c _ d _ => by
        split_ifs
        · rw [qr_eq, po_eq']; ring
        · simp
    rw [a1]
    norm_num
    ring
  have hT : Sym fun a b c d => 1 / 2 ^ 40 * ((qe D.Q a b c d : ℝ) - (pt D.P a b c d : ℝ)) := by
    have a := (qe_sym D.Q).sub (by rw [pt_ext]; exact ext_sym (pe_sym D.P) 5 fun a => a : Sym fun a b c d => (pt D.P a b c d : ℝ))
    exact ⟨fun x y u v => congrArg _ (a.s1 x y u v), fun x y u v => congrArg _ (a.s2 x y u v), fun x y u v => congrArg _ (a.s3 x y u v)⟩
  have c := cert_sq (n := 8) (N := 36) (l := lt 128 8 U.uL D.L s) (Q := Ql (ql (s ^ 2) (pl D U))) (R := fun _ _ _ _ => 0) (η := 2 ^ U.t * s ^ 2) (z := z) (r := 0) (q := T4 8 (Ql (ql (s ^ 2) (pl D U))) z)
    (fun k a b => lt_comm _ _ _ _ _ k a b) hT (Ql_pai (ql_sym (pl_sym D U))) ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩ (fun a b c d h1 h2 h3 h4 => ?_) le_rfl (by unfold T4; simp)
  · rw [ql_val, add_zero] at c
    refine le_trans (le_of_eq (by ring)) (c.trans (le_of_eq ?_))
    rw [T4_smul, show (fun a b c d => (qe D.Q a b c d : ℝ) - (pt D.P a b c d : ℝ)) = fun a b c d => (qe D.Q a b c d : ℝ) + -1 * (pt D.P a b c d : ℝ) from by funext a b c d; ring,
      T4_add (fun a b c d => (qe D.Q a b c d : ℝ)) fun a b c d => -1 * (pt D.P a b c d : ℝ), T4_smul, qe_ext, pt_ext, T4_ext emb7, T4_ext emb5]
    have e : T4 2 (fun a b c d => (rd 48 off D.Q (a + b + (c + d)) : ℝ)) (fun x => z (7 * x)) =
        (rd 48 off D.Q 0 : ℝ) + 4 * rd 48 off D.Q 1 * z 7 + 6 * rd 48 off D.Q 2 * z 7 ^ 2 + 4 * rd 48 off D.Q 3 * z 7 ^ 3 + rd 48 off D.Q 4 * z 7 ^ 4 := by
      unfold T4; simp only [sum_range_succ, range_zero, sum_empty, zero_add, mul_zero, mul_one, z0, one_mul]; norm_num; ring
    rw [e]; ring
  · have k := key a b c d h1 h2 h3 h4
    have k' : |((2 ^ U.e * (qe D.Q a b c d - pt D.P a b c d) - g3v 128 8 36 U.uL D.L a b c d - m6s (pl D U) a b c d - 0 : ℤ) : ℝ)| ≤ 2 ^ U.t := by exact_mod_cast k
    have e : 1 / 2 ^ 40 * ((qe D.Q a b c d : ℝ) - (pt D.P a b c d : ℝ)) - (S3 (sq4 36 (lt 128 8 U.uL D.L s)) a b c d + S3 (Ql (ql (s ^ 2) (pl D U))) a b c d + 0) =
        s ^ 2 * ((2 ^ U.e * (qe D.Q a b c d - pt D.P a b c d) - g3v 128 8 36 U.uL D.L a b c d - m6s (pl D U) a b c d - 0 : ℤ) : ℝ) := by
      rw [lt_S3 h1 h2 h3, ql_m6 _ (pl_sym D U)]; push_cast
      have : 1 / 2 ^ 40 = s ^ 2 * 2 ^ U.e := by rw [hs]; field_simp
      rw [this]; ring
    show |1 / 2 ^ 40 * ((qe D.Q a b c d : ℝ) - (pt D.P a b c d : ℝ)) - (S3 (sq4 36 (lt 128 8 U.uL D.L s)) a b c d + S3 (Ql (ql (s ^ 2) (pl D U))) a b c d + 0)| ≤ _
    rw [e, abs_mul, abs_of_nonneg (sq_nonneg s), mul_comm]
    exact mul_le_mul_of_nonneg_right k' (sq_nonneg s)
end CAP.Quartic.V
