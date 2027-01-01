module

public import CAP.Quartic.Kernel
public import CAP.Quartic.Form
public import CAP.Slab.Read
public import CAP.PSD.DirectSound

/-!
# Soundness of the tests of a quartic certificate

* `dfK_sound`: a matrix that passes the test of definiteness has a nonnegative form,
* `pair_sound`: the polynomial of a pair lies below the polynomial in the distance, up to the products of the conditions with their multipliers,
* `glob_sound`: the sum of the polynomials of all pairs is larger than the bound.
-/

@[expose] public section
namespace CAP.Quartic.K
open Finset CAP CAP.Slab.K CAP.Quartic

theorem frI_eq {α : Type} (x : ℤ) (F : ℤ → α) : frI x F = F x := by cases x <;> exact PSD.Direct.frcN_eq _ _
theorem al4_iff {n : ℕ} {f : ℕ → ℕ → ℕ → ℕ → Bool} (h : al4 n f = true) {a b c d : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ d) (h4 : d < n) : f a b c d = true :=
  al_iff.mp (al_iff.mp (al_iff.mp (al_iff.mp h d h4) c (Nat.lt_succ_of_le h3)) b (Nat.lt_succ_of_le h2)) a (Nat.lt_succ_of_le h1)
theorem sl_eq (k : ℕ) (x : ℤ) : sl k x = 2 ^ k * x := by unfold sl; rw [im_eq, of_eq]; push_cast [Nat.pow_eq]; rfl
/-- the lane of a pair -/
theorem tr_mm (a b : ℕ) : (cond (Nat.ble a b) (tr a b) (tr b a)) = tr (min a b) (max a b) := by
  rcases le_total a b with h | h
  · rw [Nat.ble_eq_true_of_le h, min_eq_left h, max_eq_right h]; rfl
  · rcases h.eq_or_lt with rfl | h'
    · rw [Nat.ble_eq_true_of_le le_rfl, min_self, max_self]; rfl
    · rw [show Nat.ble a b = false from by rw [← Bool.not_eq_true, ble_iff]; omega, min_eq_right h, max_eq_left h]; rfl
theorem mx_comm (X n k a b : ℕ) : mx X n k b a = mx X n k a b := by unfold mx; rw [tr_mm, tr_mm, min_comm, max_comm]
theorem m6_eq (A B : ℕ → ℕ → ℤ) (a b c d : ℕ) : m6 A B a b c d = A a b * B c d + B a b * A c d + (A a c * B b d + B a c * A b d) + (A a d * B b c + B a d * A b c) := by
  unfold m6; simp only [ia_eq, im_eq]

/-! ### Definite matrices -/
theorem dfK_sound {P : PSD.Direct.Par} {h : ℕ} {e : ℕ → ℕ → ℤ} (t : dfK P h e = true) (v : ℕ → ℝ) :
    0 ≤ ∑ p ∈ range P.n, ∑ q ∈ range P.n, (e (min p q) (max p q) : ℝ) * v p * v q := by
  unfold dfK at t
  rw [PSD.Direct.frcN_eq] at t
  generalize pck P.n P.w h P.z e = A at t
  obtain ⟨t1, t2⟩ := and_iff.mp t
  have b := PSD.Direct.pd_sound t2 v
  have en : ∀ p < P.n, ∀ q < P.n, (PSD.Direct.ent P A p q : ℝ) = 2 ^ h * (e (min p q) (max p q) : ℝ) := fun p hp q hq => by
    have := al_iff.mp (al_iff.mp t1 (max p q) (max_lt hp hq)) (min p q) (Nat.lt_succ_of_le min_le_max)
    obtain ⟨x1, x2⟩ := and_iff.mp this
    have x2 := beq_iff.mp x2
    have y : (0 : ℤ) ≤ 2 ^ h * e (min p q) (max p q) + 2 ^ P.z := by
      rw [ia_eq, sl_eq, of_eq] at x1
      push_cast [Nat.pow_eq] at x1
      revert x1
      generalize 2 ^ h * e (min p q) (max p q) + 2 ^ P.z = w
      intro x1
      cases w with
      | ofNat m => exact Int.natCast_nonneg m
      | negSucc m => exact absurd x1 Bool.false_ne_true
    have z : ((slot P.w A (P.n * min p q + max p q) : ℕ) : ℤ) = 2 ^ h * e (min p q) (max p q) + 2 ^ P.z := by
      have x2 : slot P.w A (P.n * min p q + max p q) = lne h P.z (e (min p q) (max p q)) := x2
      rw [x2]; unfold lne
      rw [ab_eq, ia_eq, sl_eq, of_eq]; push_cast [Nat.pow_eq]
      exact abs_of_nonneg y
    unfold PSD.Direct.ent
    rw [z]; push_cast; ring
  have c : ∑ p ∈ range P.n, ∑ q ∈ range P.n, (PSD.Direct.ent P A p q : ℝ) * v p * v q = 2 ^ h * ∑ p ∈ range P.n, ∑ q ∈ range P.n, (e (min p q) (max p q) : ℝ) * v p * v q := by
    rw [mul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [mul_sum]
    exact sum_congr rfl fun q hq => by rw [en p (mem_range.mp hp) q (mem_range.mp hq)]; ring
  rw [c] at b
  have := (mul_nonneg (by positivity) (sum_nonneg fun i _ => sq_nonneg _)).trans b
  exact nonneg_of_mul_nonneg_right this (by positivity)

/-- a multiplier is zero or definite -/
theorem orK_sound {P : PSD.Direct.Par} {h : ℕ} {e : ℕ → ℕ → ℤ} (t : orK P h e = true) (v : ℕ → ℝ) :
    0 ≤ ∑ p ∈ range P.n, ∑ q ∈ range P.n, (e (min p q) (max p q) : ℝ) * v p * v q := by
  rcases Bool.or_eq_true_iff.mp t with t | t
  · refine le_of_eq (Eq.symm (sum_eq_zero fun p hp => sum_eq_zero fun q hq => ?_))
    have hp := mem_range.mp hp
    have hq := mem_range.mp hq
    have := beq_iff.mp (al_iff.mp (al_iff.mp t (max p q) (max_lt hp hq)) (min p q) (Nat.lt_succ_of_le min_le_max))
    rw [ab_eq] at this
    rw [Int.natAbs_eq_zero.mp this]; simp
  · exact dfK_sound t v

/-! ### Sums of products -/
/-- the sum of the products of a list of pairs of matrices -/
noncomputable def Ql (l : List ((ℕ → ℕ → ℝ) × (ℕ → ℕ → ℝ))) (a b c d : ℕ) : ℝ := (l.map fun x => pr x.1 x.2 a b c d).sum
theorem Ql_pai {l : List ((ℕ → ℕ → ℝ) × (ℕ → ℕ → ℝ))} (h : ∀ x ∈ l, (∀ a b, x.1 b a = x.1 a b) ∧ ∀ a b, x.2 b a = x.2 a b) : Pai (Ql l) := by
  induction l with
  | nil => exact ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  | cons x l ih =>
    have a := h x List.mem_cons_self
    have := (pr_pai a.1 a.2).add (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
    exact this
theorem Ql_val (n : ℕ) (l : List ((ℕ → ℕ → ℝ) × (ℕ → ℕ → ℝ))) (z : ℕ → ℝ) : T4 n (Ql l) z = (l.map fun x => T2 n x.1 z * T2 n x.2 z).sum := by
  induction l with
  | nil => unfold T4 Ql; simp
  | cons x l ih =>
    have : Ql (x :: l) = fun a b c d => pr x.1 x.2 a b c d + Ql l a b c d := by funext a b c d; unfold Ql; rw [List.map_cons, List.sum_cons]
    rw [this, T4_add, ih, T4_pr, List.map_cons, List.sum_cons]
theorem Ql_S3 (l : List ((ℕ → ℕ → ℝ) × (ℕ → ℕ → ℝ))) (a b c d : ℕ) : S3 (Ql l) a b c d = (l.map fun x => S3 (pr x.1 x.2) a b c d).sum := by
  induction l with
  | nil => unfold S3 Ql; simp
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, ← ih]; unfold S3 Ql; simp only [List.map_cons, List.sum_cons]; ring
/-- the symmetrised product of integer matrices, the second one scaled -/
theorem S3_pr (A B : ℕ → ℕ → ℤ) (hA : ∀ a b, A b a = A a b) (hB : ∀ a b, B b a = B a b) (x : ℝ) (a b c d : ℕ) :
    S3 (pr (fun a b => (A a b : ℝ)) fun a b => 2 * x * (B a b : ℝ)) a b c d = x * (m6 A B a b c d : ℝ) := by
  rw [m6_eq]; unfold S3 pr; push_cast; ring

/-! ### The pairs -/
theorem tr_ix {a b : ℕ} (h : a ≤ b) : tr a b = ix a b := by
  unfold tr ix; rw [max_eq_right h, min_eq_left h]; rfl
theorem mx_mm (X n k p q : ℕ) : mx X n k (min p q) (max p q) = mx X n k p q := by
  unfold mx; rw [tr_mm, tr_mm, min_eq_left min_le_max, max_eq_right min_le_max]
/-- the conditions and multipliers from the number `k` on, with the factors `2^u / 2^71` -/
noncomputable def pl (D : Pair) (u : List ℕ) (k : ℕ) : List ((ℕ → ℕ → ℝ) × (ℕ → ℕ → ℝ)) :=
  List.rec (motive := fun _ => ℕ → _) (fun _ => []) (fun s _ r k => (fun a b => (mx D.C 8 k a b : ℝ), fun a b => 2 * (2 ^ s / 2 ^ 71) * (mx D.S 8 k a b : ℝ)) :: r (k + 1)) u k
theorem pl_sym (D : Pair) : ∀ (u : List ℕ) (k : ℕ), ∀ x ∈ pl D u k, (∀ a b, x.1 b a = x.1 a b) ∧ ∀ a b, x.2 b a = x.2 a b
  | [], _ => fun x h => absurd h List.not_mem_nil
  | s :: u, k => fun x h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨fun a b => by show (mx D.C 8 k b a : ℝ) = (mx D.C 8 k a b : ℝ); rw [mx_comm], fun a b => by show 2 * (2 ^ s / 2 ^ 71) * (mx D.S 8 k b a : ℝ) = _; rw [mx_comm]⟩
    · exact pl_sym D u (k + 1) x h
theorem pl_m6 (D : Pair) (a b c d : ℕ) : ∀ (u : List ℕ) (k : ℕ),
    ((List.rec (motive := fun _ => ℕ → ℤ) (fun _ => of 0) (fun s _ r k => ia (sl s (m6 (mx D.C 8 k) (mx D.S 8 k) a b c d)) (r (Nat.succ k))) u k : ℤ) : ℝ) =
      2 ^ 71 * ((pl D u k).map fun x => S3 (pr x.1 x.2) a b c d).sum
  | [], _ => by show ((of 0 : ℤ) : ℝ) = 2 ^ 71 * (List.map _ []).sum; rw [of_eq]; simp
  | s :: u, k => by
    show ((ia (sl s (m6 (mx D.C 8 k) (mx D.S 8 k) a b c d)) (List.rec (motive := fun _ => ℕ → ℤ) (fun _ => of 0) (fun s _ r k => ia (sl s (m6 (mx D.C 8 k) (mx D.S 8 k) a b c d)) (r (Nat.succ k))) u (k + 1)) : ℤ) : ℝ) =
      2 ^ 71 * (List.map (fun x => S3 (pr x.1 x.2) a b c d) ((fun a b => (mx D.C 8 k a b : ℝ), fun a b => 2 * (2 ^ s / 2 ^ 71) * (mx D.S 8 k a b : ℝ)) :: pl D u (k + 1))).sum
    rw [ia_eq, sl_eq, List.map_cons, List.sum_cons, Int.cast_add, pl_m6 D a b c d u (k + 1), S3_pr _ _ (mx_comm D.C 8 k) (mx_comm D.S 8 k)]
    push_cast; ring
/-- the coefficients of both polynomials do not depend on the order -/
theorem qe_sym (Q : ℕ) : Sym fun a b c d => (qe Q a b c d : ℝ) := by
  refine ⟨fun a b c d => ?_, fun a b c d => ?_, fun a b c d => ?_⟩ <;> unfold qe
  · rw [show Nat.add (c7 b) (c7 a) = Nat.add (c7 a) (c7 b) from Nat.add_comm _ _, Bool.and_comm (z7 b) (z7 a)]
  · have e1 : Nat.add (Nat.add (c7 a) (c7 c)) (Nat.add (c7 b) (c7 d)) = Nat.add (Nat.add (c7 a) (c7 b)) (Nat.add (c7 c) (c7 d)) := by show c7 a + c7 c + (c7 b + c7 d) = c7 a + c7 b + (c7 c + c7 d); omega
    have e2 : (z7 a && z7 c && (z7 b && z7 d)) = (z7 a && z7 b && (z7 c && z7 d)) := by cases z7 a <;> cases z7 b <;> cases z7 c <;> cases z7 d <;> rfl
    rw [e1]; exact congrArg _ (congrArg (fun b => cond b _ _) e2)
  · rw [show Nat.add (c7 d) (c7 c) = Nat.add (c7 c) (c7 d) from Nat.add_comm _ _, Bool.and_comm (z7 d) (z7 c)]
theorem pe_s1 (P a b c d : ℕ) : pe P b a c d = pe P a b c d := by unfold pe; rw [show Nat.add (om b) (om a) = Nat.add (om a) (om b) from Nat.add_comm _ _]
theorem pe_s2 (P a b c d : ℕ) : pe P a c b d = pe P a b c d := by
  unfold pe; rw [show Nat.add (Nat.add (om a) (om c)) (Nat.add (om b) (om d)) = Nat.add (Nat.add (om a) (om b)) (Nat.add (om c) (om d)) from by show om a + om c + (om b + om d) = om a + om b + (om c + om d); omega]
theorem pe_s3 (P a b c d : ℕ) : pe P a b d c = pe P a b c d := by unfold pe; rw [show Nat.add (om d) (om c) = Nat.add (om c) (om d) from Nat.add_comm _ _]
theorem pe_sym (P : ℕ) : Sym fun a b c d => (pe P a b c d : ℝ) := ⟨fun a b c d => by rw [pe_s1], fun a b c d => by rw [pe_s2], fun a b c d => by rw [pe_s3]⟩
theorem cond4 (x y u v : ℕ) (s t : ℤ) : (cond (and (and (Nat.blt x 5) (Nat.blt y 5)) (and (Nat.blt u 5) (Nat.blt v 5))) s t) = if x < 5 ∧ y < 5 ∧ u < 5 ∧ v < 5 then s else t := by
  have e : ∀ x : ℕ, Nat.blt x 5 = decide (x < 5) := fun x => by
    by_cases h : x < 5
    · rw [decide_eq_true h]; exact blt_iff.mpr h
    · rw [decide_eq_false h, ← Bool.not_eq_true]; exact fun q => h (blt_iff.mp q)
  rw [e, e, e, e]
  by_cases h : x < 5 ∧ y < 5 ∧ u < 5 ∧ v < 5
  · rw [if_pos h, decide_eq_true h.1, decide_eq_true h.2.1, decide_eq_true h.2.2.1, decide_eq_true h.2.2.2]; rfl
  · rw [if_neg h]
    by_cases h1 : x < 5
    · by_cases h2 : y < 5
      · by_cases h3 : u < 5
        · rw [decide_eq_false fun h4 => h ⟨h1, h2, h3, h4⟩]; simp
        · rw [decide_eq_false h3]; simp
      · rw [decide_eq_false h2]; simp
    · rw [decide_eq_false h1]; simp
theorem pt_ext (P : ℕ) : (fun a b c d => (pt P a b c d : ℝ)) = ext 5 (fun a => a) fun a b c d => (pe P a b c d : ℝ) := by
  funext a b c d; unfold pt ext; rw [cond4]; split_ifs with h
  · rfl
  · rw [of_eq]; simp
/-- the names of the symbols `1` and `s` -/
def l7 (a : ℕ) : ℕ := if a = 0 then 0 else if a = 7 then 1 else 2
theorem qe_ext (Q : ℕ) : (fun a b c d => (qe Q a b c d : ℝ)) = ext 2 l7 fun a b c d => (rd 48 off Q (a + b + (c + d)) : ℝ) := by
  have z : ∀ x, z7 x = decide (l7 x < 2) := fun x => by
    unfold z7 l7
    by_cases h : x = 0
    · subst h; rfl
    · by_cases h' : x = 7
      · subst h'; rfl
      · rw [if_neg h, if_neg h', show Nat.beq x 0 = false from by rw [← Bool.not_eq_true]; exact fun q => h (beq_iff.mp q), show Nat.beq x 7 = false from by rw [← Bool.not_eq_true]; exact fun q => h' (beq_iff.mp q)]; rfl
  have c : ∀ x, l7 x < 2 → c7 x = l7 x := fun x => by
    unfold c7 l7
    by_cases h : x = 0
    · subst h; intro; rfl
    · by_cases h' : x = 7
      · subst h'; intro; rfl
      · rw [if_neg h, if_neg h']; intro q; exact absurd q (lt_irrefl 2)
  funext a b c' d; unfold qe ext; rw [z, z, z, z]
  by_cases h : l7 a < 2 ∧ l7 b < 2 ∧ l7 c' < 2 ∧ l7 d < 2
  · rw [if_pos h, decide_eq_true h.1, decide_eq_true h.2.1, decide_eq_true h.2.2.1, decide_eq_true h.2.2.2, c a h.1, c b h.2.1, c c' h.2.2.1, c d h.2.2.2]; rfl
  · rw [if_neg h]
    have : (decide (l7 a < 2) && decide (l7 b < 2) && (decide (l7 c' < 2) && decide (l7 d < 2))) = false := by
      rw [← Bool.not_eq_true]; intro q
      simp only [Bool.and_eq_true, decide_eq_true_eq] at q
      exact h ⟨q.1.1, q.1.2, q.2.1, q.2.2⟩
    have e : (cond (and (and (decide (l7 a < 2)) (decide (l7 b < 2))) (and (decide (l7 c' < 2)) (decide (l7 d < 2)))) (rd 48 off Q (Nat.add (Nat.add (c7 a) (c7 b)) (Nat.add (c7 c') (c7 d)))) (of 0)) = of 0 := by
      rw [show (and (and (decide (l7 a < 2)) (decide (l7 b < 2))) (and (decide (l7 c' < 2)) (decide (l7 d < 2)))) = false from this]; rfl
    rw [e, of_eq]; simp
theorem emb7 : Emb 2 8 (fun x => 7 * x) l7 where
  lt x hx := by omega
  lg x hx := by interval_cases x <;> rfl
  gl a ha h := by unfold l7 at h ⊢; split_ifs at h ⊢ with h1 h2 <;> omega
theorem emb5 : Emb 5 8 (fun x => x) fun a => a := ⟨fun _ h => by omega, fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- **The polynomial of a pair.** The polynomial in the distance minus three times `P` is at least three times the sum of the products of the conditions with their multipliers. -/
theorem pair_form {D : Pair} {u : List ℕ} {tol : ℕ} (h : pairK D u tol = true) (hG : ∀ v : ℕ → ℝ, 0 ≤ ∑ p ∈ range 36, ∑ q ∈ range 36, (mx D.G 36 0 (min p q) (max p q) : ℝ) * v p * v q) {z : ℕ → ℝ}
    (z0 : z 0 = 1) : 3 * ((pl D u 0).map fun x => T2 8 x.1 z * T2 8 x.2 z).sum - tol / 2 ^ 71 * (∑ a ∈ range 8, |z a|) ^ 4 ≤
      ((rd 48 off D.Q 0 : ℝ) + 4 * rd 48 off D.Q 1 * z 7 + 6 * rd 48 off D.Q 2 * z 7 ^ 2 + 4 * rd 48 off D.Q 3 * z 7 ^ 3 + rd 48 off D.Q 4 * z 7 ^ 4) / 2 ^ 40 - T4 5 (fun a b c d => (pe D.P a b c d : ℝ)) z / 2 ^ 40 := by
  let g : ℕ → ℕ → ℝ := fun p q => (mx D.G 36 0 p q : ℝ) / 2 ^ 40
  have hT : Sym fun a b c d => 1 / 2 ^ 40 * ((qe D.Q a b c d : ℝ) - (pt D.P a b c d : ℝ)) := by
    have a := (qe_sym D.Q).sub (by rw [pt_ext]; exact ext_sym (pe_sym D.P) 5 fun a => a : Sym fun a b c d => (pt D.P a b c d : ℝ))
    exact ⟨fun x y u v => congrArg _ (a.s1 x y u v), fun x y u v => congrArg _ (a.s2 x y u v), fun x y u v => congrArg _ (a.s3 x y u v)⟩
  have key := cert (n := 8) (N := 36) (g := g) (Q := Ql (pl D u 0)) (R := fun _ _ _ _ => 0) (η := tol / 2 ^ 71) (z := z) (r := 0) (q := T4 8 (Ql (pl D u 0)) z)
    (by decide) (fun p q => by show (mx D.G 36 0 q p : ℝ) / 2 ^ 40 = _; rw [mx_comm]) (fun v => ?_) hT (Ql_pai (pl_sym D u 0)) ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩ (fun a b c d h1 h2 h3 h4 => ?_) le_rfl (by unfold T4; simp)
  · rw [Ql_val, add_zero] at key
    refine key.trans (le_of_eq ?_)
    rw [T4_smul, show (fun a b c d => (qe D.Q a b c d : ℝ) - (pt D.P a b c d : ℝ)) = fun a b c d => (qe D.Q a b c d : ℝ) + -1 * (pt D.P a b c d : ℝ) from by funext a b c d; ring,
      T4_add (fun a b c d => (qe D.Q a b c d : ℝ)) fun a b c d => -1 * (pt D.P a b c d : ℝ), T4_smul, qe_ext, pt_ext, T4_ext emb7, T4_ext emb5]
    have e : T4 2 (fun a b c d => (rd 48 off D.Q (a + b + (c + d)) : ℝ)) (fun x => z (7 * x)) =
        (rd 48 off D.Q 0 : ℝ) + 4 * rd 48 off D.Q 1 * z 7 + 6 * rd 48 off D.Q 2 * z 7 ^ 2 + 4 * rd 48 off D.Q 3 * z 7 ^ 3 + rd 48 off D.Q 4 * z 7 ^ 4 := by
      unfold T4; simp only [sum_range_succ, range_zero, sum_empty, zero_add, mul_zero, mul_one, z0, one_mul]; norm_num; ring
    rw [e]; ring
  · have e : ∑ p ∈ range 36, ∑ q ∈ range 36, g p q * v p * v q = 1 / 2 ^ 40 * ∑ p ∈ range 36, ∑ q ∈ range 36, (mx D.G 36 0 (min p q) (max p q) : ℝ) * v p * v q := by
      rw [mul_sum]; refine sum_congr rfl fun p _ => ?_
      rw [mul_sum]; refine sum_congr rfl fun q _ => ?_
      rw [mx_mm]; ring
    rw [e]; exact mul_nonneg (by positivity) (hG v)
  · have t := al4_iff h h1 h2 h3 h4
    have t := ble_iff.mp t
    have t' : |(pres D u a b c d : ℝ)| ≤ tol := by
      have : |pres D u a b c d| ≤ (tol : ℤ) := by rw [ab_eq] at t; rw [← Int.natCast_natAbs]; exact_mod_cast t
      exact_mod_cast this
    have e : (1 / 2 ^ 40 * ((qe D.Q a b c d : ℝ) - (pt D.P a b c d : ℝ)) - (S3 (gm g) a b c d + S3 (Ql (pl D u 0)) a b c d + 0)) = (pres D u a b c d : ℝ) / 2 ^ 71 := by
      have m := pl_m6 D a b c d u 0
      unfold pres
      rw [is_eq, sl_eq, is_eq, is_eq, ia_eq, ia_eq, Int.cast_sub, m, Ql_S3, tr_ix h1, tr_ix h3, tr_ix (h1.trans h2), tr_ix (h2.trans h3), tr_ix ((h1.trans h2).trans h3), tr_ix h2]
      unfold S3 gm g
      push_cast; ring
    show |1 / 2 ^ 40 * ((qe D.Q a b c d : ℝ) - (pt D.P a b c d : ℝ)) - (S3 (gm g) a b c d + S3 (Ql (pl D u 0)) a b c d + 0)| ≤ _
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 71)]
    exact div_le_div_of_nonneg_right t' (by positivity)
end CAP.Quartic.K
