module

public import CAP.Quartic.VecGlobSound

/-! # The inequality for all points -/

@[expose] public section
namespace CAP.Quartic.V
open Finset CAP CAP.Slab.K CAP.Quartic.K CAP.Quartic

/-- the conditions as integer matrices -/
noncomputable def gl (D : Gn) (U : Ug) : ℕ → List Cd
  | 0 => []
  | k + 1 => (dv 39 U.uX D.X k, kk 39 U.uK D.K k, slot 8 U.s k) :: gl D U k
/-- the numbers of bits are as they should be -/
structure GOk (U : Ug) : Prop where
  uL : 0 < U.uL
  uK : 0 < U.uK
  uX : 0 < U.uX
  uA : 0 < U.uA
  uC : 0 < U.uC
  lL : U.uL ≤ 96
  bL : 4 * (780 * (2 ^ (U.uL - 1) * 2 ^ (U.uL - 1))) < 2 ^ 96
  bK : 2 * (39 * (2 ^ (U.uK - 1) * 2 ^ (U.uK - 1))) < 2 ^ 96
section
variable {D : Gn} {U : Ug}
theorem gl_ok (h : GOk U) : List.Forall₂ (COk 96 39) (gM D U) (gl D U D.nc) := by
  unfold gM
  generalize D.nc = n
  induction n with
  | zero => exact .nil
  | succ n ih => exact .cons ⟨mD_ok h.uX, mK_ok (by norm_num) h.uK h.bK, rfl⟩ ih
theorem gl_sym : ∀ n, SymL (gl D U n)
  | 0 => fun _ h => absurd h List.not_mem_nil
  | n + 1 => fun y hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨fun a b => by show dv 39 U.uX D.X n b a = dv 39 U.uX D.X n a b; unfold dv de; rw [tm_comm], fun a b => by show kk 39 U.uK D.K n b a = kk 39 U.uK D.K n a b; exact sum_congr rfl fun k _ => mul_comm _ _⟩
    · exact gl_sym n y hy
/-- the cubic form for unordered indices -/
noncomputable def cS (D : Gn) (U : Ug) (k a b c : ℕ) : ℝ := ((slot U.uC D.C (10660 * k + i3s a b c) : ℤ) - 2 ^ (U.uC - 1) : ℤ)
/-- the values of the linear and of the cubic form number `k` -/
noncomputable def l1 (D : Gn) (U : Ug) (k : ℕ) (z : ℕ → ℝ) : ℝ := ∑ a ∈ range 39, (lA D U k a : ℝ) * z a
noncomputable def l3 (D : Gn) (U : Ug) (k : ℕ) (z : ℕ → ℝ) : ℝ := ∑ b ∈ range 39, ∑ c ∈ range 39, ∑ d ∈ range 39, cS D U k b c d * (z b * z c * z d)
/-- the test covers the second indices `lo ≤ b < hi` -/
def Cv (D : Gn) (U : Ug) (lo hi : ℕ) : Prop := ∀ a b c d, a ≤ b → b ≤ c → c ≤ d → d < 39 → lo ≤ b → b < hi →
  |2 ^ U.e * tT D a b c d - g3v 96 39 780 U.uL D.L a b c d - m6s (gl D U D.nc) a b c d - ∑ k ∈ range 3, lz D U k a b c d| ≤ (2 : ℤ) ^ U.t
theorem Cv.join {lo mi hi : ℕ} (h : Cv D U lo mi) (h' : Cv D U mi hi) : Cv D U lo hi := fun a b c d h1 h2 h3 h4 h5 h6 => by
  rcases lt_or_ge b mi with x | x
  · exact h a b c d h1 h2 h3 h4 h5 x
  · exact h' a b c d h1 h2 h3 h4 x h6
theorem globB_ok (hU : GOk U) (h : globB D U = true) : LOk 96 780 U.uL D.L ∧ U.t < 90 ∧ bdK 96 U.e (171 * off + D.E) 780 U.uL (gM D U) (12 * (hf U.uA * hf U.uC)) = true := by
  obtain ⟨t1, t2⟩ := and_iff.mp h
  obtain ⟨t3, t4⟩ := and_iff.mp t1
  obtain ⟨t5, t6⟩ := and_iff.mp t2
  exact ⟨⟨by norm_num, hU.uL, hU.lL, beq_iff.mp t3, t4, hU.bL⟩, blt_iff.mp t5, t6⟩
/-- the arithmetic of the test -/
theorem test_arith {t1 t2 K s cm lm o y0 E g cp lp e x y : ℕ} {v z k E' : ℤ} (h : (t1 : ℤ) - (o * y0 + E') = v) (hz : (lp : ℤ) - lm = z) (hK : (K : ℤ) = k) (hx : x = t1 * 2 ^ e) (hy : y = t2 * 2 ^ e)
    (ht : t2 = Nat.add (Nat.mul o y0) E) (hE : (E : ℤ) = E') :
    ((Nat.add (Nat.add (Nat.add x (Nat.mul (Nat.mul 3 K) s)) cm) lm : ℕ) : ℤ) - ((Nat.add (Nat.add (Nat.add y g) cp) lp : ℕ) : ℤ) = 2 ^ e * v + 3 * k * s - g - (cp - cm) - z := by
  subst hx hy ht hK
  rw [← h, ← hz, ← hE]
  show ((t1 * 2 ^ e + 3 * K * s + cm + lm : ℕ) : ℤ) - (((o * y0 + E) * 2 ^ e + g + cp + lp : ℕ) : ℤ) = _
  push_cast; ring
theorem globV_sound (hU : GOk U) (hB : globB D U = true) {lo m : ℕ} (hm : lo + m ≤ 39) (h : globV D U lo m = true) : Cv D U lo (lo + m) := fun a b c d h1 h2 h3 h4 h5 h6 => by
  obtain ⟨hL, ht, hb⟩ := globB_ok hU hB
  have t := al_iff.mp h (b - lo) (by omega)
  rw [frc_eq, show Nat.add lo (b - lo) = b by show lo + (b - lo) = b; omega] at t
  have t := al_iff.mp t a (Nat.lt_succ_of_le h1)
  have hb39 : b < 39 := by omega
  refine main_test (n := 39) (T := fun c d => tT D a b c d) (Z := fun c d => ∑ k ∈ range 3, lz D U k a b c d) (B1 := 171 * off + D.E) (B2 := 12 * (hf U.uA * hf U.uC)) hL (by norm_num) (by omega) (by norm_num)
    (gl_ok hU) (fun c _ d _ => tT_abs a b c d) (fun c _ d _ => ?_) hb h1 hb39 ?_ t h2 h3 h4
  · have := lz_abs (D := D) hU.uA hU.uC a b c d
    refine this.trans (le_of_eq ?_)
    push_cast; rw [hf_eq, hf_eq]
  · refine test_arith (tP_tO h1 hb39) (lp_lm hb39) (K := Nat.pow 2 94) ?_ (show Nat.shiftLeft (tP D.P a b) U.e = tP D.P a b * 2 ^ U.e from Nat.shiftLeft_eq _ _)
      (show Nat.shiftLeft (Nat.add (Nat.mul off (tO a b)) (cond (Nat.beq b 0) D.E 0)) U.e = Nat.add (Nat.mul off (tO a b)) (cond (Nat.beq b 0) D.E 0) * 2 ^ U.e from Nat.shiftLeft_eq _ _) rfl ?_
    · show ((2 ^ 94 : ℕ) : ℤ) = 2 ^ (96 - 2); push_cast
    · rw [cond_beq]; split_ifs <;> simp

/-- **The sum of the polynomials of all pairs.** -/
theorem globV_form (hc : Cv D U 0 39) {z : ℕ → ℝ} (z0 : z 0 = 1) {s : ℝ} (hs : s ^ 2 = 1 / (2 ^ 40 * 2 ^ U.e)) :
    6 * s ^ 2 * ((gl D U D.nc).map fun y => 2 ^ y.2.2 * (qz 39 y.1 z * qz 39 y.2.1 z)).sum + 4 * s ^ 2 * ∑ k ∈ range 3, l1 D U k z * l3 D U k z - 2 ^ U.t * s ^ 2 * (∑ a ∈ range 39, |z a|) ^ 4 ≤
      (∑ j ∈ range 19, ∑ i ∈ range j, T4 5 (fun a b c d => (pe (pn D.P i j) a b c d : ℝ)) (fun x => z (gn i j x)) - D.E) / 2 ^ 40 := by
  let T : ℕ → ℕ → ℕ → ℕ → ℝ := fun a b c d => 1 / 2 ^ 40 * (∑ j ∈ range 19, ∑ i ∈ range j, (ex D.P i j a b c d : ℝ) + -(D.E : ℝ) * if a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 then 1 else 0)
  let R : ℕ → ℕ → ℕ → ℕ → ℝ := fun a b c d => ∑ k ∈ range 3, s ^ 2 * lc (fun a => (lA D U k a : ℝ)) (cS D U k) a b c d
  have exS : ∀ i j, Sym fun a b c d => (ex D.P i j a b c d : ℝ) := fun i j => by rw [ex_ext]; exact ext_sym (pe_sym _) 5 _
  have hT : Sym T := by
    refine ⟨fun a b c d => ?_, fun a b c d => ?_, fun a b c d => ?_⟩
    · show 1 / 2 ^ 40 * (∑ j ∈ range 19, ∑ i ∈ range j, (ex D.P i j b a c d : ℝ) + -(D.E : ℝ) * if b = 0 ∧ a = 0 ∧ c = 0 ∧ d = 0 then 1 else 0) = _
      rw [sum_congr rfl fun j _ => sum_congr rfl fun i _ => (exS i j).s1 a b c d, if_congr (show (b = 0 ∧ a = 0 ∧ c = 0 ∧ d = 0) ↔ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) by tauto) rfl rfl]
    · show 1 / 2 ^ 40 * (∑ j ∈ range 19, ∑ i ∈ range j, (ex D.P i j a c b d : ℝ) + -(D.E : ℝ) * if a = 0 ∧ c = 0 ∧ b = 0 ∧ d = 0 then 1 else 0) = _
      rw [sum_congr rfl fun j _ => sum_congr rfl fun i _ => (exS i j).s2 a b c d, if_congr (show (a = 0 ∧ c = 0 ∧ b = 0 ∧ d = 0) ↔ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) by tauto) rfl rfl]
    · show 1 / 2 ^ 40 * (∑ j ∈ range 19, ∑ i ∈ range j, (ex D.P i j a b d c : ℝ) + -(D.E : ℝ) * if a = 0 ∧ b = 0 ∧ d = 0 ∧ c = 0 then 1 else 0) = _
      rw [sum_congr rfl fun j _ => sum_congr rfl fun i _ => (exS i j).s3 a b c d, if_congr (show (a = 0 ∧ b = 0 ∧ d = 0 ∧ c = 0) ↔ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) by tauto) rfl rfl]
  have lS : ∀ k, Sym (lc (fun a => (lA D U k a : ℝ)) (cS D U k)) := fun k => lc_sym (fun a b c => by unfold cS; rw [i3s_1]) fun a b c => by unfold cS; rw [i3s_2]
  have hR : Sym R := ⟨fun a b c d => sum_congr rfl fun k _ => congrArg _ ((lS k).s1 a b c d), fun a b c d => sum_congr rfl fun k _ => congrArg _ ((lS k).s2 a b c d), fun a b c d => sum_congr rfl fun k _ => congrArg _ ((lS k).s3 a b c d)⟩
  have c := cert_sq (n := 39) (N := 780) (l := lt 96 39 U.uL D.L s) (Q := Ql (ql (s ^ 2) (gl D U D.nc))) (R := R) (T := T) (η := 2 ^ U.t * s ^ 2) (z := z) (r := T4 39 R z) (q := T4 39 (Ql (ql (s ^ 2) (gl D U D.nc))) z)
    (fun k a b => lt_comm _ _ _ _ _ k a b) hT (Ql_pai (ql_sym (gl_sym _))) hR (fun a b c d h1 h2 h3 h4 => ?_) le_rfl le_rfl
  · have eR : T4 39 R z = 4 * s ^ 2 * ∑ k ∈ range 3, l1 D U k z * l3 D U k z := by
      show T4 39 (fun a b c d => ∑ k ∈ range 3, s ^ 2 * lc (fun a => (lA D U k a : ℝ)) (cS D U k) a b c d) z = _
      rw [T4_sum (range 3) fun k a b c d => s ^ 2 * lc (fun a => (lA D U k a : ℝ)) (cS D U k) a b c d, mul_sum]
      exact sum_congr rfl fun k _ => by rw [T4_smul, T4_lc]; unfold l1 l3; ring
    rw [ql_val, eR] at c
    refine le_trans (le_of_eq (by ring)) (c.trans (le_of_eq ?_))
    show T4 39 T z = _
    rw [T4_smul, T4_add (fun a b c d => ∑ j ∈ range 19, ∑ i ∈ range j, (ex D.P i j a b c d : ℝ)) fun a b c d => -(D.E : ℝ) * if a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 then 1 else 0, T4_smul,
      T4_sum (range 19) (fun j a b c d => ∑ i ∈ range j, (ex D.P i j a b c d : ℝ))]
    have c1 : T4 39 (fun a b c d => if a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 then (1 : ℝ) else 0) z = 1 := by
      have e0 : Emb 1 39 (fun _ => 0) (fun a => a) := ⟨fun _ _ => by show 0 < 39; omega, fun x hx => by show 0 = x; omega, fun a _ q => by have q : a < 1 := q; show 0 = a; omega⟩
      have : (fun a b c d => if a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 then (1 : ℝ) else 0) = ext 1 (fun a => a) fun _ _ _ _ => 1 := by
        funext a b c d; unfold ext; exact if_congr (by show _ ↔ (a < 1 ∧ b < 1 ∧ c < 1 ∧ d < 1); omega) rfl rfl
      rw [this, T4_ext e0]; unfold T4; simp [z0]
    have c2 : ∀ j ∈ range 19, T4 39 (fun a b c d => ∑ i ∈ range j, (ex D.P i j a b c d : ℝ)) z = ∑ i ∈ range j, T4 5 (fun a b c d => (pe (pn D.P i j) a b c d : ℝ)) (fun x => z (gn i j x)) := fun j hj => by
      rw [T4_sum (range j) fun i a b c d => (ex D.P i j a b c d : ℝ)]
      refine sum_congr rfl fun i hi => ?_
      have hi := mem_range.mp hi
      have hj := mem_range.mp hj
      rw [ex_ext, T4_ext (emb_nm hi (by omega))]
    rw [c1, sum_congr rfl c2]; ring
  · have k := hc a b c d h1 h2 h3 h4 (Nat.zero_le _) (by omega)
    have k' : |((2 ^ U.e * tT D a b c d - g3v 96 39 780 U.uL D.L a b c d - m6s (gl D U D.nc) a b c d - ∑ k ∈ range 3, lz D U k a b c d : ℤ) : ℝ)| ≤ 2 ^ U.t := by exact_mod_cast k
    have eR : R a b c d = s ^ 2 * ((∑ k ∈ range 3, lz D U k a b c d : ℤ) : ℝ) := by
      show ∑ k ∈ range 3, s ^ 2 * lc (fun a => (lA D U k a : ℝ)) (cS D U k) a b c d = _
      push_cast; rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      unfold lz lc cS cC
      rw [if_pos ⟨h2, h3⟩, if_pos ⟨h1.trans h2, h3⟩, if_pos (h2.trans h3), if_pos h2, i3s_sorted h2 h3, i3s_sorted (h1.trans h2) h3, i3s_sorted h1 (h2.trans h3), i3s_sorted h1 h2]
      push_cast; ring
    have eT : T a b c d = s ^ 2 * 2 ^ U.e * (tT D a b c d : ℝ) := by
      rw [tT_eq h1 h2 h3 h4]
      show 1 / 2 ^ 40 * (∑ j ∈ range 19, ∑ i ∈ range j, (ex D.P i j a b c d : ℝ) + -(D.E : ℝ) * if a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 then 1 else 0) = _
      have : 1 / 2 ^ 40 = s ^ 2 * 2 ^ U.e := by rw [hs]; field_simp
      rw [if_congr (show (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) ↔ d = 0 by omega) rfl rfl, this]
      push_cast; split_ifs <;> push_cast <;> ring
    have e : T a b c d - (S3 (sq4 780 (lt 96 39 U.uL D.L s)) a b c d + S3 (Ql (ql (s ^ 2) (gl D U D.nc))) a b c d + R a b c d) =
        s ^ 2 * ((2 ^ U.e * tT D a b c d - g3v 96 39 780 U.uL D.L a b c d - m6s (gl D U D.nc) a b c d - ∑ k ∈ range 3, lz D U k a b c d : ℤ) : ℝ) := by
      rw [lt_S3 h1 h2 h3, ql_m6 _ (gl_sym _), eR, eT]; push_cast; ring
    rw [e, abs_mul, abs_of_nonneg (sq_nonneg s), mul_comm]
    exact mul_le_mul_of_nonneg_right k' (sq_nonneg s)
end
end CAP.Quartic.V
