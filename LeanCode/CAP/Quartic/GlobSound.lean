module

public import CAP.Quartic.Sound

/-! # Soundness of the second part: the sum of the polynomials of all pairs -/

@[expose] public section
namespace CAP.Quartic.K
open Finset CAP CAP.Slab.K CAP.Quartic

/-! ### The names of the symbols -/
theorem pi_eq (a : ℕ) : pi a = (a + 1) / 2 := rfl
/-- the symbols of the pair `i < j` -/
def gn (i j x : ℕ) : ℕ := if x = 0 then 0 else if x ≤ 2 then 2 * i + x else 2 * j + x - 2
theorem nm_eq (i j a : ℕ) : nm i j a = if a = 0 then 0 else if (a + 1) / 2 = i then a + 2 - 2 * i else if (a + 1) / 2 = j then a + 4 - 2 * j else 5 := by
  unfold nm
  rw [cond_beq, cond_beq, cond_beq]; rfl
theorem emb_nm {i j n : ℕ} (h : i < j) (hj : 2 * j + 3 ≤ n) : Emb 5 n (gn i j) (nm (i + 1) (j + 1)) where
  lt x hx := by unfold gn; split_ifs <;> omega
  lg x hx := by rw [nm_eq]; unfold gn; split_ifs <;> omega
  gl a ha q := by
    rw [nm_eq] at q ⊢
    unfold gn
    split_ifs at q ⊢ <;> omega
theorem ex_ext (P : List (List ℕ)) (i j : ℕ) : (fun a b c d => (ex P i j a b c d : ℝ)) = ext 5 (nm (i + 1) (j + 1)) fun a b c d => (pe (pn P i j) a b c d : ℝ) := by
  funext a b c d; unfold ex ext
  show ((cond (and (and (Nat.blt (nm (i + 1) (j + 1) a) 5) (Nat.blt (nm (i + 1) (j + 1) b) 5)) (and (Nat.blt (nm (i + 1) (j + 1) c) 5) (Nat.blt (nm (i + 1) (j + 1) d) 5)))
    (pe (pn P i j) (nm (i + 1) (j + 1) a) (nm (i + 1) (j + 1) b) (nm (i + 1) (j + 1) c) (nm (i + 1) (j + 1) d)) (of 0) : ℤ) : ℝ) = _
  rw [cond4]; split_ifs with h
  · rfl
  · rw [of_eq]; simp
theorem ex_zero {P : List (List ℕ)} {i j a b c d : ℕ} (h : ¬(nm (i + 1) (j + 1) a < 5 ∧ nm (i + 1) (j + 1) b < 5 ∧ nm (i + 1) (j + 1) c < 5 ∧ nm (i + 1) (j + 1) d < 5)) : ex P i j a b c d = 0 := by
  show (cond (and (and (Nat.blt (nm (i + 1) (j + 1) a) 5) (Nat.blt (nm (i + 1) (j + 1) b) 5)) (and (Nat.blt (nm (i + 1) (j + 1) c) 5) (Nat.blt (nm (i + 1) (j + 1) d) 5)))
    (pe (pn P i j) (nm (i + 1) (j + 1) a) (nm (i + 1) (j + 1) b) (nm (i + 1) (j + 1) c) (nm (i + 1) (j + 1) d)) (of 0)) = 0
  rw [cond4, if_neg h, of_eq]; rfl
theorem nm_lt {i j a : ℕ} (h : nm (i + 1) (j + 1) a < 5) : (a + 1) / 2 = 0 ∨ (a + 1) / 2 = i + 1 ∨ (a + 1) / 2 = j + 1 := by
  rw [nm_eq] at h; split_ifs at h <;> omega
theorem exs_eq (P : List (List ℕ)) (N a b c d : ℕ) : exs P N a b c d = ∑ j ∈ range N, ∑ i ∈ range j, ex P i j a b c d := by
  unfold exs; rw [si_eq]; exact sum_congr rfl fun j _ => si_eq _ _
/-- **At most one pair contributes if two points occur.** -/
theorem tg_eq {D : Glob} {N a b c d : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ d) (hN : d ≤ 2 * N) :
    tg D N a b c d = ∑ j ∈ range N, ∑ i ∈ range j, ex D.P i j a b c d - if d = 0 then (D.E : ℤ) else 0 := by
  unfold tg
  rw [PSD.Direct.frcN_eq, PSD.Direct.frcN_eq, cond_beq, cond_beq, exs_eq]
  by_cases x : fp (pi a) (pi b) (pi c) (pi d) = pi d
  · rw [if_pos x]
    by_cases y : d = 0
    · rw [if_pos y, if_pos y, is_eq, of_eq]
    · rw [if_neg y, if_neg y, sub_zero]
  · rw [if_neg x]
    have y : d ≠ 0 := fun y => x (by
      subst y
      have : a = 0 ∧ b = 0 ∧ c = 0 := by omega
      rw [this.1, this.2.1, this.2.2]; rfl)
    rw [if_neg y, sub_zero]
    have f : fp (pi a) (pi b) (pi c) (pi d) = if (a + 1) / 2 = 0 then if (b + 1) / 2 = 0 then if (c + 1) / 2 = 0 then (d + 1) / 2 else (c + 1) / 2 else (b + 1) / 2 else (a + 1) / 2 := by
      unfold fp; rw [cond_beq, cond_beq, cond_beq]; rfl
    rw [f] at x ⊢
    have x : ¬(if (a + 1) / 2 = 0 then if (b + 1) / 2 = 0 then if (c + 1) / 2 = 0 then (d + 1) / 2 else (c + 1) / 2 else (b + 1) / 2 else (a + 1) / 2) = (d + 1) / 2 := x
    generalize hf : (if (a + 1) / 2 = 0 then if (b + 1) / 2 = 0 then if (c + 1) / 2 = 0 then (d + 1) / 2 else (c + 1) / 2 else (b + 1) / 2 else (a + 1) / 2) = f at x ⊢
    have f0 : f ≠ 0 := by rw [← hf]; split_ifs <;> omega
    have fs : f < (d + 1) / 2 := by
      have : f ≤ (d + 1) / 2 := by rw [← hf]; split_ifs <;> omega
      omega
    show ex D.P (f - 1) ((d + 1) / 2 - 1) a b c d = _
    have one : ∀ j ∈ range N, ∀ i ∈ range j, ¬(i = f - 1 ∧ j = (d + 1) / 2 - 1) → ex D.P i j a b c d = 0 := fun j hj i hi q => ex_zero fun r => q (by
      have hi := mem_range.mp hi
      have r4 := nm_lt r.2.2.2
      have rf : f = i + 1 ∨ f = j + 1 := by
        have r1 := nm_lt r.1
        have r2 := nm_lt r.2.1
        have r3 := nm_lt r.2.2.1
        rw [← hf]; rw [← hf] at f0
        split_ifs at f0 ⊢ <;> omega
      omega)
    symm
    rw [sum_eq_single ((d + 1) / 2 - 1), sum_eq_single (f - 1)]
    · exact fun i hi q => one _ (mem_range.mpr (by omega)) i hi fun r => q r.1
    · exact fun q => absurd (mem_range.mpr (by omega)) q
    · exact fun j hj q => sum_eq_zero fun i hi => one j hj i hi fun r => q r.2
    · exact fun q => absurd (mem_range.mpr (by omega)) q

/-! ### The Gram matrix -/
theorem nN_ix {m a b : ℕ} (ha : a < m) (hb : b < m) : ix a b < nN m := by
  unfold nN tr ix
  show max a b * (max a b + 1) / 2 + min a b < m * (m + 1) / 2 + 0
  have h1 : max a b + 1 ≤ m := by have := max_lt ha hb; omega
  have h2 : min a b ≤ max a b := min_le_max
  have h3 : (max a b + 1) * (max a b + 1 + 1) / 2 ≤ m * (m + 1) / 2 := Nat.div_le_div_right (Nat.mul_le_mul h1 (by omega))
  have h4 : (max a b + 1) * (max a b + 1 + 1) = max a b * (max a b + 1) + 2 * (max a b + 1) := by ring
  rw [h4, Nat.add_mul_div_left _ _ (by norm_num)] at h3
  omega
/-- the lanes that `chk` compares -/
theorem chk_sound {D : Glob} {A a b q : ℕ} (h : chk D A = true) (hab : a ≤ b) (hb : b < D.m) (h1 : tr a b ≤ q) (h2 : q < nN D.m) :
    ((slot 96 A (nN D.m * tr a b + q) : ℕ) : ℤ) - 2 ^ 80 = 2 ^ 40 * ge D a b q := by
  have t := al_iff.mp h b hb
  rw [PSD.Direct.frcN_eq] at t
  have t := al_iff.mp t a (Nat.lt_succ_of_le hab)
  rw [PSD.Direct.frcN_eq, PSD.Direct.frcN_eq] at t
  have t := beq_iff.mp (al_iff.mp t (q - tr a b) (show q - tr a b < nN D.m - tr a b by omega))
  rw [show Nat.mul 96 (nN D.m) = 96 * nN D.m from rfl, PSD.Direct.slot_slot (show Nat.add (tr a b) (q - tr a b) < nN D.m by show tr a b + (q - tr a b) < _; omega),
    show nN D.m * tr a b + Nat.add (tr a b) (q - tr a b) = nN D.m * tr a b + q by show nN D.m * tr a b + (tr a b + (q - tr a b)) = _; omega] at t
  rw [t]; unfold ge lan
  rw [rd_eq]
  show ((1099511627776 * slot 40 (Nat.shiftRight (nth D.G b) (Nat.mul 40 (st D.m b a))) (q - tr a b) + 604462909807314587353088 : ℕ) : ℤ) - 2 ^ 80 = 2 ^ 40 * (((slot 40 (Nat.shiftRight (nth D.G b) (Nat.mul 40 (st D.m b a))) (q - tr a b) : ℕ) : ℤ) - (o40 : ℕ))
  unfold o40; push_cast; ring

/-! ### Linear and cubic forms -/
/-- the number of an unordered triple -/
noncomputable def i3s (a b c : ℕ) : ℕ := t3 (min a (min b c)) (a + b + c - max a (max b c) - min a (min b c)) (max a (max b c))
theorem i3s_1 (a b c : ℕ) : i3s b a c = i3s a b c := by
  unfold i3s; rw [min_left_comm b a c, max_left_comm b a c, add_comm b a]
theorem i3s_2 (a b c : ℕ) : i3s a c b = i3s a b c := by
  unfold i3s; rw [min_comm c b, max_comm c b, show a + c + b = a + b + c by omega]
theorem i3s_sorted {a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) : i3s a b c = t3 a b c := by
  unfold i3s; rw [min_eq_left h2, min_eq_left h1, max_eq_right h2, max_eq_right (h1.trans h2)]
  congr 1; omega
/-- the sum of the products of the linear with the cubic forms, scaled by `x` -/
noncomputable def Rl (x : ℝ) (l : List (ℕ × ℕ)) (a b c d : ℕ) : ℝ := (l.map fun e => x * lc (fun a => (rd 48 off e.1 a : ℝ)) (fun a b c => (rd 48 off e.2 (i3s a b c) : ℝ)) a b c d).sum
theorem Rl_sym (x : ℝ) (l : List (ℕ × ℕ)) : Sym (Rl x l) := by
  induction l with
  | nil => exact ⟨fun _ _ _ _ => by simp [Rl], fun _ _ _ _ => by simp [Rl], fun _ _ _ _ => by simp [Rl]⟩
  | cons e l ih =>
    have s := lc_sym (A := fun a => (rd 48 off e.1 a : ℝ)) (C := fun a b c => (rd 48 off e.2 (i3s a b c) : ℝ)) (fun a b c => by rw [i3s_1]) fun a b c => by rw [i3s_2]
    have s := (s.smul x).add ih
    unfold Rl at s ⊢
    simp only [List.map_cons, List.sum_cons]
    exact s
/-- the values of the linear and of the cubic form -/
noncomputable def lv1 (n A : ℕ) (z : ℕ → ℝ) : ℝ := ∑ a ∈ range n, (rd 48 off A a : ℝ) * z a
noncomputable def lv3 (n C : ℕ) (z : ℕ → ℝ) : ℝ := ∑ b ∈ range n, ∑ c ∈ range n, ∑ d ∈ range n, (rd 48 off C (i3s b c d) : ℝ) * (z b * z c * z d)
theorem Rl_val (n : ℕ) (x : ℝ) (l : List (ℕ × ℕ)) (z : ℕ → ℝ) : T4 n (Rl x l) z = (l.map fun e => x * (4 * (lv1 n e.1 z * lv3 n e.2 z))).sum := by
  induction l with
  | nil => unfold T4 Rl; simp
  | cons e l ih =>
    have : Rl x (e :: l) = fun a b c d => x * lc (fun a => (rd 48 off e.1 a : ℝ)) (fun a b c => (rd 48 off e.2 (i3s a b c) : ℝ)) a b c d + Rl x l a b c d := by
      funext a b c d; unfold Rl; rw [List.map_cons, List.sum_cons]
    rw [this, T4_add, ih, T4_smul, T4_lc, List.map_cons, List.sum_cons]; rfl

/-! ### The test -/
/-- conditions and multipliers -/
noncomputable def ml (m : ℕ) (l : List (ℕ × ℕ × ℕ)) : List ((ℕ → ℕ → ℝ) × (ℕ → ℕ → ℝ)) :=
  l.map fun x => (fun a b => (mx x.1 m 0 a b : ℝ), fun a b => 2 * (2 ^ x.2.2 / 2 ^ 71) * (mx x.2.1 m 0 a b : ℝ))
theorem ml_sym (m : ℕ) (l : List (ℕ × ℕ × ℕ)) : ∀ x ∈ ml m l, (∀ a b, x.1 b a = x.1 a b) ∧ ∀ a b, x.2 b a = x.2 a b := fun x h => by
  obtain ⟨y, -, rfl⟩ := List.mem_map.mp h
  exact ⟨fun a b => by show (mx y.1 m 0 b a : ℝ) = (mx y.1 m 0 a b : ℝ); rw [mx_comm], fun a b => by show 2 * (2 ^ y.2.2 / 2 ^ 71) * (mx y.2.1 m 0 b a : ℝ) = _; rw [mx_comm]⟩
theorem prs_eq (D : Glob) {a b c d : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ d) :
    (prs D a b c d : ℝ) = 2 ^ 71 * (S3 (Ql (ml D.m D.M)) a b c d + Rl (1 / 2 ^ 71) D.L a b c d) := by
  unfold prs
  rw [ia_eq, Int.cast_add, mul_add]
  congr 1
  · rw [Ql_S3]
    generalize D.M = l
    induction l with
    | nil => show ((of 0 : ℤ) : ℝ) = 2 ^ 71 * (List.map _ []).sum; rw [of_eq]; simp
    | cons x l ih =>
      show ((ia (List.rec (motive := fun _ => ℤ) (of 0) (fun x _ r => ia r (sl x.2.2 (m6 (mx x.1 D.m 0) (mx x.2.1 D.m 0) a b c d))) l) (sl x.2.2 (m6 (mx x.1 D.m 0) (mx x.2.1 D.m 0) a b c d)) : ℤ) : ℝ) = _
      rw [ia_eq, sl_eq, Int.cast_add, ih]
      unfold ml
      rw [List.map_cons, List.map_cons, List.sum_cons, S3_pr _ _ (mx_comm x.1 D.m 0) (mx_comm x.2.1 D.m 0)]
      push_cast; ring
  · generalize D.L = l
    induction l with
    | nil => show ((of 0 : ℤ) : ℝ) = 2 ^ 71 * (List.map _ []).sum; rw [of_eq]; simp
    | cons x l ih =>
      show ((ia (List.rec (motive := fun _ => ℤ) (of 0) (fun x _ r => ia r (lcK x.1 x.2 a b c d)) l) (lcK x.1 x.2 a b c d) : ℤ) : ℝ) = _
      rw [ia_eq, Int.cast_add, ih]
      unfold Rl lcK lc
      rw [List.map_cons, List.sum_cons]
      simp only [i3s_sorted h2 h3, i3s_sorted (h1.trans h2) h3, i3s_sorted h1 (h2.trans h3), i3s_sorted h1 h2, ia_eq, im_eq]
      push_cast; ring

/-- the test covers the values of the third index from `lo` to `lo + k - 1` -/
def Cov (D : Glob) (N g tol lo hi : ℕ) : Prop := ∀ a b c d, a ≤ b → b ≤ c → c ≤ d → d < D.m → lo ≤ c → c < hi →
  |2 ^ 31 * tg D N a b c d - 2 ^ g * (ge D a b (tr c d) + ge D a c (tr b d) + if c = d then ge D a c (tr b d) else ge D b c (tr a d)) - prs D a b c d| ≤ (tol : ℤ)
theorem Cov.join {D : Glob} {N g tol lo mi hi : ℕ} (h : Cov D N g tol lo mi) (h' : Cov D N g tol mi hi) : Cov D N g tol lo hi := fun a b c d h1 h2 h3 h4 h5 h6 => by
  rcases lt_or_ge c mi with x | x
  · exact h a b c d h1 h2 h3 h4 h5 x
  · exact h' a b c d h1 h2 h3 h4 x h6
theorem globK_sound {D : Glob} {N g tol lo k : ℕ} (h : globK D N g tol lo k = true) : Cov D N g tol lo (lo + k) := fun a b c d h1 h2 h3 h4 h5 h6 => by
  have t := al_iff.mp h (c - lo) (by omega)
  rw [PSD.Direct.frcN_eq, show Nat.add lo (c - lo) = c by show lo + (c - lo) = c; omega, PSD.Direct.frcN_eq] at t
  have t := al_iff.mp t b (Nat.lt_succ_of_le h2)
  rw [PSD.Direct.frcN_eq, PSD.Direct.frcN_eq] at t
  have t := al_iff.mp t a (Nat.lt_succ_of_le h1)
  rw [PSD.Direct.frcN_eq, PSD.Direct.frcN_eq] at t
  have t := al_iff.mp t (d - c) (show d - c < D.m - c by omega)
  rw [PSD.Direct.frcN_eq, show Nat.add c (d - c) = d by show c + (d - c) = d; omega] at t
  have t := ble_iff.mp t
  rw [ab_eq, is_eq, is_eq, sl_eq, sl_eq] at t
  have e : gs (Nat.shiftRight (nth D.G b) (Nat.mul 40 (st D.m b a))) (Nat.shiftRight (nth D.G c) (Nat.mul 40 (st D.m c a))) (Nat.shiftRight (nth D.G c) (Nat.mul 40 (st D.m c b))) a b c d =
      ge D a b (tr c d) + ge D a c (tr b d) + if c = d then ge D a c (tr b d) else ge D b c (tr a d) := by
    unfold gs; rw [ia_eq, ia_eq, cond_beq]; rfl
  rw [e] at t
  rw [← Int.natCast_natAbs]; exact_mod_cast t

/-- **The sum of the polynomials of all pairs.** `z` are the values of the symbols; `g ≤ 71`: the Gram matrix has the unit `2 ^ (g - 71)`. -/
theorem glob_form {D : Glob} {N g tol : ℕ} {P : PSD.Direct.Par} (hm : D.m = 2 * N + 1) (hg : g ≤ 71) (h : Cov D N g tol 0 D.m) (hp : psdK D P = true) {z : ℕ → ℝ} (z0 : z 0 = 1) :
    3 * ((ml D.m D.M).map fun x => T2 D.m x.1 z * T2 D.m x.2 z).sum + (D.L.map fun e => 1 / 2 ^ 71 * (4 * (lv1 D.m e.1 z * lv3 D.m e.2 z))).sum - tol / 2 ^ 71 * (∑ a ∈ range D.m, |z a|) ^ 4 ≤
      (∑ j ∈ range N, ∑ i ∈ range j, T4 5 (fun a b c d => (pe (pn D.P i j) a b c d : ℝ)) (fun x => z (gn i j x)) - D.E) / 2 ^ 40 := by
  unfold psdK at hp
  rw [PSD.Direct.frcN_eq] at hp
  generalize asm D = A at hp
  obtain ⟨p1, p2⟩ := and_iff.mp hp
  obtain ⟨p1, p3⟩ := and_iff.mp p1
  obtain ⟨p1, p4⟩ := and_iff.mp p1
  obtain ⟨p5, p6⟩ := and_iff.mp p2
  have p1 := beq_iff.mp p1
  have p3 := beq_iff.mp p3
  have p4 := beq_iff.mp p4
  -- the entries of the Gram matrix
  let G : ℕ → ℕ → ℝ := fun p q => (PSD.Direct.ent P A p q : ℝ) / 2 ^ 40 * (2 ^ g / 2 ^ 71)
  have hG : ∀ {a b q : ℕ}, a ≤ b → b < D.m → tr a b ≤ q → q < nN D.m → G (tr a b) q = (ge D a b q : ℝ) * (2 ^ g / 2 ^ 71) := fun {a b q} q1 q2 q3 q4 => by
    have := chk_sound p5 q1 q2 q3 q4
    show (PSD.Direct.ent P A (tr a b) q : ℝ) / 2 ^ 40 * _ = _
    unfold PSD.Direct.ent
    rw [min_eq_left q3, max_eq_right q3, p1, p3, p4, this]; push_cast; ring
  have Gs : ∀ p q, G q p = G p q := fun p q => by show (PSD.Direct.ent P A q p : ℝ) / 2 ^ 40 * _ = (PSD.Direct.ent P A p q : ℝ) / 2 ^ 40 * _; unfold PSD.Direct.ent; rw [min_comm, max_comm]
  -- the target
  let T : ℕ → ℕ → ℕ → ℕ → ℝ := fun a b c d => 1 / 2 ^ 40 * (∑ j ∈ range N, ∑ i ∈ range j, (ex D.P i j a b c d : ℝ) + -(D.E : ℝ) * if a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 then 1 else 0)
  have exS : ∀ i j, Sym fun a b c d => (ex D.P i j a b c d : ℝ) := fun i j => by rw [ex_ext]; exact ext_sym (pe_sym _) 5 _
  have hT : Sym T := by
    refine ⟨fun a b c d => ?_, fun a b c d => ?_, fun a b c d => ?_⟩
    · show 1 / 2 ^ 40 * (∑ j ∈ range N, ∑ i ∈ range j, (ex D.P i j b a c d : ℝ) + -(D.E : ℝ) * if b = 0 ∧ a = 0 ∧ c = 0 ∧ d = 0 then 1 else 0) = _
      rw [sum_congr rfl fun j _ => sum_congr rfl fun i _ => (exS i j).s1 a b c d, if_congr (show (b = 0 ∧ a = 0 ∧ c = 0 ∧ d = 0) ↔ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) by tauto) rfl rfl]
    · show 1 / 2 ^ 40 * (∑ j ∈ range N, ∑ i ∈ range j, (ex D.P i j a c b d : ℝ) + -(D.E : ℝ) * if a = 0 ∧ c = 0 ∧ b = 0 ∧ d = 0 then 1 else 0) = _
      rw [sum_congr rfl fun j _ => sum_congr rfl fun i _ => (exS i j).s2 a b c d, if_congr (show (a = 0 ∧ c = 0 ∧ b = 0 ∧ d = 0) ↔ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) by tauto) rfl rfl]
    · show 1 / 2 ^ 40 * (∑ j ∈ range N, ∑ i ∈ range j, (ex D.P i j a b d c : ℝ) + -(D.E : ℝ) * if a = 0 ∧ b = 0 ∧ d = 0 ∧ c = 0 then 1 else 0) = _
      rw [sum_congr rfl fun j _ => sum_congr rfl fun i _ => (exS i j).s3 a b c d, if_congr (show (a = 0 ∧ b = 0 ∧ d = 0 ∧ c = 0) ↔ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) by tauto) rfl rfl]
  have key := cert (n := D.m) (N := nN D.m) (g := G) (Q := Ql (ml D.m D.M)) (R := Rl (1 / 2 ^ 71) D.L) (η := tol / 2 ^ 71) (z := z) (T := T) (r := T4 D.m (Rl (1 / 2 ^ 71) D.L) z) (q := T4 D.m (Ql (ml D.m D.M)) z)
    (fun a ha b hb => nN_ix ha hb) Gs (fun v => ?_) hT (Ql_pai (ml_sym D.m D.M)) (Rl_sym _ _) (fun a b c d h1 h2 h3 h4 => ?_) le_rfl le_rfl
  · rw [Ql_val, Rl_val] at key
    refine key.trans (le_of_eq ?_)
    show T4 D.m T z = _
    rw [T4_smul, T4_add (fun a b c d => ∑ j ∈ range N, ∑ i ∈ range j, (ex D.P i j a b c d : ℝ)) fun a b c d => -(D.E : ℝ) * if a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 then 1 else 0, T4_smul,
      T4_sum (range N) (fun j a b c d => ∑ i ∈ range j, (ex D.P i j a b c d : ℝ))]
    have c1 : T4 D.m (fun a b c d => if a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 then (1 : ℝ) else 0) z = 1 := by
      have e0 : Emb 1 D.m (fun _ => 0) (fun a => a) := ⟨fun _ _ => by show 0 < D.m; omega, fun x hx => by show 0 = x; omega, fun a _ q => by have q : a < 1 := q; show 0 = a; omega⟩
      have : (fun a b c d => if a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 then (1 : ℝ) else 0) = ext 1 (fun a => a) fun _ _ _ _ => 1 := by
        funext a b c d; unfold ext; exact if_congr (by show _ ↔ (a < 1 ∧ b < 1 ∧ c < 1 ∧ d < 1); omega) rfl rfl
      rw [this, T4_ext e0]; unfold T4; simp [z0]
    have c2 : ∀ j ∈ range N, T4 D.m (fun a b c d => ∑ i ∈ range j, (ex D.P i j a b c d : ℝ)) z = ∑ i ∈ range j, T4 5 (fun a b c d => (pe (pn D.P i j) a b c d : ℝ)) (fun x => z (gn i j x)) := fun j hj => by
      rw [T4_sum (range j) fun i a b c d => (ex D.P i j a b c d : ℝ)]
      refine sum_congr rfl fun i hi => ?_
      have hi := mem_range.mp hi
      have hj := mem_range.mp hj
      rw [ex_ext, T4_ext (emb_nm hi (by omega))]
    rw [c1, sum_congr rfl c2]; ring
  · have b := PSD.Direct.pd_sound p6 v
    rw [p1] at b
    have b := (mul_nonneg (by positivity) (sum_nonneg fun i _ => sq_nonneg _)).trans b
    have e : ∑ p ∈ range (nN D.m), ∑ q ∈ range (nN D.m), G p q * v p * v q = 1 / 2 ^ 40 * (2 ^ g / 2 ^ 71) * ∑ p ∈ range (nN D.m), ∑ q ∈ range (nN D.m), (PSD.Direct.ent P A p q : ℝ) * v p * v q := by
      rw [mul_sum]; refine sum_congr rfl fun p _ => ?_
      rw [mul_sum]; exact sum_congr rfl fun q _ => by show (PSD.Direct.ent P A p q : ℝ) / 2 ^ 40 * (2 ^ g / 2 ^ 71) * v p * v q = _; ring
    rw [e]; exact mul_nonneg (by positivity) b
  · have t := h a b c d h1 h2 h3 h4 (Nat.zero_le _) (by omega)
    have t' : |(2 ^ 31 * tg D N a b c d - 2 ^ g * (ge D a b (tr c d) + ge D a c (tr b d) + if c = d then ge D a c (tr b d) else ge D b c (tr a d)) - prs D a b c d : ℤ)| ≤ ((tol : ℤ) : ℝ) := by exact_mod_cast t
    have hb : b < D.m := by omega
    have hc : c < D.m := by omega
    have ha : a < D.m := by omega
    have tl : ∀ {x y : ℕ}, x ≤ y → y < D.m → tr x y < nN D.m := fun {x y} q1 q2 => by rw [tr_ix q1]; exact nN_ix (by omega) q2
    have mono : ∀ {x y x' y' : ℕ}, x ≤ y → x' ≤ y' → (y < y' ∨ y = y' ∧ x ≤ x') → tr x y ≤ tr x' y' := fun {x y x' y'} q1 q2 q3 => by
      unfold tr
      show y * (y + 1) / 2 + x ≤ y' * (y' + 1) / 2 + x'
      rcases q3 with q3 | ⟨rfl, q3⟩
      · have h3 : (y + 1) * (y + 1 + 1) / 2 ≤ y' * (y' + 1) / 2 := Nat.div_le_div_right (Nat.mul_le_mul q3 (by omega))
        have h4 : (y + 1) * (y + 1 + 1) = y * (y + 1) + 2 * (y + 1) := by ring
        rw [h4, Nat.add_mul_div_left _ _ (by norm_num)] at h3
        omega
      · omega
    have g1 : gm G a b c d = (ge D a b (tr c d) : ℝ) * (2 ^ g / 2 ^ 71) := by unfold gm; rw [← tr_ix h1, ← tr_ix h3]; exact hG h1 hb (mono h1 h3 (by omega)) (tl h3 h4)
    have g2 : gm G a c b d = (ge D a c (tr b d) : ℝ) * (2 ^ g / 2 ^ 71) := by unfold gm; rw [← tr_ix (h1.trans h2), ← tr_ix (h2.trans h3)]; exact hG (h1.trans h2) hc (mono (h1.trans h2) (h2.trans h3) (by omega)) (tl (h2.trans h3) h4)
    have g3 : gm G a d b c = (((if c = d then ge D a c (tr b d) else ge D b c (tr a d) : ℤ)) : ℝ) * (2 ^ g / 2 ^ 71) := by
      split_ifs with q
      · subst q; exact g2
      · unfold gm; rw [Gs, ← tr_ix ((h1.trans h2).trans h3), ← tr_ix h2]; exact hG h2 hc (mono h2 ((h1.trans h2).trans h3) (by omega)) (tl ((h1.trans h2).trans h3) h4)
    have eT : T a b c d = (tg D N a b c d : ℝ) / 2 ^ 40 := by
      rw [tg_eq h1 h2 h3 (by omega)]
      show 1 / 2 ^ 40 * (∑ j ∈ range N, ∑ i ∈ range j, (ex D.P i j a b c d : ℝ) + -(D.E : ℝ) * if a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 then 1 else 0) = _
      rw [if_congr (show (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) ↔ d = 0 by omega) rfl rfl]
      push_cast; split_ifs <;> push_cast <;> ring
    have e : T a b c d - (S3 (gm G) a b c d + S3 (Ql (ml D.m D.M)) a b c d + Rl (1 / 2 ^ 71) D.L a b c d) =
        ((2 ^ 31 * tg D N a b c d - 2 ^ g * (ge D a b (tr c d) + ge D a c (tr b d) + if c = d then ge D a c (tr b d) else ge D b c (tr a d)) - prs D a b c d : ℤ) : ℝ) / 2 ^ 71 := by
      have m := prs_eq D h1 h2 h3
      rw [Int.cast_sub, m, eT, show S3 (gm G) a b c d = gm G a b c d + gm G a c b d + gm G a d b c from rfl, g1, g2, g3]
      push_cast; ring
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 71)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast t) (by positivity)
end CAP.Quartic.K
