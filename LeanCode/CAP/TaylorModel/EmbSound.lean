module

public import CAP.TaylorModel.OpsSound

/-!
# A model in one variable as a model in three variables

`emb_enc`: if `T` is a model of `f` in the context of one variable, `emb` of `T` is a model of `z ↦ f (u z)` for the first or for the
second variable `u` of the context of three variables. The terms above the order of the target are bounded by the difference
of the sums of the magnitudes.
-/

@[expose] public section

namespace CAP.TaylorModel

/-- The packed vector with one entry. -/
theorem hz_at {W n k : ℕ} (hk : k < n) (z : ℤ) : hz W n (fun j => if j = k then z else 0) = z * 2 ^ (W * k) := by
  have h := hz_natCast W n (fun j => if j = k then 1 else 0)
  rw [pk_at hk, one_mul] at h
  have e : hz W n (fun j => if j = k then z else 0) = z * hz W n (fun j => ((if j = k then 1 else 0 : ℕ) : ℤ)) := by
    rw [← hz_mul]
    refine hz_congr fun j _ => ?_
    split_ifs <;> simp
  rw [e, h]
  push_cast
  ring

/-- **A model with one coefficient.** -/
theorem Pat.slotT_enc {X : Type*} (P : Pat X) {k : ℕ} (hk : k < P.n) (hkp : P.kp k = true) (z : ℤ) (ok : (slotT P.c k z).ok = true) :
    P.Encl (slotT P.c k z) (fun x => (z : ℝ) / 2 ^ P.S * P.mon x k) ∧ (slotT P.c k z).e = 0 ∧ (slotT P.c k z).s = z.natAbs := by
  have lt : z.natAbs < 2 ^ P.B := by
    cases z with
    | ofNat n =>
      have h : Nat.blt n (2 ^ P.B) = true := ok
      simpa using h
    | negSucc n =>
      have h : Nat.blt (Nat.succ n) (2 ^ P.B) = true := ok
      have e : (Int.negSucc n).natAbs = n + 1 := rfl
      rw [e]
      simpa using h
  have hs : (slotT P.c k z).s = z.natAbs := by cases z <;> rfl
  have he : (slotT P.c k z).e = 0 := by cases z <;> rfl
  have ha : (slotT P.c k z).a = z.natAbs <<< (P.W * k) := by cases z <;> rfl
  have BW : (2 : ℕ) ^ P.B ≤ 2 ^ P.W := Nat.pow_le_pow_right (by norm_num) (by have := P.BW; omega)
  have small : z.natAbs * 2 ^ (P.W * k) < 2 ^ (P.W * P.n) := by
    have h1 : z.natAbs * 2 ^ (P.W * k) < 2 ^ P.W * 2 ^ (P.W * k) := Nat.mul_lt_mul_of_pos_right (lt.trans_le BW) (Nat.two_pow_pos _)
    have h2 : 2 ^ P.W * 2 ^ (P.W * k) = 2 ^ (P.W * (k + 1)) := by rw [← pow_add]; congr 1; ring
    have h3 : (2 : ℕ) ^ (P.W * (k + 1)) ≤ 2 ^ (P.W * P.n) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hk)
    omega
  refine ⟨⟨fun j => if j = k then z else 0, fun j => if j = k then z.natAbs else 0, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, he, hs⟩
  · rw [hz_at hk]
    cases z with
    | ofNat n =>
      have hv : (slotT P.c k (Int.ofNat n)).v = n <<< (P.W * k) := rfl
      have e : (Int.ofNat n).natAbs = n := rfl
      rw [e] at small
      rw [hv, Nat.shiftLeft_eq, Int.emod_eq_of_lt]
      · push_cast; rfl
      · exact mul_nonneg (Int.natCast_nonneg n) (by positivity)
      · show (n : ℤ) * 2 ^ (P.W * k) < 2 ^ (P.W * P.n)
        exact_mod_cast small
    | negSucc n =>
      have hv : (slotT P.c k (Int.negSucc n)).v = 2 ^ (P.W * P.n) - (n + 1) <<< (P.W * k) := rfl
      have e : (Int.negSucc n).natAbs = n + 1 := rfl
      rw [e] at small
      rw [hv, Nat.shiftLeft_eq, Nat.cast_sub small.le]
      have e2 : Int.negSucc n * 2 ^ (P.W * k) = ((2 : ℤ) ^ (P.W * P.n) - (n + 1) * 2 ^ (P.W * k)) + 2 ^ (P.W * P.n) * (-1) := by
        rw [Int.negSucc_eq]; ring
      rw [e2, Int.add_mul_emod_self_left, Int.emod_eq_of_lt]
      · push_cast; ring
      · have : ((n + 1) * 2 ^ (P.W * k) : ℤ) < 2 ^ (P.W * P.n) := by exact_mod_cast small
        linarith
      · have : (0 : ℤ) < (n + 1) * 2 ^ (P.W * k) := by positivity
        linarith
  · rw [ha, pk_at hk, Nat.shiftLeft_eq]
  · intro j
    show |(if j = k then z else 0)| ≤ ((if j = k then z.natAbs else 0 : ℕ) : ℤ)
    split_ifs
    · rw [Int.abs_eq_natAbs]
    · simp
  · rw [hs, sm_at hk]
  · rw [hs]; exact lt
  · intro j hj
    show (if j = k then z.natAbs else 0) = 0
    rw [if_neg]
    rintro rfl
    rw [hj] at hkp
    exact absurd hkp (by simp)
  · intro x _
    rw [P.ev_at x hk, he]
    simp only [Nat.cast_zero, zero_div]
    rw [show (z : ℝ) / 2 ^ P.S * P.mon x k - z * P.mon x k / 2 ^ P.S = 0 by ring, abs_zero]

section
variable {N1 Nx Ny Nz S B W : ℕ}

theorem embGo_enc {X : Type*} (P : Pat X) (c1 : Ctx) (sl Xd : ℕ) {n : ℕ} (hk : ∀ i, i ≤ n → sl * i < P.n ∧ P.kp (sl * i) = true)
    (ok : (embGo c1 P.c sl Xd n).ok = true) :
    P.Encl (embGo c1 P.c sl Xd n) (fun x => ∑ i ∈ Finset.range (n + 1), (coefZ c1 Xd i : ℝ) / 2 ^ P.S * P.mon x (sl * i)) ∧
      (embGo c1 P.c sl Xd n).e = 0 ∧ (embGo c1 P.c sl Xd n).s = ∑ i ∈ Finset.range (n + 1), (coefZ c1 Xd i).natAbs := by
  induction n with
  | zero =>
    have h0 := hk 0 le_rfl
    rw [mul_zero] at h0
    obtain ⟨h1, h2, h3⟩ := P.slotT_enc h0.1 h0.2 (coefZ c1 Xd 0) ok
    refine ⟨h1.congr fun x _ => ?_, h2, ?_⟩
    · simp
    · rw [Finset.sum_range_one]; exact h3
  | succ n ih =>
    have e : embGo c1 P.c sl Xd (n + 1) = add P.c (embGo c1 P.c sl Xd n) (slotT P.c (sl * (n + 1)) (coefZ c1 Xd (n + 1))) := by
      show withTM (embGo c1 P.c sl Xd n) (fun A => add P.c A (slotT P.c (Nat.mul sl (Nat.succ n)) (coefZ c1 Xd (Nat.succ n)))) = _
      rw [withTM_apply]; rfl
    rw [e] at ok ⊢
    have oks := add_ok ok
    obtain ⟨h1, h2, h3⟩ := ih (fun i hi => hk i (hi.trans (Nat.le_succ n))) oks.1
    have hn := hk (n + 1) le_rfl
    obtain ⟨g1, g2, g3⟩ := P.slotT_enc hn.1 hn.2 (coefZ c1 Xd (n + 1)) oks.2
    refine ⟨(P.add_sound h1 g1 ok).congr fun x _ => ?_, ?_, ?_⟩
    · rw [Finset.sum_range_succ _ (n + 1)]
    · show (embGo c1 P.c sl Xd n).e + (slotT P.c (sl * (n + 1)) (coefZ c1 Xd (n + 1))).e = 0
      rw [h2, g2]
    · show (embGo c1 P.c sl Xd n).s + (slotT P.c (sl * (n + 1)) (coefZ c1 Xd (n + 1))).s = _
      rw [h3, g3, Finset.sum_range_succ _ (n + 1)]

/-- The context of one variable. -/
theorem one_kp (hg : Good2 N1 0 S B W) {k : ℕ} (hk : k ≤ N1) : (two N1 0 S B W hg).kp k = true := by
  show kp2 N1 0 k = true
  rw [kp2_iff, Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
  omega

/-- **From one variable to several**: `u` is a coordinate of the point with the monomials `u^i` in the slots `sl i`. -/
theorem emb_enc {X : Type*} (P : Pat X) (hg : Good2 N1 0 S B W) (hS : P.S = S) (sl n : ℕ) (hn : n ≤ N1)
    (hk : ∀ i, i ≤ n → sl * i < P.n ∧ P.kp (sl * i) = true) (u : X → ℝ) (hu : ∀ x ∈ P.D, u x ∈ Set.Icc (-1 : ℝ) 1)
    (hmon : ∀ x ∈ P.D, ∀ i, i ≤ n → P.mon x (sl * i) = u x ^ i) {T : TM} {f : ℝ → ℝ}
    (hT : (two N1 0 S B W hg).sem.Enc T (fun z => f z.1)) :
    P.sem.Enc (emb (mkCtx2 N1 0 S B W) P.c sl n T) (fun x => f (u x)) := by
  intro ok
  have e0 : emb (mkCtx2 N1 0 S B W) P.c sl n T = (fun A : TM => (⟨A.v, A.a, A.s, Nat.add T.e (Nat.sub T.s A.s), A.ok && T.ok⟩ : TM))
      (embGo (mkCtx2 N1 0 S B W) P.c sl (digits (mkCtx2 N1 0 S B W) T) n) := by
    unfold emb; rw [withNat_apply, withTM_apply]
  show P.Encl (emb (mkCtx2 N1 0 S B W) P.c sl n T) (fun x => f (u x))
  rw [e0] at ok ⊢
  obtain ⟨Xd, hX⟩ : ∃ Xd, Xd = digits (mkCtx2 N1 0 S B W) T := ⟨_, rfl⟩
  rw [← hX] at ok ⊢
  simp only [Bool.and_eq_true] at ok
  obtain ⟨h1, h2, h3⟩ := embGo_enc P (mkCtx2 N1 0 S B W) sl Xd hk ok.1
  obtain ⟨c, α, hR, hf⟩ := hT ok.2
  have hc : ∀ i, i ≤ N1 → coefZ (mkCtx2 N1 0 S B W) Xd i = c i := by
    intro i hi
    have hlt : i < (two N1 0 S B W hg).n := by show i < (2 * N1 + 1) * (2 * 0 + 1); omega
    rw [hX]
    exact hR.coef hlt (one_kp hg hi)
  -- the target with its error
  have key : P.Encl (widen (embGo (mkCtx2 N1 0 S B W) P.c sl Xd n) (T.e + (T.s - (embGo (mkCtx2 N1 0 S B W) P.c sl Xd n).s))) (fun x => f (u x)) := by
    refine P.widen_sound _ h1 fun x hx => ?_
    have ux := hu x hx
    have fx := hf (u x, 0) ⟨ux, by norm_num⟩
    have e1 : (two N1 0 S B W hg).ev (u x, 0) c = ∑ k ∈ Finset.range (N1 + 1), (c k : ℝ) * u x ^ k := by
      rw [two_ev]
      have hsub : Finset.range (N1 + 1) ⊆ Finset.range ((2 * N1 + 1) * (2 * 0 + 1)) := Finset.range_subset_range.mpr (by omega)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hk' : k < N1 + 1 := Finset.mem_range.mp hk
        rw [Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega), pow_zero, mul_one]
      · intro k _ hk
        have hk' : N1 < k := by
          by_contra h
          exact hk (Finset.mem_range.mpr (by omega))
        have hz : (two N1 0 S B W hg).kp k = false := by
          show kp2 N1 0 k = false
          by_contra h
          have h' : kp2 N1 0 k = true := by simpa using h
          rw [kp2_iff] at h'
          have : k / (2 * N1 + 1) = 0 := Nat.le_zero.mp h'.2
          have hlt : k < 2 * N1 + 1 := by
            rcases Nat.div_eq_zero_iff.mp this with h | h
            · omega
            · exact h
          rw [Nat.mod_eq_of_lt hlt] at h'
          omega
        rw [hR.c_zero hz]; simp
    rw [e1] at fx
    have hD : (0 : ℝ) < 2 ^ P.S := by positivity
    have e2 : ∑ i ∈ Finset.range (n + 1), (coefZ (mkCtx2 N1 0 S B W) Xd i : ℝ) / 2 ^ P.S * P.mon x (sl * i) =
        (∑ k ∈ Finset.range (n + 1), (c k : ℝ) * u x ^ k) / 2 ^ P.S := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [hc i (hi'.trans hn), hmon x hx i hi']; ring
    have hT' : (T.e : ℝ) / 2 ^ (two N1 0 S B W hg).S = (T.e : ℝ) / 2 ^ P.S := by rw [hS]; rfl
    have hS' : (2 : ℝ) ^ (two N1 0 S B W hg).S = 2 ^ P.S := by rw [hS]; rfl
    rw [hS'] at fx
    -- the tail
    have split : ∑ k ∈ Finset.range (N1 + 1), (c k : ℝ) * u x ^ k = ∑ k ∈ Finset.range (n + 1), (c k : ℝ) * u x ^ k +
        ∑ k ∈ Finset.Ico (n + 1) (N1 + 1), (c k : ℝ) * u x ^ k := (Finset.sum_range_add_sum_Ico _ (by omega)).symm
    have ab : |u x| ≤ 1 := abs_le.mpr ux
    have tail : |∑ k ∈ Finset.Ico (n + 1) (N1 + 1), (c k : ℝ) * u x ^ k| ≤ ∑ k ∈ Finset.Ico (n + 1) (N1 + 1), ((c k).natAbs : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul, abs_pow, Nat.cast_natAbs, Int.cast_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) ab)
    have sums : ∑ k ∈ Finset.range (n + 1), (c k).natAbs + ∑ k ∈ Finset.Ico (n + 1) (N1 + 1), (c k).natAbs ≤ T.s := by
      rw [Finset.sum_range_add_sum_Ico _ (by omega : n + 1 ≤ N1 + 1), hR.hs, sm_eq_sum]
      calc ∑ k ∈ Finset.range (N1 + 1), (c k).natAbs ≤ ∑ k ∈ Finset.range (N1 + 1), α k := Finset.sum_le_sum fun k _ => by
            have := hR.dom k
            rw [Int.abs_eq_natAbs] at this
            exact_mod_cast this
        _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by show N1 + 1 ≤ (2 * N1 + 1) * (2 * 0 + 1); omega))
    have hAs : (embGo (mkCtx2 N1 0 S B W) P.c sl Xd n).s = ∑ k ∈ Finset.range (n + 1), (c k).natAbs := by
      rw [h3]
      exact Finset.sum_congr rfl fun i hi => by rw [hc i ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hn)]
    have le2 : ((∑ k ∈ Finset.Ico (n + 1) (N1 + 1), (c k).natAbs : ℕ) : ℝ) ≤ ((T.s - (embGo (mkCtx2 N1 0 S B W) P.c sl Xd n).s : ℕ) : ℝ) := by
      rw [hAs]; exact_mod_cast (by omega)
    push_cast at le2 ⊢
    rw [e2]
    have e3 : f (u x) - (∑ k ∈ Finset.range (n + 1), (c k : ℝ) * u x ^ k) / 2 ^ P.S =
        (f (u x) - (∑ k ∈ Finset.range (N1 + 1), (c k : ℝ) * u x ^ k) / 2 ^ P.S) +
          (∑ k ∈ Finset.Ico (n + 1) (N1 + 1), (c k : ℝ) * u x ^ k) / 2 ^ P.S := by rw [split]; ring
    rw [e3, add_div]
    refine (abs_add_le _ _).trans (add_le_add fx ?_)
    rw [abs_div, abs_of_pos hD]
    refine div_le_div_of_nonneg_right (tail.trans ?_) hD.le
    push_cast at le2
    exact le2
  refine P.sem.of_fields key rfl rfl rfl ?_
  show T.e + (T.s - _) = (embGo (mkCtx2 N1 0 S B W) P.c sl Xd n).e + (T.e + (T.s - _))
  rw [h2, zero_add]

/-- The first variable. -/
theorem emb_fst (h1 : Good2 N1 0 S B W) (hg : Good2 Nx Ny S B W) (hn : Nx ≤ N1) {T : TM} {f : ℝ → ℝ}
    (hT : (two N1 0 S B W h1).sem.Enc T (fun z => f z.1)) :
    (three Nx Ny Nz S B W hg).sem.Enc (emb (mkCtx2 N1 0 S B W) (mkCtx3 Nx Ny Nz S B W) 1 Nx T) (fun z => f z.1.1) := by
  have e : ∀ i, 1 * i = slot3 Nx Ny i 0 0 := fun i => by simp [slot3]
  refine emb_enc (three Nx Ny Nz S B W hg) h1 rfl 1 Nx hn (fun i hi => ?_) (fun z => z.1.1) (fun z hz => hz.1.1) (fun z _ i hi => ?_) hT
  · rw [e]; exact ⟨three_lt hg hi (Nat.zero_le _) (Nat.zero_le _), three_kp hg hi (Nat.zero_le _) (Nat.zero_le _)⟩
  · rw [e, three_mon hg hi (Nat.zero_le _)]; simp

/-- The second variable. -/
theorem emb_snd (h1 : Good2 N1 0 S B W) (hg : Good2 Nx Ny S B W) (hn : Ny ≤ N1) {T : TM} {f : ℝ → ℝ}
    (hT : (two N1 0 S B W h1).sem.Enc T (fun z => f z.1)) :
    (three Nx Ny Nz S B W hg).sem.Enc (emb (mkCtx2 N1 0 S B W) (mkCtx3 Nx Ny Nz S B W) (2 * Nx + 1) Ny T) (fun z => f z.1.2) := by
  have e : ∀ i, (2 * Nx + 1) * i = slot3 Nx Ny 0 i 0 := fun i => by simp [slot3]
  refine emb_enc (three Nx Ny Nz S B W hg) h1 rfl (2 * Nx + 1) Ny hn (fun i hi => ?_) (fun z => z.1.2) (fun z hz => hz.1.2) (fun z _ i hi => ?_) hT
  · rw [e]; exact ⟨three_lt hg (Nat.zero_le _) hi (Nat.zero_le _), three_kp hg (Nat.zero_le _) hi (Nat.zero_le _)⟩
  · rw [e, three_mon hg (Nat.zero_le _) hi]; simp

end

end CAP.TaylorModel
