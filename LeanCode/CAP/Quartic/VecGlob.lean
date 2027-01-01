module

public import CAP.Quartic.VecPairSound
public import CAP.Quartic.GlobSound

/-!
# The sum of the polynomials of all pairs

`globV_form`: if the test of all points holds, then the sum of the polynomials is larger than the bound, up to the conditions times nonnegative numbers, the linear times the cubic forms and a small error.
-/

@[expose] public section
namespace CAP.Quartic.V
open Finset CAP CAP.Slab.K CAP.Quartic.K CAP.Quartic

/-! ### The polynomials in lanes -/
theorem gx_eq (i j x : ℕ) : gx i j x = gn i j x := by
  unfold gx gn
  rw [cond_beq]
  by_cases h : x = 0
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    by_cases q : x ≤ 2
    · rw [if_pos q, show Nat.ble x 2 = true from ble_iff.mpr q]; rfl
    · rw [if_neg q, show Nat.ble x 2 = false from by rw [← Bool.not_eq_true, ble_iff]; exact q]
      show 2 * j + x - 1 - 1 = _; omega
theorem nx_eq (i j a : ℕ) : nx i j a = nm (i + 1) (j + 1) a := rfl
/-- the lanes of one pair: the entry `g c' d'` where the names `b' ≤ c' ≤ d'` are defined -/
noncomputable def ent (g : ℕ → ℕ → ℤ) (i j a b c d : ℕ) : ℤ :=
  if nx i j a < 5 ∧ nx i j b < 5 ∧ nx i j d < 5 ∧ nx i j b ≤ nx i j c ∧ nx i j c ≤ nx i j d then g (nx i j c) (nx i j d) else 0
theorem gn_mono {i j x y : ℕ} (h : i < j) (hx : x < y) : gn i j x < gn i j y := by unfold gn; split_ifs <;> omega
/-- a sum over the names is a sum over the symbols -/
theorem sum_names {i j : ℕ} (h : i < j) (hj : j < 19) (f : ℕ → ℤ) : ∑ x ∈ range 5, f (gn i j x) = ∑ c ∈ range 39, if nx i j c < 5 then f c else 0 := by
  have E := emb_nm (n := 39) h (by omega)
  rw [← sum_filter]
  refine sum_nbij (gn i j) (fun x hx => ?_) (fun x hx y hy e => ?_) (fun c hc => ?_) fun x _ => rfl
  · have hx := mem_range.mp hx
    exact mem_filter.mpr ⟨mem_range.mpr (E.lt x hx), by rw [nx_eq, E.lg x hx]; exact hx⟩
  · have hx := mem_range.mp (mem_coe.mp hx)
    have hy := mem_range.mp (mem_coe.mp hy)
    rw [← E.lg x hx, e, E.lg y hy]
  · have hc := mem_filter.mp (mem_coe.mp hc)
    exact ⟨nx i j c, mem_coe.mpr (mem_range.mpr hc.2), E.gl c (mem_range.mp hc.1) hc.2⟩
theorem pr2_eq {i j : ℕ} (h : i < j) (hj : j < 19) (g : ℕ → ℕ → ℕ) (a b : ℕ) : (pr2 g i j (nx i j a) (nx i j b) : ℤ) = V2 96 39 (ent (fun c d => g c d) i j a b) := by
  unfold pr2
  have e5 : ∀ x, Nat.blt x 5 = decide (x < 5) := fun x => by
    by_cases h : x < 5
    · rw [decide_eq_true h]; exact blt_iff.mpr h
    · rw [decide_eq_false h, ← Bool.not_eq_true]; exact fun q => h (blt_iff.mp q)
  by_cases ab : nx i j a < 5 ∧ nx i j b < 5
  · rw [show (and (Nat.blt (nx i j a) 5) (Nat.blt (nx i j b) 5)) = true from by rw [e5, e5, decide_eq_true ab.1, decide_eq_true ab.2]; rfl]
    show ((sn 5 fun c => cond (Nat.blt c (nx i j b)) 0 (sn 5 fun d => cond (Nat.blt d c) 0 (Nat.shiftLeft (g c d) (Nat.mul 96 (Nat.add (Nat.mul 39 (gx i j c)) (gx i j d))))) : ℕ) : ℤ) = _
    rw [sn_eq]; push_cast
    have E := emb_nm (n := 39) h (by omega)
    let F : ℕ → ℕ → ℤ := fun c d => if nx i j b ≤ nx i j c ∧ nx i j c ≤ nx i j d then (g (nx i j c) (nx i j d) : ℤ) * 2 ^ (96 * (39 * c + d)) else 0
    have e1 : ∀ x ∈ range 5, ((cond (Nat.blt x (nx i j b)) 0 (sn 5 fun d => cond (Nat.blt d x) 0 (Nat.shiftLeft (g x d) (Nat.mul 96 (Nat.add (Nat.mul 39 (gx i j x)) (gx i j d))))) : ℕ) : ℤ) = ∑ y ∈ range 5, F (gn i j x) (gn i j y) := fun x hx => by
      have hx := mem_range.mp hx
      rw [cond_blt]
      have nxg : ∀ x < 5, nx i j (gn i j x) = x := fun x hx => E.lg x hx
      by_cases q : x < nx i j b
      · rw [if_pos q]; symm
        refine (sum_congr rfl fun y _ => ?_).trans sum_const_zero
        show (if nx i j b ≤ nx i j (gn i j x) ∧ nx i j (gn i j x) ≤ nx i j (gn i j y) then (g (nx i j (gn i j x)) (nx i j (gn i j y)) : ℤ) * 2 ^ (96 * (39 * gn i j x + gn i j y)) else 0) = 0
        rw [nxg x hx, if_neg fun r => absurd r.1 (not_le.mpr q)]
      · rw [if_neg q, sn_eq]; push_cast
        refine sum_congr rfl fun y hy => ?_
        have hy := mem_range.mp hy
        rw [cond_blt]
        show _ = (if nx i j b ≤ nx i j (gn i j x) ∧ nx i j (gn i j x) ≤ nx i j (gn i j y) then (g (nx i j (gn i j x)) (nx i j (gn i j y)) : ℤ) * 2 ^ (96 * (39 * gn i j x + gn i j y)) else 0)
        rw [nxg x hx, nxg y hy]
        by_cases r : y < x
        · rw [if_pos r, if_neg fun z => absurd z.2 (not_le.mpr r)]; rfl
        · rw [if_neg r, if_pos ⟨not_lt.mp q, not_lt.mp r⟩, gx_eq, gx_eq, show Nat.shiftLeft (g x y) (Nat.mul 96 (Nat.add (Nat.mul 39 (gn i j x)) (gn i j y))) = g x y * 2 ^ (96 * (39 * gn i j x + gn i j y)) from Nat.shiftLeft_eq _ _]
          push_cast; rfl
    rw [sum_congr rfl e1, sum_names h hj fun c => ∑ y ∈ range 5, F c (gn i j y)]
    unfold V2
    refine sum_congr rfl fun c _ => ?_
    rw [sum_names h hj (F c)]
    by_cases hc : nx i j c < 5
    · rw [if_pos hc]
      refine sum_congr rfl fun d _ => ?_
      show (if nx i j d < 5 then (if nx i j b ≤ nx i j c ∧ nx i j c ≤ nx i j d then (g (nx i j c) (nx i j d) : ℤ) * 2 ^ (96 * (39 * c + d)) else 0) else 0) = ent _ i j a b c d * _
      unfold ent
      by_cases hd : nx i j d < 5
      · rw [if_pos hd]
        by_cases r : nx i j b ≤ nx i j c ∧ nx i j c ≤ nx i j d
        · rw [if_pos r, if_pos ⟨ab.1, ab.2, hd, r.1, r.2⟩]
        · rw [if_neg r, if_neg fun z => r ⟨z.2.2.2.1, z.2.2.2.2⟩, zero_mul]
      · rw [if_neg hd, if_neg fun z => hd z.2.2.1, zero_mul]
    · rw [if_neg hc]; symm
      refine (sum_congr rfl fun d _ => ?_).trans sum_const_zero
      unfold ent; rw [if_neg fun z => hc (lt_of_le_of_lt z.2.2.2.2 z.2.2.1), zero_mul]
  · rw [show (and (Nat.blt (nx i j a) 5) (Nat.blt (nx i j b) 5)) = false from by
      rw [e5, e5, ← Bool.not_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact ab]
    show ((0 : ℕ) : ℤ) = _
    rw [Nat.cast_zero, ← V2_zero (w := 96) (n := 39)]
    exact V2_congr fun c _ d _ => by unfold ent; rw [if_neg fun z => ab ⟨z.1, z.2.1⟩]
/-- **Only the pairs with the points of `a` and `b` count.** -/
theorem ps_eq {a b : ℕ} (hab : a ≤ b) (hb : b < 39) {F : ℕ → ℕ → ℕ} (h0 : ∀ i j, i < j → j < 19 → ¬(nx i j a < 5 ∧ nx i j b < 5) → F i j = 0) : ps a b F = ∑ j ∈ range 19, ∑ i ∈ range j, F i j := by
  unfold ps
  rw [cond_beq]
  by_cases b0 : pi b = 0
  · rw [if_pos b0, sn_eq]; exact sum_congr rfl fun j _ => sn_eq _ _
  have pb : pi b = (b + 1) / 2 := rfl
  have pa : pi a = (a + 1) / 2 := rfl
  have b1 : pi b - 1 < 19 := by omega
  rw [if_neg b0]
  have mem : ∀ i j, i < j → j < 19 → F i j ≠ 0 → (pi a = 0 ∨ pi a = i + 1 ∨ pi a = j + 1) ∧ (pi b = i + 1 ∨ pi b = j + 1) := fun i j h1 h2 h3 => by
    have : nx i j a < 5 ∧ nx i j b < 5 := by by_contra q; exact h3 (h0 i j h1 h2 q)
    have q1 := nm_lt this.1
    have q2 := nm_lt this.2
    omega
  by_cases q : pi a = 0 ∨ pi a = pi b
  · rw [show (or (Nat.beq (pi a) 0) (Nat.beq (pi a) (pi b))) = true from by
      rcases q with q | q
      · rw [beq_iff.mpr q]; rfl
      · rw [beq_iff.mpr q]; exact Bool.or_true _]
    show (sn 19 fun x => cond (Nat.beq x (pi b - 1)) 0 (cond (Nat.blt x (pi b - 1)) (F x (pi b - 1)) (F (pi b - 1) x))) = _
    rw [sn_eq]
    set p := pi b - 1 with hp
    have f0 : ∀ i j, i < j → j < 19 → i ≠ p → j ≠ p → F i j = 0 := fun i j h1 h2 h3 h4 => by
      by_contra r; have := (mem i j h1 h2 r).2; omega
    -- the double sum by the position of `p`
    have key : ∀ m, ∑ j ∈ range m, ∑ i ∈ range j, (if i = p ∨ j = p then F i j else 0) = ∑ x ∈ range m, if x = p then 0 else if x < p then (if p < m then F x p else 0) else F p x := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [sum_range_succ, ih, sum_range_succ]
        rcases lt_trichotomy m p with r | r | r
        · rw [if_neg (by omega), if_pos r, if_neg (by omega), sum_eq_zero fun i hi => if_neg (by have := mem_range.mp hi; omega)]
          simp only [add_zero]
          exact sum_congr rfl fun x hx => by have := mem_range.mp hx; rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]
        · rw [if_pos r]
          have e1 : ∑ i ∈ range m, (if i = p ∨ m = p then F i m else 0) = ∑ x ∈ range m, F x p := sum_congr rfl fun x _ => by rw [if_pos (Or.inr r), r]
          have e2 : (∑ x ∈ range m, if x = p then 0 else if x < p then (if p < m then F x p else 0) else F p x) = 0 := sum_eq_zero fun x hx => by
            have := mem_range.mp hx; rw [if_neg (by omega), if_pos (by omega), if_neg (by omega)]
          rw [e1, e2, zero_add, add_zero]
          exact sum_congr rfl fun x hx => by have := mem_range.mp hx; rw [if_neg (by omega), if_pos (by omega), if_pos (by omega)]
        · rw [if_neg (by omega), if_neg (by omega)]
          have e1 : ∑ i ∈ range m, (if i = p ∨ m = p then F i m else 0) = F p m := by
            rw [sum_eq_single p]
            · rw [if_pos (Or.inl rfl)]
            · exact fun i _ hi => if_neg (by omega)
            · exact fun q => absurd (mem_range.mpr r) q
          rw [e1]
          congr 1
          exact sum_congr rfl fun x hx => by
            by_cases x1 : x = p
            · rw [if_pos x1, if_pos x1]
            · rw [if_neg x1, if_neg x1]
              by_cases x2 : x < p
              · rw [if_pos x2, if_pos x2, if_pos r, if_pos (by omega)]
              · rw [if_neg x2, if_neg x2]
    have e : ∑ j ∈ range 19, ∑ i ∈ range j, F i j = ∑ j ∈ range 19, ∑ i ∈ range j, (if i = p ∨ j = p then F i j else 0) := sum_congr rfl fun j hj => sum_congr rfl fun i hi => by
      by_cases r : i = p ∨ j = p
      · rw [if_pos r]
      · rw [if_neg r]; exact f0 i j (mem_range.mp hi) (mem_range.mp hj) (by tauto) (by tauto)
    rw [e, key 19]
    exact sum_congr rfl fun x _ => by rw [cond_beq, cond_blt, if_pos b1]
  · rw [show (or (Nat.beq (pi a) 0) (Nat.beq (pi a) (pi b))) = false from by
      rw [← Bool.not_eq_true, Bool.or_eq_true]; exact fun r => q (r.imp beq_iff.mp beq_iff.mp)]
    show F (pi a - 1) (pi b - 1) = _
    have m1 : pi a ≤ pi b := by omega
    symm
    rw [sum_eq_single (pi b - 1), sum_eq_single (pi a - 1)]
    · intro i hi r
      have hi := mem_range.mp hi
      by_contra z; have := mem i _ hi b1 z; omega
    · exact fun r => absurd (mem_range.mpr (by omega)) r
    · intro j hj r
      refine sum_eq_zero fun i hi => ?_
      have hi := mem_range.mp hi
      have hj := mem_range.mp hj
      by_contra z; have := mem i j hi hj z; omega
    · exact fun r => absurd (mem_range.mpr b1) r
end CAP.Quartic.V
