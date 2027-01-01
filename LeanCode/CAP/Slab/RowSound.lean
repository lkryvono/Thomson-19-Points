module

public import CAP.Slab.Sound
public import CAP.Slab.RowKernel
public import CAP.Face.Pack

/-! # Soundness of the packed test of the rows

`rowF_sound`: the packed test gives the bound of `rowK_sound` for all pairs. -/

@[expose] public section
namespace CAP.Slab.K
open Finset CAP
open CAP.Face (pk pk_congr pk_add pk_mul pk_zero pk_append pk_extend pk_rows dg_pk)

/-! ### Packed numbers -/
theorem pk_sum (b n : ℕ) (f : ℕ → ℕ) : pk b n f = ∑ t ∈ range n, f t * b ^ t := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pk]
    rw [ih, mul_sum, add_comm, pow_zero, mul_one]
    exact congrArg (· + f 0) (sum_congr rfl fun t _ => by ring)
theorem slot_dg (w X k : ℕ) : slot w X k = CAP.Face.dg (2 ^ w) X k := by rw [slot_eq]; unfold CAP.Face.dg; rw [pow_mul]
/-- a product of packed numbers -/
theorem pk_prod (b n m : ℕ) (u v : ℕ → ℕ) : pk b n u * pk b m v = pk b (n + m) fun s => ∑ k ∈ range n, if k ≤ s ∧ s - k < m then u k * v (s - k) else 0 := by
  have h : ∀ k ∈ range n, ∑ l ∈ range m, u k * v l * b ^ (k + l) = ∑ s ∈ range (n + m), (if k ≤ s ∧ s - k < m then u k * v (s - k) else 0) * b ^ s := fun k hk => by
    have hk := mem_range.mp hk
    rw [← sum_filter_add_sum_filter_not (range (n + m)) (fun s => k ≤ s ∧ s - k < m), sum_eq_zero (s := (range (n + m)).filter fun s => ¬(k ≤ s ∧ s - k < m)) (fun s hs => by
      rw [if_neg (mem_filter.mp hs).2, zero_mul]), add_zero]
    refine sum_nbij' (fun l => k + l) (fun s => s - k) (fun l hl => ?_) (fun s hs => ?_) (fun l _ => by show k + l - k = l; omega) (fun s hs => ?_) (fun l hl => ?_)
    · have := mem_range.mp hl; exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, by omega⟩
    · exact mem_range.mpr (mem_filter.mp hs).2.2
    · have := (mem_filter.mp hs).2.1; show k + (s - k) = s; omega
    · have := mem_range.mp hl; rw [if_pos ⟨by omega, by omega⟩, show k + l - k = l by omega]
  rw [pk_sum, pk_sum, pk_sum, sum_mul_sum]
  simp only [sum_mul]
  rw [sum_comm (s := range (n + m))]
  refine sum_congr rfl fun k hk => ?_
  rw [← h k hk]
  exact sum_congr rfl fun l _ => by rw [pow_add]; ring
/-- the ninth lane of two products of nine lanes each -/
theorem mid {b U V : ℕ} {u v u' v' : ℕ → ℕ} (hu : ∀ k < 9, u k < U) (hu' : ∀ k < 9, u' k < U) (hv : ∀ k < 9, v k < V) (hv' : ∀ k < 9, v' k < V) (h : 18 * (U * V) ≤ b) :
    CAP.Face.dg b (pk b 9 u * pk b 9 v + pk b 9 u' * pk b 9 v') 8 = ∑ k ∈ range 9, (u k * v (8 - k) + u' k * v' (8 - k)) := by
  have V0 : 0 < U * V := Nat.mul_pos (lt_of_le_of_lt (Nat.zero_le _) (hu 0 (by norm_num))) (lt_of_le_of_lt (Nat.zero_le _) (hv 0 (by norm_num)))
  have L : ∀ (x y : ℕ → ℕ), (∀ k < 9, x k < U) → (∀ k < 9, y k < V) → ∀ s, (∑ k ∈ range 9, if k ≤ s ∧ s - k < 9 then x k * y (s - k) else 0) < 9 * (U * V) := fun x y hx hy s => by
    calc _ < ∑ _k ∈ range 9, U * V := sum_lt_sum_of_nonempty ⟨0, by simp⟩ fun k hk => by
            split
            · rename_i q
              exact Nat.mul_lt_mul_of_lt_of_le (hx k (mem_range.mp hk)) (hy _ q.2).le (lt_of_le_of_lt (Nat.zero_le _) (hy _ q.2))
            · exact V0
      _ = 9 * (U * V) := by simp
  rw [pk_prod, pk_prod, pk_add, dg_pk (fun s _ => by have := L u v hu hv s; have := L u' v' hu' hv' s; omega) (by norm_num), sum_add_distrib]
  congr 1 <;> exact sum_congr rfl fun k hk => if_pos ⟨by have := mem_range.mp hk; omega, by omega⟩

variable {D : Dat}

/-! ### Entries -/
theorem pp_qp (x : ℤ) : (pp x : ℤ) - qp x = x := by
  cases x with
  | ofNat m => show (m : ℤ) - ((0 : ℕ) : ℤ) = _; simp
  | negSucc m => show ((0 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) = _; rw [Int.negSucc_eq]; push_cast; ring
theorem pp_le (x : ℤ) : pp x ≤ x.natAbs ∧ qp x ≤ x.natAbs := by
  cases x with
  | ofNat m => exact ⟨le_refl m, Nat.zero_le _⟩
  | negSucc m => exact ⟨Nat.zero_le _, le_refl (m + 1)⟩
theorem fA_eq (i j e f : ℕ) : fA D i j e f = aa D i j * (xx D i j e * xx D i j f) - if e = f then (be D i j : ℤ) * 2 ^ 40 else 0 := by
  unfold fA; rw [is_eq, im_eq, im_eq, of_eq, dl_eq, of_eq, sh_eq]; push_cast; rfl
theorem cc_le (i a : ℕ) : (cc D i a).natAbs ≤ 2 ^ 21 := by
  unfold cc
  rw [cond_blt]
  split
  · rw [rd_eq]
    have : slot 22 D.C (Nat.add (Nat.mul 3 i) a) < 2 ^ 22 := by rw [slot_eq]; exact Nat.mod_lt _ (by norm_num)
    omega
  · show (0 : ℤ).natAbs ≤ _; norm_num
theorem xx_le (i j a : ℕ) : (xx D i j a).natAbs ≤ 2 ^ 22 := by
  have h1 := cc_le (D := D) i a
  have h2 := cc_le (D := D) j a
  unfold xx; rw [is_eq]
  omega
theorem fA_lt (i j e f : ℕ) : (fA D i j e f).natAbs < 2 ^ 77 := by
  have ha : aa D i j < 2 ^ 32 := by unfold aa; rw [slot_eq]; exact Nat.mod_lt _ (by norm_num)
  have hb : be D i j < 2 ^ 32 := by unfold be; rw [slot_eq]; exact Nat.mod_lt _ (by norm_num)
  have h1 := xx_le (D := D) i j e
  have h2 := xx_le (D := D) i j f
  rw [fA_eq]
  have q1 : ((aa D i j : ℤ) * (xx D i j e * xx D i j f)).natAbs ≤ 2 ^ 32 * (2 ^ 22 * 2 ^ 22) := by
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_le_mul ha.le (Nat.mul_le_mul h1 h2)
  have q2 : (if e = f then (be D i j : ℤ) * 2 ^ 40 else 0).natAbs ≤ 2 ^ 32 * 2 ^ 40 := by
    split
    · have : ((be D i j : ℤ) * 2 ^ 40).natAbs = be D i j * 2 ^ 40 := by rw [Int.natAbs_mul, Int.natAbs_natCast]; rfl
      rw [this]; exact Nat.mul_le_mul_right _ hb.le
    · simp
  have := Int.natAbs_sub_le ((aa D i j : ℤ) * (xx D i j e * xx D i j f)) (if e = f then (be D i j : ℤ) * 2 ^ 40 else 0)
  calc _ ≤ _ := this
    _ ≤ 2 ^ 32 * (2 ^ 22 * 2 ^ 22) + 2 ^ 32 * 2 ^ 40 := Nat.add_le_add q1 q2
    _ < 2 ^ 77 := by norm_num
theorem pp_lt (i j e f : ℕ) : pp (fA D i j e f) < 2 ^ 77 := (pp_le _).1.trans_lt (fA_lt i j e f)
theorem qp_lt (i j e f : ℕ) : qp (fA D i j e f) < 2 ^ 77 := (pp_le _).2.trans_lt (fA_lt i j e f)
theorem nN_eq (j f l g : ℕ) : (nN D j f l g : ℤ) = mN D j f l g + 2 ^ D.z2 := by
  unfold nN mN
  cases and (Nat.blt j D.n) (Nat.blt l D.n) with
  | true => show ((slot _ _ _ : ℕ) : ℤ) = rd _ _ _ _ + _; rw [rd_eq, show Nat.pow 2 D.z2 = 2 ^ D.z2 from rfl]; push_cast; ring
  | false => show ((2 ^ D.z2 : ℕ) : ℤ) = 0 + _; push_cast; ring
theorem nN_lt (hz : D.z2 < D.w2) (j f l g : ℕ) : nN D j f l g < 2 ^ D.w2 := by
  unfold nN
  cases and (Nat.blt j D.n) (Nat.blt l D.n) with
  | true => show slot _ _ _ < _; rw [slot_eq]; exact Nat.mod_lt _ (by positivity)
  | false => exact Nat.pow_lt_pow_right (by norm_num) hz

/-! ### The rows as packed numbers -/
/-- sums over nine lanes -/
theorem sum9 (n : ℕ) (F : ℕ → ℕ) : ∑ t ∈ range (9 * n), F t = ∑ l ∈ range n, ∑ k ∈ range 9, F (9 * l + k) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [show 9 * (n + 1) = 9 * n + 9 by ring, sum_range_add, ih, sum_range_succ (fun l => ∑ k ∈ range 9, F (9 * l + k)) n]
theorem ww_eq : ww D = D.w2 + 164 := rfl
/-- the lanes of `gP` -/
noncomputable def lP (D : Dat) (i j p q t : ℕ) : ℕ :=
  ∑ f ∈ range 3, (pp (fA D i j (t % 9 / 3) f) * nN D p f (t / 9) (t % 9 % 3) + qp (fA D i j (t % 9 / 3) f) * nN D q f (t / 9) (t % 9 % 3))
theorem gP_pk (i j p q : ℕ) : gP D i j p q = pk (2 ^ ww D) (9 * (D.n + 1)) (lP D i j p q) := by
  unfold gP rN
  rw [pk_sum, sum9, sn_eq]
  simp only [sn_eq, sh_eq, show ∀ a b : ℕ, Nat.add a b = a + b from fun _ _ => rfl, show ∀ a b : ℕ, Nat.mul a b = a * b from fun _ _ => rfl, show Nat.succ D.n = D.n + 1 from rfl]
  have R : ∀ l k, k < 9 → lP D i j p q (9 * l + k) = ∑ f ∈ range 3, (pp (fA D i j (k / 3) f) * nN D p f l (k % 3) + qp (fA D i j (k / 3) f) * nN D q f l (k % 3)) := fun l k hk => by
    unfold lP; rw [show (9 * l + k) / 9 = l by omega, show (9 * l + k) % 9 = k by omega]
  rw [sum_congr rfl fun l _ => sum_congr rfl fun k hk => by rw [R l k (mem_range.mp hk)]]
  have E : ∀ l, ∑ k ∈ range 9, (∑ f ∈ range 3, (pp (fA D i j (k / 3) f) * nN D p f l (k % 3) + qp (fA D i j (k / 3) f) * nN D q f l (k % 3))) * (2 ^ ww D) ^ (9 * l + k) =
      ∑ e ∈ range 3, ∑ g ∈ range 3, (∑ f ∈ range 3, (pp (fA D i j e f) * nN D p f l g + qp (fA D i j e f) * nN D q f l g)) * (2 ^ ww D) ^ (9 * l + (3 * e + g)) := fun l => by
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]; norm_num; ring
  simp only [E]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_mul]
  simp only [sum_mul, mul_sum, ← sum_add_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun g _ => sum_congr rfl fun f _ => ?_
  rw [← pow_mul, show ww D * (9 * l + (3 * e + g)) = ww D * (9 * l + g) + ww D * (3 * e) by ring, pow_add]; ring
theorem oN_pk : oN D = pk (2 ^ ww D) (9 * (D.n + 1)) fun _ => 2 ^ (D.w2 + 80) := by
  unfold oN
  rw [pk_sum, sn_eq]
  exact sum_congr rfl fun t _ => by rw [sh_eq, ← pow_mul]; rfl
theorem lP_le (hz : D.z2 < D.w2) (i j p q t : ℕ) : lP D i j p q t < 2 ^ (D.w2 + 80) := by
  unfold lP
  have h : ∀ f ∈ range 3, pp (fA D i j (t % 9 / 3) f) * nN D p f (t / 9) (t % 9 % 3) + qp (fA D i j (t % 9 / 3) f) * nN D q f (t / 9) (t % 9 % 3) ≤ 2 * (2 ^ 77 * 2 ^ D.w2) := fun f _ => by
    have := Nat.mul_le_mul (pp_lt (D := D) i j (t % 9 / 3) f).le (nN_lt hz p f (t / 9) (t % 9 % 3)).le
    have := Nat.mul_le_mul (qp_lt (D := D) i j (t % 9 / 3) f).le (nN_lt hz q f (t / 9) (t % 9 % 3)).le
    omega
  calc _ ≤ ∑ _f ∈ range 3, 2 * (2 ^ 77 * 2 ^ D.w2) := sum_le_sum h
    _ = 6 * (2 ^ 77 * 2 ^ D.w2) := by rw [sum_const, card_range, smul_eq_mul]; ring
    _ < 2 ^ (D.w2 + 80) := by rw [pow_add]; have : 0 < 2 ^ D.w2 := by positivity
                              nlinarith
/-- the lanes of the products -/
noncomputable def lG (D : Dat) (i j t : ℕ) : ℕ := 2 ^ (D.w2 + 80) + lP D i j i j t - lP D i j j i t
theorem lG_lt (hz : D.z2 < D.w2) (i j t : ℕ) : lG D i j t < 2 ^ (D.w2 + 81) := by
  have := lP_le hz i j i j t
  unfold lG
  have e : 2 ^ (D.w2 + 81) = 2 * 2 ^ (D.w2 + 80) := by ring
  omega
theorem G_pk (hz : D.z2 < D.w2) (i j : ℕ) : Nat.sub (Nat.add (oN D) (gP D i j i j)) (gP D i j j i) = pk (2 ^ ww D) (9 * (D.n + 1)) (lG D i j) := by
  show oN D + gP D i j i j - gP D i j j i = _
  rw [gP_pk, gP_pk, oN_pk, pk_add]
  refine Nat.sub_eq_of_eq_add ?_
  rw [pk_add]
  refine pk_congr fun t _ => ?_
  have := lP_le hz i j j i t
  unfold lG; omega
/-- the block of a point -/
theorem G_slot (hz : D.z2 < D.w2) (i j : ℕ) {l : ℕ} (hl : l < D.n + 1) :
    slot (9 * ww D) (pk (2 ^ ww D) (9 * (D.n + 1)) (lG D i j)) l = pk (2 ^ ww D) 9 fun k => lG D i j (9 * l + k) := by
  rw [slot_dg, show 2 ^ (9 * ww D) = (2 ^ ww D) ^ 9 by rw [← pow_mul, mul_comm]]
  have r := pk_rows (2 ^ ww D) 9 (D.n + 1) (by norm_num) fun j' k => lG D i j (9 * j' + k)
  rw [pk_congr (f := lG D i j) (g := fun t => lG D i j (9 * (t / 9) + t % 9)) fun t _ => by rw [Nat.div_add_mod], ← r]
  refine dg_pk (fun l _ => CAP.Face.pk_lt fun k _ => ?_) hl
  exact (lG_lt hz _ _ _).trans_le (Nat.pow_le_pow_right (by norm_num) (by rw [ww_eq]; omega))
/-- the parts of `A (i,l)` -/
theorem pA_pk (i l : ℕ) : pA D i l = pk (2 ^ ww D) 9 fun k => pp (fA D i l ((8 - k) % 3) ((8 - k) / 3)) := by
  unfold pA
  rw [pk_sum]
  simp only [sn_eq, sh_eq, sum_range_succ, range_zero, sum_empty, zero_add, ← pow_mul]
  norm_num [show ∀ a b : ℕ, Nat.add a b = a + b from fun _ _ => rfl, show ∀ a b : ℕ, Nat.mul a b = a * b from fun _ _ => rfl, show ∀ a b : ℕ, Nat.sub a b = a - b from fun _ _ => rfl]
  ring
theorem qA_pk (i l : ℕ) : qA D i l = pk (2 ^ ww D) 9 fun k => qp (fA D i l ((8 - k) % 3) ((8 - k) / 3)) := by
  unfold qA
  rw [pk_sum]
  simp only [sn_eq, sh_eq, sum_range_succ, range_zero, sum_empty, zero_add, ← pow_mul]
  norm_num [show ∀ a b : ℕ, Nat.add a b = a + b from fun _ _ => rfl, show ∀ a b : ℕ, Nat.mul a b = a * b from fun _ _ => rfl, show ∀ a b : ℕ, Nat.sub a b = a - b from fun _ _ => rfl]
  ring

/-! ### The trace -/
/-- the products as integers -/
theorem lG_int (hz : D.z2 < D.w2) (i j l : ℕ) {k : ℕ} (hk : k < 9) :
    (lG D i j (9 * l + k) : ℤ) = 2 ^ (D.w2 + 80) + ∑ f ∈ range 3, fA D i j (k / 3) f * (mN D i f l (k % 3) - mN D j f l (k % 3)) := by
  have h := lP_le hz i j j i (9 * l + k)
  unfold lG
  rw [Nat.cast_sub (by omega)]
  unfold lP
  rw [show (9 * l + k) / 9 = l by omega, show (9 * l + k) % 9 = k by omega]
  push_cast
  rw [add_sub_assoc, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun f _ => ?_
  rw [nN_eq, nN_eq]
  linear_combination (mN D i f l (k % 3) - mN D j f l (k % 3)) * pp_qp (fA D i j (k / 3) f)
theorem tF_eq (hz : D.z2 < D.w2) {i j l : ℕ} :
    tF (ww D) (pk (2 ^ ww D) 9 fun k => lG D i j (9 * i + k)) (pk (2 ^ ww D) 9 fun k => lG D i j (9 * l + k)) (pA D i l) (qA D i l) = ab (tr D i j l) := by
  have B : 18 * (2 ^ (D.w2 + 81) * 2 ^ 77) ≤ 2 ^ ww D := by
    calc 18 * (2 ^ (D.w2 + 81) * 2 ^ 77) ≤ 64 * (2 ^ (D.w2 + 81) * 2 ^ 77) := Nat.mul_le_mul_right _ (by norm_num)
      _ = 2 ^ ww D := by rw [ww_eq, show D.w2 + 164 = D.w2 + 81 + 77 + 6 by ring, pow_add _ _ 6, pow_add _ _ 77]; ring
  have g : ∀ m k, k < 9 → lG D i j (9 * m + k) < 2 ^ (D.w2 + 81) := fun m k _ => lG_lt hz _ _ _
  unfold tF
  rw [frc_eq, frc_eq, pA_pk, qA_pk, slot_dg, slot_dg]
  show CAP.Face.dg _ (_ * _ + _ * _) 8 - CAP.Face.dg _ (_ * _ + _ * _) 8 + (CAP.Face.dg _ (_ * _ + _ * _) 8 - CAP.Face.dg _ (_ * _ + _ * _) 8) = _
  rw [mid (g i) (g l) (fun k _ => pp_lt _ _ _ _) (fun k _ => qp_lt _ _ _ _) B, mid (g i) (g l) (fun k _ => qp_lt _ _ _ _) (fun k _ => pp_lt _ _ _ _) B, ab_eq]
  generalize hx : ∑ k ∈ range 9, (lG D i j (9 * i + k) * pp (fA D i l ((8 - (8 - k)) % 3) ((8 - (8 - k)) / 3)) + lG D i j (9 * l + k) * qp (fA D i l ((8 - (8 - k)) % 3) ((8 - (8 - k)) / 3))) = x
  generalize hy : ∑ k ∈ range 9, (lG D i j (9 * i + k) * qp (fA D i l ((8 - (8 - k)) % 3) ((8 - (8 - k)) / 3)) + lG D i j (9 * l + k) * pp (fA D i l ((8 - (8 - k)) % 3) ((8 - (8 - k)) / 3))) = y
  have e : tr D i j l = (x : ℤ) - y := by
    rw [← hx, ← hy]
    push_cast
    rw [← sum_sub_distrib]
    have s : ∀ k ∈ range 9, (lG D i j (9 * i + k) * pp (fA D i l ((8 - (8 - k)) % 3) ((8 - (8 - k)) / 3)) + lG D i j (9 * l + k) * qp (fA D i l ((8 - (8 - k)) % 3) ((8 - (8 - k)) / 3)) -
        (lG D i j (9 * i + k) * qp (fA D i l ((8 - (8 - k)) % 3) ((8 - (8 - k)) / 3)) + lG D i j (9 * l + k) * pp (fA D i l ((8 - (8 - k)) % 3) ((8 - (8 - k)) / 3))) : ℤ) =
        (∑ f ∈ range 3, fA D i j (k / 3) f * zz D i j l f (k % 3)) * fA D i l (k % 3) (k / 3) := fun k hk => by
      have hk := mem_range.mp hk
      rw [show 8 - (8 - k) = k by omega]
      have e1 := lG_int hz i j i hk
      have e2 := lG_int hz i j l hk
      simp only [zz_eq, sum_range_succ, range_zero, sum_empty, zero_add] at e1 e2 ⊢
      linear_combination ((lG D i j (9 * i + k) : ℤ) - lG D i j (9 * l + k)) * pp_qp (fA D i l (k % 3) (k / 3)) + fA D i l (k % 3) (k / 3) * (e1 - e2)
    rw [sum_congr rfl s]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, fA_eq]
    unfold tr
    simp only [ia_eq, ng_eq, im_eq, i3_eq, of_eq, sh_eq]
    norm_num
    ring
  rw [e]; omega

theorem rwF_eq (hz : D.z2 < D.w2) {i j : ℕ} (hi : i < D.n) : rwF D i j = rw D i j := by
  unfold rwF
  rw [frc_eq, frc_eq, frc_eq, G_pk hz, show Nat.mul 9 (ww D) = 9 * ww D from rfl, G_slot hz i j (by omega), sn_eq]
  unfold rw
  rw [cond_blt, if_pos hi, sn_eq]
  refine sum_congr rfl fun l hl => ?_
  rw [G_slot hz i j (mem_range.mp hl), tF_eq hz]

/-- **The packed test of the rows.** -/
theorem rowF_sound {v RW : ℕ} (h : rowF D v RW = true) {i j : ℕ} (hij : i < j) (hj : j < D.n + 1) : 2 * (rw D i j + rw D j i) ≤ D.Ga * pw D i j := by
  unfold rowF at h
  simp only [and_iff] at h
  obtain ⟨hz, h1, h2⟩ := h
  have hz : D.z2 < D.w2 := blt_iff.mp hz
  have a : ∀ i < D.n, ∀ j < D.n + 1, rw D i j ≤ slot v RW ((D.n + 1) * i + j) := fun i hi j hj => by
    have := ble_iff.mp (al_iff.mp (al_iff.mp h1 i hi) j hj)
    rwa [rwF_eq hz hi] at this
  have b := al_iff.mp (al_iff.mp h2 i (by omega)) j hj
  rw [cond_blt, if_pos hij] at b
  have b := ble_iff.mp b
  rw [cond_blt] at b
  have r1 := a i (by omega) j hj
  have b : 2 * (slot v RW ((D.n + 1) * i + j) + if j < D.n then slot v RW ((D.n + 1) * j + i) else 0) ≤ D.Ga * pw D i j := b
  by_cases q : j < D.n
  · rw [if_pos q] at b
    have r2 := a j q i (by omega)
    omega
  · have z : rw D j i = 0 := by unfold rw; rw [cond_blt, if_neg q]
    rw [if_neg q] at b
    omega
end CAP.Slab.K
