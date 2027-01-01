module

public import CAP.Slab.Pair

/-!
# The lower bound of the energy around a centre

The centre `c` and the displacement `d` are functions of natural indices, the index `n` belongs to the point that does not move. `Cen` collects the properties of the numbers of
a centre. `sum_lower`: the energy of a stationary configuration is at least a quadratic function of `d` minus the sum of the squares of the forms of the pairs.
-/

@[expose] public section

namespace CAP.Slab
open Finset
open scoped RealInnerProductSpace

/-- The product of two coordinate vectors. -/
def ip (u v : ℕ → ℝ) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2
/-- The defect of the norm of a point of the centre. -/
def ep (c : ℕ → ℕ → ℝ) (i : ℕ) : ℝ := 1 - ip (c i) (c i)
/-- Difference of two points. -/
def df (c : ℕ → ℕ → ℝ) (i j a : ℕ) : ℝ := c i a - c j a

/-- The quadratic function of an ordered pair. -/
def pf (c u v3 v5 v8 d : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  pq (u i j) (v3 i j) (v5 i j) (v8 i j) (ep c i + ep c j) (ip (df c i j) (df d i j)) (ip (df d i j) (df d i j)) (ip (c i) (d i) + ip (c j) (d j)) (ip (d i) (d i) + ip (d j) (d j))
/-- The matrix of the form of a pair. -/
def fm (c al be : ℕ → ℕ → ℝ) (i j e f : ℕ) : ℝ := al i j * df c i j e * df c i j f - be i j * (if e = f then 1 else 0)

theorem zp_fm (c al be d : ℕ → ℕ → ℝ) (i j : ℕ) : zp (fm c al be) d i j = al i j * ip (df c i j) (df d i j) ^ 2 - be i j * ip (df d i j) (df d i j) := by
  unfold zp fm ip df
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, if_pos, Nat.zero_ne_one, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, one_ne_zero, if_false]
  ring

/-- **The properties of the numbers of a centre.** -/
structure Cen (n : ℕ) (K0 r0 : ℝ) (c u v3 v5 v8 al be τ : ℕ → ℕ → ℝ) (μ : ℝ) : Prop where
  c0 : ∀ a, c n a = 0
  ep : ∀ i < n, 0 ≤ ep c i ∧ ep c i ≤ 1 / 2 ^ 20
  sep : ∀ i < n, ∀ j < n, i ≠ j → 13 / 20 ≤ √(ip (df c i j) (df c i j))
  hu : ∀ i < n, ∀ j < n, i ≠ j → |u i j * √(ip (df c i j) (df c i j)) - 1| ≤ 1 / 2 ^ 42
  h3 : ∀ i < n, ∀ j < n, i ≠ j → |v3 i j - u i j ^ 3| ≤ 1 / 2 ^ 58
  h5 : ∀ i < n, ∀ j < n, i ≠ j → |v5 i j - u i j ^ 5| ≤ 1 / 2 ^ 58
  h8 : ∀ i < n, ∀ j < n, i ≠ j → |v8 i j - (8 - 2 * (CAP.Slab.ep c i + CAP.Slab.ep c j)) * v3 i j| ≤ 1 / 2 ^ 58
  los : ∀ i < n, ∀ j < n, i ≠ j → ∀ r k p D : ℝ, 0 ≤ k → k ≤ K0 → r0 ≤ r → |r - √(ip (df c i j) (df c i j))| ≤ k → r ^ 2 = √(ip (df c i j) (df c i j)) ^ 2 + 2 * p + k ^ 2 →
    |p| ≤ √(ip (df c i j) (df c i j)) * k → k ^ 2 ≤ 2 * D → loss (√(ip (df c i j) (df c i j))) r k D ≤ 4 * (al i j * p ^ 2 - be i j * k ^ 2) ^ 2 + 2 * τ i j * D ^ 2
  τ0 : ∀ i j, 0 ≤ τ i j
  τs : ∀ i j, τ j i = τ i j
  μ0 : 0 ≤ μ
  al0 : ∀ i < n, al i n = 0 ∧ al n i = 0
  bes : ∀ i < n, be n i = be i n
  nu : ∀ i < n, μ + ∑ j ∈ range n, (if i = j then 0 else τ i j) ≤ be i n ^ 2 ∧ be i n ^ 2 ≤ 8

theorem in3 (x y : V) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp only [RCLike.inner_apply, conj_trivial]; ring
theorem nq3 (x : V) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by rw [← real_inner_self_eq_norm_sq, in3]; ring

/-- The displacement `d` of the configuration `Y` from the centre `c`. -/
structure Disp {n : ℕ} (Y : Fin n → V) (c d : ℕ → ℕ → ℝ) : Prop where
  dn : ∀ a, d n a = 0
  eq : ∀ (i : Fin n) (a : Fin 3), Y i a = c i a + d i a

section
variable {n : ℕ} {Y : Fin n → V} {c d : ℕ → ℕ → ℝ}

/-- `|d i|² = ε i - 2 ⟪c i, d i⟫` -/
theorem Disp.rad (H : Disp Y c d) (hY : ∀ i, ‖Y i‖ = 1) (i : Fin n) : ip (d i) (d i) = ep c i - 2 * ip (c i) (d i) := by
  have h := nq3 (Y i)
  rw [hY, H.eq i 0, H.eq i 1, H.eq i 2] at h
  unfold ep ip
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h
  linarith

variable {K0 r0 μ : ℝ} {u v3 v5 v8 al be τ : ℕ → ℕ → ℝ}

theorem sq2 (a b : ℝ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]

/-- one ordered pair -/
theorem pt_ge (hY : ∀ i, ‖Y i‖ = 1) (r1 : 0 < r0) (sep : ∀ i j, i ≠ j → r0 ≤ ‖Y i - Y j‖) (C : Cen n K0 r0 c u v3 v5 v8 al be τ μ) (H : Disp Y c d)
    (hK : 0 ≤ K0) (hd : ∀ i < n, ∀ j < n, ip (df d i j) (df d i j) ≤ K0 ^ 2) (i j : Fin n) (h : i ≠ j) :
    pf c u v3 v5 v8 d i j - (1 / 2 ^ 36 + 1 / 2 ^ 26 * (ip (d i) (d i) + ip (d j) (d j))) - 4 * zp (fm c al be) d i j ^ 2 -
      4 * τ i j * ((ip (d i) (d i) + ep c i) ^ 2 + (ip (d j) (d j) + ep c j) ^ 2) ≤ pt Y (fun i => Y i - !₂[c i 0, c i 1, c i 2]) i j := by
  have hij : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
  have ei := C.ep i i.isLt
  have ej := C.ep j j.isLt
  have ri := H.rad hY i
  have rj := H.rad hY j
  have ips : ∀ v : ℕ → ℝ, 0 ≤ ip v v := fun v => by unfold ip; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have cs : ∀ v w : ℕ → ℝ, ip v w ^ 2 ≤ ip v v * ip w w := fun v w => by
    unfold ip; nlinarith [sq_nonneg (v 0 * w 1 - v 1 * w 0), sq_nonneg (v 0 * w 2 - v 2 * w 0), sq_nonneg (v 1 * w 2 - v 2 * w 1)]
  have tw : ∀ g : ℕ → ℕ → ℝ, ip (df g i j) (df g i j) ≤ 2 * (ip (g i) (g i) + ip (g j) (g j)) := fun g => by
    unfold ip df; nlinarith [sq_nonneg (g i 0 + g j 0), sq_nonneg (g i 1 + g j 1), sq_nonneg (g i 2 + g j 2)]
  -- the vectors
  let vc : Fin n → V := fun i => !₂[c i 0, c i 1, c i 2]
  have vc' : ∀ (i : Fin n) (a : Fin 3), vc i a = c i a := fun i a => by fin_cases a <;> rfl
  have vd' : ∀ (i : Fin n) (a : Fin 3), (Y i - vc i) a = d i a := fun i a => by rw [PiLp.sub_apply, H.eq, vc']; ring
  obtain ⟨X, hX⟩ : ∃ X, X = vc i - vc j := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = (Y i - vc i) - (Y j - vc j) := ⟨_, rfl⟩
  have XE : Y i - Y j = X + E := by rw [hX, hE]; abel
  have Xa : ∀ a : Fin 3, X a = df c i j a := fun a => by rw [hX, PiLp.sub_apply, vc', vc']; rfl
  have Ea : ∀ a : Fin 3, E a = df d i j a := fun a => by rw [hE, PiLp.sub_apply, vd', vd']; rfl
  have X2 : ‖X‖ ^ 2 = ip (df c i j) (df c i j) := by rw [nq3, Xa, Xa, Xa]; unfold ip; simp only [Fin.val_zero, Fin.val_one, Fin.val_two]; ring
  have E2 : ‖E‖ ^ 2 = ip (df d i j) (df d i j) := by rw [nq3, Ea, Ea, Ea]; unfold ip; simp only [Fin.val_zero, Fin.val_one, Fin.val_two]; ring
  have p1 : ⟪X, E⟫ = ip (df c i j) (df d i j) := by rw [in3, Xa, Xa, Xa, Ea, Ea, Ea]; unfold ip; simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  have Xs : √(ip (df c i j) (df c i j)) = ‖X‖ := by rw [← X2, Real.sqrt_sq (norm_nonneg _)]
  have two : ∀ i : Fin n, 2 * ⟪Y i, Y i - vc i⟫ = ip (d i) (d i) + ep c i := fun i => by
    have r := H.rad hY i
    rw [in3, vd', vd', vd', H.eq, H.eq, H.eq]
    unfold ip at r ⊢; simp only [Fin.val_zero, Fin.val_one, Fin.val_two]; linarith
  have r2 : ‖Y i - Y j‖ ^ 2 = ‖X‖ ^ 2 + 2 * ip (df c i j) (df d i j) + ‖E‖ ^ 2 := by rw [XE, norm_add_sq_real, p1]
  have rr : r0 ≤ ‖Y i - Y j‖ := sep i j h
  have r0' : 0 < ‖Y i - Y j‖ := r1.trans_le rr
  have pk : |ip (df c i j) (df d i j)| ≤ ‖X‖ * ‖E‖ := by rw [← p1]; exact abs_real_inner_le_norm X E
  have tri : |‖Y i - Y j‖ - ‖X‖| ≤ ‖E‖ := by
    have := abs_norm_sub_norm_le (Y i - Y j) X
    rwa [show Y i - Y j - X = E by rw [XE]; abel] at this
  have Ai := ips (d i)
  have Aj := ips (d j)
  have ci : ip (c i) (c i) ≤ 1 := by have := ei.1; unfold ep at this; linarith
  have cj : ip (c j) (c j) ≤ 1 := by have := ej.1; unfold ep at this; linarith
  have kA : ‖E‖ ^ 2 ≤ 2 * (ip (d i) (d i) + ip (d j) (d j)) := by rw [E2]; exact tw d
  have s4 : ‖X‖ ^ 2 ≤ 4 := by rw [X2]; have := tw c; linarith
  have pA : ip (df c i j) (df d i j) ^ 2 ≤ 8 * (ip (d i) (d i) + ip (d j) (d j)) := by
    have a := cs (df c i j) (df d i j)
    rw [← X2, ← E2] at a
    have b := mul_le_mul s4 kA (sq_nonneg _) (by norm_num)
    linarith
  have mi : ip (c i) (d i) ^ 2 ≤ ip (d i) (d i) := (cs _ _).trans (mul_le_of_le_one_left Ai ci)
  have mj : ip (c j) (d j) ^ 2 ≤ ip (d j) (d j) := (cs _ _).trans (mul_le_of_le_one_left Aj cj)
  have L := C.los i i.isLt j j.isLt hij ‖Y i - Y j‖ ‖E‖ (ip (df c i j) (df d i j)) (ip (d i) (d i) + ip (d j) (d j) + (ep c i + ep c j)) (norm_nonneg _)
    (abs_le_of_sq_le_sq (by rw [E2]; exact hd i i.isLt j j.isLt) hK |> fun q => (le_abs_self _).trans q) rr (by rw [Xs]; exact tri) (by rw [Xs]; exact r2) (by rw [Xs]; exact pk)
    (by linarith [ei.1, ej.1])
  have sp := C.sep i i.isLt j j.isLt hij
  have hu := C.hu i i.isLt j j.isLt hij
  rw [Xs] at L sp hu
  have key := pair_lower (u := u i j) (v3 := v3 i j) (v5 := v5 i j) (v8 := v8 i j) (m := ip (c i) (d i) + ip (c j) (d j)) (A := ip (d i) (d i) + ip (d j) (d j)) sp r0' (norm_nonneg E) tri r2 hu
    (C.h3 i i.isLt j j.isLt hij) (C.h5 i i.isLt j j.isLt hij) (C.h8 i i.isLt j j.isLt hij) (by linarith [ei.1, ej.1]) (by have := ei.2; have := ej.2; norm_num at *; linarith)
    (by linarith) kA pA (by have := sq2 (ip (c i) (d i)) (ip (c j) (d j)); linarith) (by linarith) L
  have ptv : pt Y (fun i => Y i - vc i) i j = 4 * (3 / ‖Y i - Y j‖ + (ip (df c i j) (df d i j) + ‖E‖ ^ 2) / ‖Y i - Y j‖ ^ 3 -
      (ip (d i) (d i) + ip (d j) (d j) + (ep c i + ep c j)) / 4 / ‖Y i - Y j‖) := by
    unfold pt
    have a : ⟪Y i - Y j, (Y i - vc i) - (Y j - vc j)⟫ = ip (df c i j) (df d i j) + ‖E‖ ^ 2 := by
      rw [← hE]
      conv_lhs => rw [XE, inner_add_left, p1, real_inner_self_eq_norm_sq]
    show 4 * (3 / ‖Y i - Y j‖ + ⟪Y i - Y j, (Y i - vc i) - (Y j - vc j)⟫ / ‖Y i - Y j‖ ^ 3 - (2 * ⟪Y i, Y i - vc i⟫ + 2 * ⟪Y j, Y j - vc j⟫) / 4 / ‖Y i - Y j‖) = _
    rw [a, two, two]; ring
  have fin := sq2 (ip (d i) (d i) + ep c i) (ip (d j) (d j) + ep c j)
  have fin := mul_le_mul_of_nonneg_left fin (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (C.τ0 i j))
  show _ ≤ pt Y (fun i => Y i - vc i) i j
  rw [ptv]
  rw [zp_fm]
  unfold pf
  rw [E2] at key
  have e3 : (ip (d i) (d i) + ep c i + (ip (d j) (d j) + ep c j)) ^ 2 = (ip (d i) (d i) + ip (d j) (d j) + (ep c i + ep c j)) ^ 2 := by ring
  rw [e3] at fin
  rw [E2]
  linarith

/-- the forms vanish on the diagonal; the pairs with the point `n` are the squares of the points -/
theorem zp_diag (A : ℕ → ℕ → ℕ → ℕ → ℝ) (d : ℕ → ℕ → ℝ) (i : ℕ) : zp A d i i = 0 := by unfold zp; simp
theorem ip_df_n (dn : ∀ a, d n a = 0) (i : ℕ) : ip (df d i n) (df d i n) = ip (d i) (d i) ∧ ip (df d n i) (df d n i) = ip (d i) (d i) := by
  unfold ip df; rw [dn, dn, dn]; constructor <;> ring

/-- **The energy is at least a quadratic function minus the squares of the forms.** -/
theorem sum_lower (hY : ∀ i, ‖Y i‖ = 1) (sy : Stat Y) (r1 : 0 < r0) (sep : ∀ i j, i ≠ j → r0 ≤ ‖Y i - Y j‖) (C : Cen n K0 r0 c u v3 v5 v8 al be τ μ) (H : Disp Y c d)
    (hK : 0 ≤ K0) (hd : ∀ i < n, ∀ j < n, ip (df d i j) (df d i j) ≤ K0 ^ 2) (h1 : ∀ i < n, ip (d i) (d i) ≤ 1) :
    ∑ i ∈ range n, ∑ j ∈ range n, (if i = j then 0 else pf c u v3 v5 v8 d i j) + 32 * μ * ∑ i ∈ range n, ip (c i) (d i) ^ 2 -
      4 * ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), zp (fm c al be) d i j ^ 2 - (n ^ 2 / 2 ^ 36 + n / 2 ^ 34) - (n / 2 ^ 25 + 1 / 2 ^ 13) * ∑ i ∈ range n, ip (d i) (d i) ≤ 24 * en Y := by
  have ips : ∀ v : ℕ → ℝ, 0 ≤ ip v v := fun v => by unfold ip; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  set F := fm c al be with hF
  let Q : ℕ → ℝ := fun i => (ip (d i) (d i) + ep c i) ^ 2
  -- the lower bound of all ordered pairs
  let G : ℕ → ℕ → ℝ := fun i j => (if i = j then 0 else pf c u v3 v5 v8 d i j) - (1 / 2 ^ 36 + 1 / 2 ^ 26 * (ip (d i) (d i) + ip (d j) (d j))) - 4 * zp F d i j ^ 2 -
    4 * (if i = j then 0 else τ i j) * (Q i + Q j)
  have S1 : ∑ i ∈ range n, ∑ j ∈ range n, G i j ≤ 24 * en Y := by
    rw [energy_center hY sy fun i => Y i - !₂[c i 0, c i 1, c i 2], sum_range]
    refine sum_le_sum fun i _ => ?_
    rw [sum_range]
    refine sum_le_sum fun j _ => ?_
    by_cases h : i = j
    · subst h
      have a : pt Y (fun i => Y i - !₂[c i 0, c i 1, c i 2]) i i = 0 := by simp [pt]
      rw [a]
      show (if (i : ℕ) = i then 0 else pf c u v3 v5 v8 d i i) - (1 / 2 ^ 36 + 1 / 2 ^ 26 * (ip (d i) (d i) + ip (d i) (d i))) - 4 * zp F d i i ^ 2 - 4 * (if (i : ℕ) = i then 0 else τ i i) * (Q i + Q i) ≤ 0
      rw [if_pos rfl, if_pos rfl, zp_diag]
      have := ips (d i)
      have : 0 ≤ (1 / 2 ^ 36 + 1 / 2 ^ 26 * (ip (d i) (d i) + ip (d i) (d i))) := by positivity
      linarith
    · have hij : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
      show (if (i : ℕ) = j then 0 else pf c u v3 v5 v8 d i j) - _ - _ - 4 * (if (i : ℕ) = j then 0 else τ i j) * (Q i + Q j) ≤ _
      rw [if_neg hij, if_neg hij]
      exact pt_ge hY r1 sep C H hK hd i j h
  -- the terms of the points
  let T : ℕ → ℝ := fun i => ∑ j ∈ range n, if i = j then 0 else τ i j
  have S2 : ∑ i ∈ range n, ∑ j ∈ range n, 4 * (if i = j then 0 else τ i j) * (Q i + Q j) = 8 * ∑ i ∈ range n, T i * Q i := by
    have a : ∑ i ∈ range n, ∑ j ∈ range n, (if i = j then 0 else τ i j) * Q i = ∑ i ∈ range n, T i * Q i := sum_congr rfl fun i _ => by rw [sum_mul]
    have b : ∑ i ∈ range n, ∑ j ∈ range n, (if i = j then 0 else τ i j) * Q j = ∑ i ∈ range n, T i * Q i := by
      rw [← a, sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
        by_cases e : j = i
        · rw [if_pos e, if_pos e.symm]
        · rw [if_neg e, if_neg (Ne.symm e), C.τs]
    calc _ = 4 * (∑ i ∈ range n, ∑ j ∈ range n, (if i = j then 0 else τ i j) * Q i + ∑ i ∈ range n, ∑ j ∈ range n, (if i = j then 0 else τ i j) * Q j) := by
          rw [← sum_add_distrib, mul_sum]
          refine sum_congr rfl fun i _ => ?_
          rw [← sum_add_distrib, mul_sum]
          exact sum_congr rfl fun j _ => by ring
      _ = _ := by rw [a, b]; ring
  have S3 : ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), zp F d i j ^ 2 = ∑ i ∈ range n, ∑ j ∈ range n, zp F d i j ^ 2 + 2 * ∑ i ∈ range n, be i n ^ 2 * ip (d i) (d i) ^ 2 := by
    have a : ∀ i ∈ range n, zp F d i n ^ 2 = be i n ^ 2 * ip (d i) (d i) ^ 2 := fun i hi => by
      rw [hF, zp_fm, (C.al0 i (mem_range.mp hi)).1, (ip_df_n H.dn i).1]; ring
    have b : ∀ i ∈ range n, zp F d n i ^ 2 = be i n ^ 2 * ip (d i) (d i) ^ 2 := fun i hi => by
      rw [hF, zp_fm, (C.al0 i (mem_range.mp hi)).2, C.bes i (mem_range.mp hi), (ip_df_n H.dn i).2]; ring
    rw [sum_range_succ, sum_range_succ (fun j => zp F d n j ^ 2), zp_diag]
    simp only [sum_range_succ (fun j => zp F d _ j ^ 2)]
    rw [sum_add_distrib, sum_congr rfl a, sum_congr rfl b]; ring
  have S4 : ∀ i ∈ range n, 8 * (T i * Q i) ≤ 8 * (be i n ^ 2 * ip (d i) (d i) ^ 2) - 32 * μ * ip (c i) (d i) ^ 2 + 1 / 2 ^ 13 * ip (d i) (d i) + 1 / 2 ^ 34 := fun i hi => by
    have hi := mem_range.mp hi
    obtain ⟨n1, n2⟩ := C.nu i hi
    obtain ⟨e0, e1⟩ := C.ep i hi
    have r := H.rad hY ⟨i, hi⟩
    simp only at r
    have A0 := ips (d i)
    have A1 := h1 i hi
    have q0 : 0 ≤ Q i := sq_nonneg _
    have t0 : (μ + T i) * Q i ≤ be i n ^ 2 * Q i := mul_le_mul_of_nonneg_right n1 q0
    have m1 : 4 * ip (c i) (d i) ^ 2 ≤ Q i := by
      show _ ≤ (ip (d i) (d i) + ep c i) ^ 2
      have a : ip (d i) (d i) + ep c i = 2 * ep c i - 2 * ip (c i) (d i) := by linarith
      rw [a]
      have : ep c i * (2 * ip (c i) (d i)) ≤ ep c i * ep c i := mul_le_mul_of_nonneg_left (by linarith) e0
      nlinarith
    have m2 := mul_le_mul_of_nonneg_left m1 C.μ0
    have q1 : Q i ≤ ip (d i) (d i) ^ 2 + 1 / 2 ^ 19 * ip (d i) (d i) + 1 / 2 ^ 40 := by
      show (ip (d i) (d i) + ep c i) ^ 2 ≤ _
      have a := mul_le_mul_of_nonneg_left e1 A0
      have b := mul_le_mul e1 e1 e0 (by positivity)
      norm_num at a b ⊢
      nlinarith
    have t1 : be i n ^ 2 * Q i ≤ be i n ^ 2 * ip (d i) (d i) ^ 2 + 8 * (1 / 2 ^ 19 * ip (d i) (d i) + 1 / 2 ^ 40) := by
      have a := mul_le_mul_of_nonneg_left q1 (sq_nonneg (be i n))
      have b : be i n ^ 2 * (1 / 2 ^ 19 * ip (d i) (d i) + 1 / 2 ^ 40) ≤ 8 * (1 / 2 ^ 19 * ip (d i) (d i) + 1 / 2 ^ 40) := mul_le_mul_of_nonneg_right n2 (by positivity)
      linarith
    norm_num at t1 ⊢
    linarith
  have S5 := sum_le_sum S4
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at S5
  have S6 : ∑ i ∈ range n, ∑ j ∈ range n, (1 / 2 ^ 36 + 1 / 2 ^ 26 * (ip (d i) (d i) + ip (d j) (d j))) = n ^ 2 / 2 ^ 36 + n / 2 ^ 25 * ∑ i ∈ range n, ip (d i) (d i) := by
    simp only [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
    norm_num
    ring
  have S7 : ∑ i ∈ range n, ∑ j ∈ range n, G i j = ∑ i ∈ range n, ∑ j ∈ range n, (if i = j then 0 else pf c u v3 v5 v8 d i j) -
      ∑ i ∈ range n, ∑ j ∈ range n, (1 / 2 ^ 36 + 1 / 2 ^ 26 * (ip (d i) (d i) + ip (d j) (d j))) - 4 * ∑ i ∈ range n, ∑ j ∈ range n, zp F d i j ^ 2 -
      ∑ i ∈ range n, ∑ j ∈ range n, 4 * (if i = j then 0 else τ i j) * (Q i + Q j) := by
    simp only [G, sum_sub_distrib, mul_sum]
  rw [S7, S6, S2] at S1
  rw [S3]
  generalize ∑ i ∈ range n, T i * Q i = w1 at S1 S5
  generalize ∑ i ∈ range n, ip (d i) (d i) = w2 at S1 S5 ⊢
  generalize ∑ i ∈ range n, be i n ^ 2 * ip (d i) (d i) ^ 2 = w3 at S5 ⊢
  generalize ∑ i ∈ range n, ip (c i) (d i) ^ 2 = w4 at S5 ⊢
  generalize ∑ i ∈ range n, ∑ j ∈ range n, zp F d i j ^ 2 = w5 at S1 ⊢
  generalize ∑ i ∈ range n, ∑ j ∈ range n, (if i = j then 0 else pf c u v3 v5 v8 d i j) = w6 at S1 ⊢
  ring_nf at S5 S1 ⊢
  linarith
end
end CAP.Slab
