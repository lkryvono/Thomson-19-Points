module

public import CAP.Slab.Sum

/-!
# The theorem of a slab, in real numbers

A slab is the set of the displacements `d` with `|d|² ≤ R2` and `|ℓ(d)| ≤ lm ℓ(E)` for a linear function `ℓ` and a soft direction `E`. With `lam = ℓ(d) / ℓ(E)` and
`d' = d - lam E` the squares of the forms are divided: the part of `d'` is bounded by the lifting lemma with a form `k` that need not be small in the soft direction, and the
mixed part has the factor `lam² ≤ lm²`. The rest is a quadratic function `QF` of `(d, lam)`: if it is positive, then the energy is larger than `Es`.
-/

@[expose] public section

namespace CAP.Slab
open Finset

/-- The scalar product of two displacements. -/
def dt (n : ℕ) (u v : ℕ → ℕ → ℝ) : ℝ := ∑ i ∈ range n, ∑ a ∈ range 3, u i a * v i a
theorem dt_ip (n : ℕ) (u v : ℕ → ℕ → ℝ) : dt n u v = ∑ i ∈ range n, ip (u i) (v i) := by
  unfold dt ip
  exact sum_congr rfl fun i _ => by simp only [sum_range_succ, range_zero, sum_empty, zero_add]
theorem dt_comm (n : ℕ) (u v : ℕ → ℕ → ℝ) : dt n u v = dt n v u := sum_congr rfl fun i _ => sum_congr rfl fun a _ => mul_comm _ _
theorem dt_lin (n : ℕ) (u v w : ℕ → ℕ → ℝ) (x y : ℝ) : dt n w (fun i a => x * u i a + y * v i a) = x * dt n w u + y * dt n w v := by
  unfold dt
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => by ring
theorem dt_nonneg (n : ℕ) (u : ℕ → ℕ → ℝ) : 0 ≤ dt n u u := sum_nonneg fun i _ => sum_nonneg fun a _ => mul_self_nonneg _
theorem dt_cs (n : ℕ) (u v : ℕ → ℕ → ℝ) : dt n u v ^ 2 ≤ dt n u u * dt n v v := by
  unfold dt
  simp only [← sum_product']
  have h := sum_mul_sq_le_sq_mul_sq (range n ×ˢ range 3) (fun x : ℕ × ℕ => u x.1 x.2) fun x => v x.1 x.2
  simpa only [sq] using h

/-- **The norm of an oblique projection**: `d' = d - lam E` with `ℓ(d') = 0`. -/
theorem oblique {n : ℕ} {l E d' : ℕ → ℕ → ℝ} (h0 : dt n l d' = 0) (lam : ℝ) (hl : 0 < dt n l l) :
    dt n d' d' * dt n l E ^ 2 ≤ dt n l l * dt n E E * dt n (fun i a => d' i a + lam * E i a) (fun i a => d' i a + lam * E i a) := by
  set a := dt n d' d' with ha
  set b := dt n d' E with hb
  set L := dt n l l
  set G := dt n E E
  set q := dt n l E with hq
  have e1 : dt n (fun i a => d' i a + lam * E i a) (fun i a => d' i a + lam * E i a) = a + 2 * lam * b + lam ^ 2 * G := by
    have f : (fun i a => d' i a + lam * E i a) = fun i a => 1 * d' i a + lam * E i a := by funext i a; ring
    rw [f, dt_lin, dt_comm n (fun i a => 1 * d' i a + lam * E i a) d', dt_comm n (fun i a => 1 * d' i a + lam * E i a) E, dt_lin, dt_lin, dt_comm n E d', ← ha, ← hb]; ring
  have e2 : dt n d' (fun i a => L * E i a + -q * l i a) = L * b := by rw [dt_lin, dt_comm n d' l, h0]; ring
  have e3 : dt n (fun i a => L * E i a + -q * l i a) (fun i a => L * E i a + -q * l i a) = L * (L * G - q ^ 2) := by
    rw [dt_lin, dt_comm n (fun i a => L * E i a + -q * l i a) E, dt_comm n (fun i a => L * E i a + -q * l i a) l, dt_lin, dt_lin, dt_comm n E l]; ring
  have cs := dt_cs n d' fun i a => L * E i a + -q * l i a
  rw [e2, e3] at cs
  have c1 : L * b ^ 2 ≤ a * (L * G - q ^ 2) := by
    refine le_of_mul_le_mul_left ?_ hl
    nlinarith
  rw [e1]
  nlinarith [mul_nonneg hl.le (sq_nonneg (b + lam * G))]

/-- The mixed form of a pair. -/
def yp (A : ℕ → ℕ → ℕ → ℕ → ℝ) (E w : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ := ∑ e ∈ range 3, ∑ f ∈ range 3, A i j e f * (E i e - E j e) * (w i f - w j f)
theorem zp_split {A : ℕ → ℕ → ℕ → ℕ → ℝ} (hA : ∀ i j e f, A i j e f = A i j f e) (d E : ℕ → ℕ → ℝ) (lam : ℝ) (i j : ℕ) :
    zp A d i j = zp A (fun i a => d i a - lam * E i a) i j + lam * yp A E (fun i a => 2 * d i a - lam * E i a) i j := by
  unfold zp yp
  simp only [sum_range_succ, range_zero, sum_empty, zero_add]
  rw [hA i j 1 0, hA i j 2 0, hA i j 2 1]
  ring
theorem split_sq {a b δ : ℝ} (hδ : 0 < δ) : (a + b) ^ 2 ≤ (1 + δ) * a ^ 2 + (1 + 1 / δ) * b ^ 2 := by
  have : (1 + δ) * a ^ 2 + (1 + 1 / δ) * b ^ 2 - (a + b) ^ 2 = (δ * a - b) ^ 2 / δ := by field_simp; ring
  have := div_nonneg (sq_nonneg (δ * a - b)) hδ.le
  linarith

/-- The three equations of the rotations. -/
def ga (n : ℕ) (c d : ℕ → ℕ → ℝ) (p q : ℕ) : ℝ := ∑ i ∈ range n, (c i p * d i q - c i q * d i p)

/-- **The quadratic function of a slab.** -/
noncomputable def QF (n : ℕ) (c u v3 v5 v8 al be : ℕ → ℕ → ℝ) (μ ω : ℝ) (k : ℕ → ℕ → ℕ → ℕ → ℝ) (E l : ℕ → ℕ → ℝ) (Θ B π kd kc t lm Es : ℝ) (d : ℕ → ℕ → ℝ) (lam : ℝ) : ℝ :=
  ∑ i ∈ range n, ∑ j ∈ range n, (if i = j then 0 else pf c u v3 v5 v8 d i j) + 32 * μ * ∑ i ∈ range n, ip (c i) (d i) ^ 2 +
    ω * (ga n c d 0 1 ^ 2 + ga n c d 1 2 ^ 2 + ga n c d 2 0 ^ 2) - Θ * qf n k (fun i a => d i a - lam * E i a) -
    B * ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), yp (fm c al be) E (fun i a => 2 * d i a - lam * E i a) i j ^ 2 + π * (dt n l d - lam * dt n l E) ^ 2 +
    kd * dt n d d + kc + t * (lam ^ 2 - lm ^ 2) - 24 * Es - (n ^ 2 / 2 ^ 36 + n / 2 ^ 34) - (n / 2 ^ 25 + 1 / 2 ^ 13) * dt n d d

/-- the data of the lifting lemma for the forms of a centre -/
structure Lift (n : ℕ) (A N k : ℕ → ℕ → ℕ → ℕ → ℝ) (w : ℕ → ℕ → ℝ) (Cl Γ : ℝ) : Prop where
  hC : 0 < Cl
  hΓ : 0 < Γ
  N0 : ∀ e k f, N n e k f = 0
  N1 : ∀ i e f, N i e n f = 0
  Ns : ∀ i e k f, N k f i e = N i e k f
  w0 : ∀ i j, 0 < w i j
  ws : ∀ i j, w j i = w i j
  hN : ∀ a d : ℕ → ℕ → ℝ, 2 * Cl * ∑ i ∈ range n, ∑ e ∈ range 3, a i e * d i e ≤ qf n N a + qf n k d
  hw : ∀ i < n + 1, ∀ j < n + 1, 2 * (rowp n A N w i j + rowp n A N w j i) ≤ Γ * w i j

section
open scoped RealInnerProductSpace
variable {n : ℕ} {Y : Fin n → V} {c d : ℕ → ℕ → ℝ} {K0 r0 μ : ℝ} {u v3 v5 v8 al be τ : ℕ → ℕ → ℝ}

/-- **The energy in a slab.** -/
theorem slab_real (hY : ∀ i, ‖Y i‖ = 1) (sy : Stat Y) (r1 : 0 < r0) (sep : ∀ i j, i ≠ j → r0 ≤ ‖Y i - Y j‖) (C : Cen n K0 r0 c u v3 v5 v8 al be τ μ) (H : Disp Y c d)
    (als : ∀ i j, al j i = al i j) (bes : ∀ i j, be j i = be i j)
    {N k : ℕ → ℕ → ℕ → ℕ → ℝ} {w : ℕ → ℕ → ℝ} {Cl Γ : ℝ} (L : Lift n (fm c al be) N k w Cl Γ) {E l : ℕ → ℕ → ℝ} (En : ∀ a, E n a = 0)
    {R2 δ ob Θ B π ω kd kc t lm Es : ℝ} (hK : 0 ≤ K0) (hR : 2 * R2 ≤ K0 ^ 2) (hR1 : R2 ≤ 1) (hd : dt n d d ≤ R2) (hδ : 0 < δ) (l0 : 0 < dt n l l) (q0 : 0 < dt n l E)
    (hob : dt n l l * dt n E E ≤ ob * dt n l E ^ 2) (hΘ : 4 * (1 + δ) * (Γ * (ob * R2)) ≤ Θ * Cl ^ 2) (hB : 4 * (1 + 1 / δ) * lm ^ 2 ≤ B) (hl : |dt n l d| ≤ lm * dt n l E)
    (g1 : ga n c d 0 1 = 0) (g2 : ga n c d 1 2 = 0) (g3 : ga n c d 2 0 = 0) (hk : kd * dt n d d + kc ≤ 0) (ht : 0 ≤ t)
    (hF : ∀ lam, 0 < QF n c u v3 v5 v8 al be μ ω k E l Θ B π kd kc t lm Es d lam) : Es < en Y := by
  have ips : ∀ v : ℕ → ℝ, 0 ≤ ip v v := fun v => by unfold ip; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have one : ∀ i < n, ip (d i) (d i) ≤ dt n d d := fun i hi => by
    rw [dt_ip]; exact single_le_sum (f := fun i => ip (d i) (d i)) (fun i _ => ips _) (mem_range.mpr hi)
  have pr : ∀ i < n, ∀ j < n, ip (df d i j) (df d i j) ≤ K0 ^ 2 := fun i hi j hj => by
    have tw : ip (df d i j) (df d i j) ≤ 2 * (ip (d i) (d i) + ip (d j) (d j)) := by
      unfold ip df; nlinarith [sq_nonneg (d i 0 + d j 0), sq_nonneg (d i 1 + d j 1), sq_nonneg (d i 2 + d j 2)]
    rcases eq_or_ne i j with rfl | h
    · have : ip (df d i i) (df d i i) = 0 := by unfold ip df; ring
      rw [this]; positivity
    · have : ip (d i) (d i) + ip (d j) (d j) ≤ dt n d d := by
        rw [dt_ip, ← sum_pair (f := fun i => ip (d i) (d i)) h]
        exact sum_le_sum_of_subset_of_nonneg (fun x hx => by
          rcases mem_insert.mp hx with rfl | hx
          · exact mem_range.mpr hi
          · rw [mem_singleton.mp hx]; exact mem_range.mpr hj) fun i _ _ => ips _
      linarith
  have low := sum_lower hY sy r1 sep C H hK pr fun i hi => (one i hi).trans (hd.trans hR1)
  rw [← dt_ip] at low
  -- the soft coordinate
  set lam := dt n l d / dt n l E with hlam
  have ld : dt n l d = lam * dt n l E := by rw [hlam, div_mul_cancel₀ _ q0.ne']
  have lm1 : |lam| ≤ lm := by rw [hlam, abs_div, abs_of_pos q0, div_le_iff₀ q0]; exact hl
  have lm2 : lam ^ 2 ≤ lm ^ 2 := by rw [← sq_abs lam]; exact pow_le_pow_left₀ (abs_nonneg _) lm1 2
  let d' : ℕ → ℕ → ℝ := fun i a => d i a - lam * E i a
  have l' : dt n l d' = 0 := by
    have := dt_lin n d E l 1 (-lam)
    have e : (fun i a => 1 * d i a + -lam * E i a) = d' := by funext i a; show _ = d i a - lam * E i a; ring
    rw [e, ld] at this; rw [this]; ring
  have back : (fun i a => d' i a + lam * E i a) = d := by funext i a; show d i a - lam * E i a + lam * E i a = _; ring
  have ob1 := oblique (n := n) (E := E) l' lam l0
  rw [back] at ob1
  have k0 : 0 ≤ qf n k d' := by
    have := L.hN (fun _ _ => 0) d'
    have z : qf n N (fun _ _ => 0) = 0 := by unfold qf; simp
    rw [z] at this; simpa using this
  have dd : dt n d' d' ≤ ob * R2 := by
    have q2 : 0 < dt n l E ^ 2 := by positivity
    refine le_of_mul_le_mul_right ?_ q2
    have a := mul_le_mul_of_nonneg_right hob (dt_nonneg n d)
    have obp : 0 ≤ ob * dt n l E ^ 2 := (mul_nonneg l0.le (dt_nonneg n E)).trans hob
    have b := mul_le_mul_of_nonneg_left hd obp
    linarith
  have lp := lift_pairs L.hC L.hΓ L.N0 L.N1 L.Ns (fun i j g e => by unfold fm df; rw [als, bes]; ring) L.w0 L.ws L.hN L.hw (d := d')
    (fun e => by show d n e - lam * E n e = 0; rw [H.dn, En]; ring)
  -- the squares of the forms
  set F := fm c al be with hF'
  have sp : 4 * ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), zp F d i j ^ 2 ≤ 4 * (1 + δ) * ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), zp F d' i j ^ 2 +
      4 * (1 + 1 / δ) * lam ^ 2 * ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), yp F E (fun i a => 2 * d i a - lam * E i a) i j ^ 2 := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    have fs : ∀ i j e f, F i j e f = F i j f e := fun i j e f => by
      rw [hF']; unfold fm
      by_cases h : e = f
      · rw [h]
      · rw [if_neg h, if_neg (Ne.symm h)]; ring
    rw [zp_split fs d E lam i j]
    have := split_sq (a := zp F (fun i a => d i a - lam * E i a) i j) (b := lam * yp F E (fun i a => 2 * d i a - lam * E i a) i j) hδ
    rw [mul_pow] at this
    show _ ≤ 4 * (1 + δ) * zp F (fun i a => d i a - lam * E i a) i j ^ 2 + _
    linarith
  have s1 : 4 * (1 + δ) * ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), zp F d' i j ^ 2 ≤ Θ * qf n k d' := by
    have c2 : 0 < Cl ^ 2 := pow_pos L.hC 2
    refine le_of_mul_le_mul_left ?_ c2
    have a : Γ * (∑ i ∈ range n, ∑ a ∈ range 3, d' i a ^ 2) * qf n k d' ≤ Γ * (ob * R2) * qf n k d' := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ L.hΓ.le) k0
      refine le_trans (le_of_eq ?_) dd
      exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => sq _
    have b := mul_le_mul_of_nonneg_left (lp.trans a) (show 0 ≤ 4 * (1 + δ) by positivity)
    have e := mul_le_mul_of_nonneg_right hΘ k0
    linarith
  have s2 : 4 * (1 + 1 / δ) * lam ^ 2 * ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), yp F E (fun i a => 2 * d i a - lam * E i a) i j ^ 2 ≤
      B * ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), yp F E (fun i a => 2 * d i a - lam * E i a) i j ^ 2 :=
    mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left lm2 (by positivity)).trans hB) (sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _)
  have t1 : t * (lam ^ 2 - lm ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht (by linarith)
  have pos := hF lam
  unfold QF at pos
  rw [g1, g2, g3, ld, sub_self] at pos
  have e' : qf n k (fun i a => d i a - lam * E i a) = qf n k d' := rfl
  rw [e'] at pos
  linarith
end
end CAP.Slab
