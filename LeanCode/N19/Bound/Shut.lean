import N19.Bound.Energy

/-! # Leaves and trees: a minimizer in a box is close to one of the balls

`Shut T h N lo hi`: a minimizer with the hull `h` and the products of its edges in the ranges `lo, hi` on the axis `T` has the property `N`. For a hull that
is excluded `N` is false; otherwise it says that the configuration lies in one of the balls `G < ρ`. -/
noncomputable section
namespace N19.Hull
open Finset CAP.Face CAP.Face.K CaseGeometry
open scoped RealInnerProductSpace
attribute [local irreducible] CAP.Face.pk

/-- the facts on minimizers that the certificates use -/
structure Known : Prop where
  h07 : S07
  h11 : S11
  h15 : S15
  h19 : S19
  h23 : S23

variable {T : List Nd}
/-- the products of the edges are in the ranges -/
def InBox (T : List Nd) (h : Hd) (lo hi : ℕ) (Y : Config) (σ : Equiv.Perm Label) : Prop :=
  ∀ e < 51, InR T (l8 lo e) (l8 hi e) (product Y (lb σ (h.E.getD e (0, 0)).1) (lb σ (h.E.getD e (0, 0)).2))
/-- the hull of `Y` is the triangulation `h`, with the numbering `σ` -/
def HasHull {Y : Config} (A : Faceted Y) (h : Hd) (σ : Equiv.Perm Label) : Prop := ∀ i j, adjacent A.mask (σ i) (σ j) = adjL h i j
def Shut (T : List Nd) (h : Hd) (N : Config → Equiv.Perm Label → Prop) (lo hi : ℕ) : Prop :=
  ∀ Y, minimizes Y → ∀ (A : Faceted Y) (σ : Equiv.Perm Label), HasHull A h σ → InBox T h lo hi Y σ → N Y σ

/-! ### Balls -/
/-- the centre of a ball for the pair `i, j` -/
def ctr (D E : ℕ → ℕ → ℕ) (i j : ℕ) : ℝ := 1 - (D i j : ℝ) / E i j
/-- **What the numbers of a ball mean**: `F` are the weights, unit `2^-15`; `ρ` is the bound for the weighted sum of the squares. -/
structure BallP (b : Bq) (D E F : ℕ → ℕ → ℕ) (ρ : ℝ) : Prop where
  P : BqP b D E F
  z : ∀ i < 19, D i i = 0 ∧ E i i = 0 ∧ F i i = 0
  s : ∀ i < 19, ∀ j < 19, D i j = D j i ∧ E i j = E j i ∧ F i j = F j i
  e : ∀ i < 19, ∀ j < 19, E i j = 3 * F i j ∧ (F i j = 0 → D i j = 0)
  k : (∑ i ∈ range 19, ∑ j ∈ range 19, 3 * (F i j : ℝ) / 2 ^ 27 * (ctr D E i j ^ 2 + 1 / 3)) - ρ ≤ (b.k : ℝ) / 2 ^ 50
/-- the weighted square of the distance of the products -/
def dst (D E F : ℕ → ℕ → ℕ) (Y : Config) (σ : Equiv.Perm Label) : ℝ :=
  ∑ i, ∑ j, 3 * (F (nu σ i) (nu σ j) : ℝ) / 2 ^ 27 * (⟪Y i, Y j⟫ - ctr D E (nu σ i) (nu σ j)) ^ 2

theorem ball_term {D E F : ℕ} (e : E = 3 * F) (z : F = 0 → D = 0) (t : ℝ) :
    (((D : ℝ) - E) * t + F * ((3 * t ^ 2 - 1) / 2)) / 2 ^ 26 = 3 * (F : ℝ) / 2 ^ 27 * ((t - (1 - (D : ℝ) / E)) ^ 2 - ((1 - (D : ℝ) / E) ^ 2 + 1 / 3)) := by
  rcases Nat.eq_zero_or_pos F with h | h
  · subst h; rw [z rfl]; simp at e; subst e; simp
  · have F0 : (0 : ℝ) < F := by exact_mod_cast h
    subst e
    push_cast
    field_simp
    ring

section
variable {σ : Equiv.Perm Label}
theorem sum_nu2 (g : ℕ → ℕ → ℝ) : ∑ x : Label, ∑ y : Label, g (nu σ x) (nu σ y) = ∑ i ∈ range 19, ∑ j ∈ range 19, g i j := by
  rw [← sum_nu (σ := σ) fun i => ∑ j ∈ range 19, g i j]
  exact sum_congr rfl fun x _ => sum_nu (σ := σ) fun j => g (nu σ x) j
theorem P1 (t : ℝ) : Zonal.P 1 t = t := by
  show Zonal.D 1 0 t = t
  rw [Zonal.D_step (by norm_num), show 0 + 1 = 1 from rfl, Zonal.D_eq_top, Zonal.D_hi (by norm_num)]
  simp only [Zonal.top, Zonal.μ, prod_range_succ, range_zero, prod_empty]
  push_cast; ring
theorem P2 (t : ℝ) : Zonal.P 2 t = (3 * t ^ 2 - 1) / 2 := by
  show Zonal.D 2 0 t = _
  rw [Zonal.D_step (by norm_num), show 0 + 1 = 1 from rfl, show 0 + 2 = 2 from rfl, Zonal.D_step (n := 2) (k := 1) (by norm_num), show 1 + 1 = 2 from rfl, Zonal.D_eq_top, Zonal.D_hi (by norm_num)]
  simp only [Zonal.top, Zonal.μ, prod_range_succ, range_zero, prod_empty]
  push_cast; ring
/-- the sum of the numbers of the balls with their multipliers -/
def lsum (G : Bq → ℕ → ℕ → ℕ) (l : List (ℕ × Bq)) (i j : ℕ) : ℝ := (((l.map fun p => p.1 * G p.2 i j).sum : ℕ) : ℝ)
theorem lsum_cons (G : Bq → ℕ → ℕ → ℕ) (x : ℕ × Bq) (l : List (ℕ × Bq)) (i j : ℕ) : lsum G (x :: l) i j = (x.1 : ℝ) * (G x.2 i j : ℝ) + lsum G l i j := by
  unfold lsum; rw [List.map_cons, List.sum_cons]; push_cast; ring
/-- the further terms of a list of balls for a pair with the product `t` -/
def bterm (D E F : Bq → ℕ → ℕ → ℕ) (l : List (ℕ × Bq)) (i j : ℕ) (t : ℝ) : ℝ := ((lsum D l i j - lsum E l i j) * t + lsum F l i j * ((3 * t ^ 2 - 1) / 2)) / 2 ^ 26
theorem bal_term (D E F : Bq → ℕ → ℕ → ℕ) (l : List (ℕ × Bq)) (i j : ℕ) (t : ℝ) :
    ∑ k ∈ range 6, (balA D E F l k i j : ℝ) / 2 ^ 26 * Zonal.P (k + 1) t = bterm D E F l i j t := by
  have b0 : (balA D E F l 0 i j : ℝ) = lsum D l i j - lsum E l i j := by unfold balA lsum; rw [if_pos rfl, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  have b1 : (balA D E F l 1 i j : ℝ) = lsum F l i j := by unfold balA lsum; rw [if_neg (by norm_num), if_pos rfl, Int.cast_natCast]
  have b2 : ∀ k, 2 ≤ k → (balA D E F l k i j : ℝ) = 0 := fun k hk => by unfold balA; rw [if_neg (by omega), if_neg (by omega)]; norm_num
  simp only [sum_range_succ, range_zero, sum_empty]
  rw [b0, b1, b2 2 le_rfl, b2 3 (by norm_num), b2 4 (by norm_num), b2 5 (by norm_num), P1, P2]
  unfold bterm; ring
/-- one ball -/
theorem ball_one {Y : Config} {b : Bq} {D E F : ℕ → ℕ → ℕ} {ρ : ℝ} (B : BallP b D E F ρ) :
    dst D E F Y σ - ρ - (b.k : ℝ) / 2 ^ 50 ≤
      ∑ i : Label, ∑ j : Label, (((D (nu σ i) (nu σ j) : ℝ) - E (nu σ i) (nu σ j)) * ⟪Y i, Y j⟫ + F (nu σ i) (nu σ j) * ((3 * ⟪Y i, Y j⟫ ^ 2 - 1) / 2)) / 2 ^ 26 := by
  have e1 : ∑ i : Label, ∑ j : Label, (((D (nu σ i) (nu σ j) : ℝ) - E (nu σ i) (nu σ j)) * ⟪Y i, Y j⟫ + F (nu σ i) (nu σ j) * ((3 * ⟪Y i, Y j⟫ ^ 2 - 1) / 2)) / 2 ^ 26 =
      dst D E F Y σ - ∑ i : Label, ∑ j : Label, 3 * (F (nu σ i) (nu σ j) : ℝ) / 2 ^ 27 * (ctr D E (nu σ i) (nu σ j) ^ 2 + 1 / 3) := by
    unfold dst
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    obtain ⟨e, z⟩ := B.e _ (nu_lt i) _ (nu_lt j)
    rw [ball_term e z]; unfold ctr; ring
  rw [e1, sum_nu2 (σ := σ) fun i j => 3 * (F i j : ℝ) / 2 ^ 27 * (ctr D E i j ^ 2 + 1 / 3)]
  have := B.k
  linarith
/-- the further terms of a list of balls -/
theorem balls_sum {Y : Config} {D E F : Bq → ℕ → ℕ → ℕ} {ρ : Bq → ℝ} : ∀ {l : List (ℕ × Bq)}, (∀ x ∈ l, BallP x.2 (D x.2) (E x.2) (F x.2) (ρ x.2)) →
    (l.map fun p => (p.1 : ℝ) * (dst (D p.2) (E p.2) (F p.2) Y σ - ρ p.2)).sum - (((l.map fun p => p.1 * p.2.k).sum : ℕ) : ℝ) / 2 ^ 50 ≤
      ∑ i : Label, ∑ j : Label, ∑ k ∈ range 6, (balA D E F l k (nu σ i) (nu σ j) : ℝ) / 2 ^ 26 * Zonal.P (k + 1) ⟪Y i, Y j⟫ := by
  intro l
  simp only [bal_term]
  induction l with
  | nil => intro _; simp [bterm, lsum]
  | cons x l ih =>
    intro h
    have i1 := ih fun y hy => h y (by simp [hy])
    have m := mul_le_mul_of_nonneg_left (ball_one (σ := σ) (Y := Y) (h x (by simp))) (Nat.cast_nonneg (α := ℝ) x.1)
    have sp : ∑ i : Label, ∑ j : Label, bterm D E F (x :: l) (nu σ i) (nu σ j) ⟪Y i, Y j⟫ =
        (x.1 : ℝ) * (∑ i : Label, ∑ j : Label, (((D x.2 (nu σ i) (nu σ j) : ℝ) - E x.2 (nu σ i) (nu σ j)) * ⟪Y i, Y j⟫ + F x.2 (nu σ i) (nu σ j) * ((3 * ⟪Y i, Y j⟫ ^ 2 - 1) / 2)) / 2 ^ 26) +
        ∑ i : Label, ∑ j : Label, bterm D E F l (nu σ i) (nu σ j) ⟪Y i, Y j⟫ := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      unfold bterm
      rw [lsum_cons, lsum_cons, lsum_cons]; ring
    rw [sp]
    simp only [List.map_cons, List.sum_cons]
    push_cast at i1 m ⊢
    have r : (x.1 : ℝ) * (dst (D x.2) (E x.2) (F x.2) Y σ - ρ x.2 - (x.2.k : ℝ) / 2 ^ 50) =
        x.1 * (dst (D x.2) (E x.2) (F x.2) Y σ - ρ x.2) - x.1 * (x.2.k : ℝ) / 2 ^ 50 := by ring
    rw [r] at m
    rw [add_div]
    linarith
end

/-! ### A leaf -/
/-- **A certificate closes its box.** `N` holds in every ball of the certificate. -/
theorem cert_shut (K : Known) {far n' : ℕ} {R : List Row} {hats : List ℕ} {p : ℕ → ℝ} {s0 o1 o2 oc : ℕ} {q : Cq} (P : CqP leg 180960000 far n' T R hats p s0 o1 o2 oc q)
    (Q : CqF q s0 o1 o2 oc) (U2 : U * 2 ^ 51 ≤ q.U2) (p0 : p 0 ≤ -1) (p1 : conp% ≤ p n') {h : Hd} (H : HdP h) {lo hi : ℕ} {l : Lq} {Bs : List Bq} {D E F : Bq → ℕ → ℕ → ℕ} {ρ : Bq → ℝ}
    (hb : ∀ b ∈ Bs, BallP b (D b) (E b) (F b) (ρ b)) {N : Config → Equiv.Perm Label → Prop}
    (hN : ∀ b ∈ Bs, ∀ Y σ, dst (D b) (E b) (F b) Y σ < ρ b → N Y σ) {s : ℕ → ℕ → ℕ → ℕ} {tr : ℕ → ℕ → ℝ} {tu Ks : ℕ → ℕ}
    (t : Cert leg 180960000 n' T hats p s0 o1 o2 oc q h lo hi l Bs D E F s tr tu Ks) : Shut T h N lo hi := by
  have mem : ∀ x ∈ List.zip l.mu Bs, x.2 ∈ Bs := fun x hx => (List.of_mem_zip (a := x.1) (b := x.2) hx).2
  have hb : ∀ x ∈ List.zip l.mu Bs, BallP x.2 (D x.2) (E x.2) (F x.2) (ρ x.2) := fun x hx => hb _ (mem x hx)
  intro Y hY A σ hσ box
  have e := cert_energy K.h11 K.h15 K.h19 K.h23 hY A H hσ P Q p0 p1 box (fun x hx => (hb x hx).P) (fun x hx => (hb x hx).z) (fun x hx => (hb x hx).s) t
  have b := balls_sum (Y := Y) (σ := σ) hb
  have lt := (K.h07 Y hY).1
  by_contra no
  have far : ∀ x ∈ (List.zip l.mu Bs), 0 ≤ (x.1 : ℝ) * (dst (D x.2) (E x.2) (F x.2) Y σ - ρ x.2) := fun x hx =>
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (not_lt.mp fun h => no (hN _ (mem x hx) Y σ h)))
  have s : 0 ≤ ((List.zip l.mu Bs).map fun p => (p.1 : ℝ) * (dst (D p.2) (E p.2) (F p.2) Y σ - ρ p.2)).sum :=
    List.sum_nonneg fun y hy => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact far x hx
  rw [add_div] at e
  have u : U * 2 ≤ (q.U2 : ℝ) / 2 ^ 50 := by rw [le_div_iff₀ (by positivity)]; linarith
  linarith
/-- **A leaf certificate that passes the test closes its box.** `N` holds in every ball of the certificate. -/
theorem leaf (K : Known) {far n' : ℕ} {R : List Row} {hats : List ℕ} {p : ℕ → ℝ} {s0 o1 o2 oc : ℕ} {q : Cq} (P : CqP leg 180960000 far n' T R hats p s0 o1 o2 oc q)
    (Q : CqF q s0 o1 o2 oc) (U2 : U * 2 ^ 51 ≤ q.U2) (p0 : p 0 ≤ -1) (p1 : conp% ≤ p n') {h : Hd} (H : HdP h) {lo hi : ℕ} {l : Lq} {Bs : List Bq} {D E F : Bq → ℕ → ℕ → ℕ} {ρ : Bq → ℝ}
    (hb : ∀ b ∈ Bs, BallP b (D b) (E b) (F b) (ρ b)) {N : Config → Equiv.Perm Label → Prop}
    (hN : ∀ b ∈ Bs, ∀ Y σ, dst (D b) (E b) (F b) Y σ < ρ b → N Y σ) (t : leafF q (hqOf h) Bs lo hi l = true) : Shut T h N lo hi :=
  let ⟨_, _, _, C, _⟩ := leafF_sound P (ends_ok H).1 (ends_ok H).2 H.lE H.lF (fun f hf => (H.F f hf).2.1) (fun x hx => (hb x.2 (List.of_mem_zip (a := x.1) (b := x.2) hx).2).P) t
  cert_shut K P Q U2 p0 p1 H hb hN C
/-! ### Trees -/
theorem l8_eq (T i : ℕ) : l8 T i = T / 256 ^ i % 256 := by
  show (T >>> (8 * i)) % 256 = _
  rw [Nat.shiftRight_eq_div_pow, pow_mul]; norm_num
theorem l8_set {T e c : ℕ} (hc : c < 256) (i : ℕ) : l8 (set8 T e c) i = if i = e then c else l8 T i := by
  have p0 : 0 < 256 ^ e := by positivity
  have s : set8 T e c = T % 256 ^ e + 256 ^ e * (c + 256 * (T / 256 ^ e / 256)) := by
    show T - l8 T e * 2 ^ (8 * e) + c * 2 ^ (8 * e) = _
    rw [l8_eq, pow_mul, show (2 : ℕ) ^ 8 = 256 by norm_num]
    have h1 := Nat.mod_add_div T (256 ^ e)
    have h2 := Nat.mod_add_div (T / 256 ^ e) 256
    generalize T / 256 ^ e % 256 = d at *
    generalize T / 256 ^ e / 256 = g at *
    rw [← h2] at h1
    generalize T % 256 ^ e = m at *
    rw [← h1, show m + 256 ^ e * (d + 256 * g) = (m + 256 ^ e * (256 * g)) + d * 256 ^ e by ring, Nat.add_sub_cancel]; ring
  rw [l8_eq, l8_eq, s]
  rcases lt_trichotomy i e with h | rfl | h
  · rw [if_neg h.ne]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    have key : ∀ x, x / 256 ^ i % 256 = x % 256 ^ (i + k + 1) / 256 ^ i % 256 := fun x => by
      rw [show i + k + 1 = i + (k + 1) by ring, pow_add, Nat.mod_mul_right_div_self, pow_succ', Nat.mod_mul_right_mod]
    rw [key, Nat.add_mul_mod_self_left, Nat.mod_mod, ← key]
  · rw [if_pos rfl, Nat.add_mul_div_left _ _ p0, Nat.div_eq_of_lt (Nat.mod_lt _ p0), zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  · rw [if_neg h.ne']
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [show e + k + 1 = e + 1 + k by ring, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ p0, Nat.div_eq_of_lt (Nat.mod_lt _ p0), zero_add, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hc, zero_add]

/-- **Cut of a range at a node.** -/
theorem Shut.cut {h : Hd} {N : Config → Equiv.Perm Label → Prop} {lo hi e c lo' hi' : ℕ} (a : Shut T h N lo hi') (b : Shut T h N lo' hi) (hc : c < 255)
    (h1 : hi' = set8 hi e (c + 1)) (h2 : lo' = set8 lo e c) : Shut T h N lo hi := by
  subst h1 h2
  intro Y hY A σ hσ box
  rcases Nat.lt_or_ge e 51 with he | he
  · obtain ⟨i, i0, i1, ix⟩ := box e he
    rcases Nat.lt_or_ge i c with l | l
    · refine a Y hY A σ hσ fun e' he' => ?_
      rw [l8_set (by omega)]
      split_ifs with q
      · subst q; exact ⟨i, i0, by omega, ix⟩
      · exact box e' he'
    · refine b Y hY A σ hσ fun e' he' => ?_
      rw [l8_set (by omega)]
      split_ifs with q
      · subst q; exact ⟨i, l, i1, ix⟩
      · exact box e' he'
  · refine a Y hY A σ hσ fun e' he' => ?_
    rw [l8_set (by omega), if_neg (by omega)]; exact box e' he'

/-- An automorphism of a triangulation, as a permutation of the points and of the edges. -/
structure Aut (h : Hd) where
  p : Equiv.Perm Label
  g : List ℕ
  adj : ∀ i j, adjL h (p i) (p j) = adjL h i j
  lt : ∀ e < 51, sl g e < 51
  edge : ∀ e < 51, Jn (h.E.getD (sl g e) (0, 0)).1 (h.E.getD (sl g e) (0, 0)).2 (p (Fin.ofNat 19 (h.E.getD e (0, 0)).1)).val (p (Fin.ofNat 19 (h.E.getD e (0, 0)).2)).val
  onto : ∀ q < 51, ∃ e < 51, sl g e = q

/-- **A box whose image is contained in a closed box is closed.** -/
theorem Shut.image {h : Hd} {N : Config → Equiv.Perm Label → Prop} (g : Aut h) (hN : ∀ Y σ, N Y (g.p.symm.trans σ) → N Y σ) {lo hi lo' hi' : ℕ} (a : Shut T h N lo' hi')
    (t : inK 51 g.g lo hi lo' hi' = true) : Shut T h N lo hi := by
  intro Y hY A σ hσ box
  refine hN Y σ (a Y hY A (g.p.symm.trans σ) (fun i j => ?_) fun q hq => ?_)
  · have := g.adj (g.p.symm i) (g.p.symm j)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
    rw [this]; exact hσ _ _
  · obtain ⟨e, he, rfl⟩ := g.onto q hq
    have tt := allN_iff.mp t e he
    rw [band_iff] at tt
    have t1 := Nat.le_of_ble_eq_true tt.1
    have t2 := Nat.le_of_ble_eq_true tt.2
    obtain ⟨i, i0, i1, ix⟩ := box e he
    refine ⟨i, by omega, by omega, ?_⟩
    have key : ∀ x : Label, lb (g.p.symm.trans σ) (g.p x).val = σ x := fun x => by
      unfold lb
      rw [show Fin.ofNat 19 (g.p x).val = g.p x from Fin.ext (Nat.mod_eq_of_lt (g.p x).isLt)]
      show σ (g.p.symm (g.p x)) = _
      rw [Equiv.symm_apply_apply]
    rcases g.edge e he with ⟨j1, j2⟩ | ⟨j1, j2⟩
    · rw [j1, j2, key, key]; exact ix
    · rw [j1, j2, key, key, prod_symm]; exact ix
end N19.Hull
