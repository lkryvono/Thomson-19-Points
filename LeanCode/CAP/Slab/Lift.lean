module

public import CAP.Slab.Energy
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Squares of quadratic forms

`lift`: for quadratic forms `z s = ∑ Φ s r c · d r · d c`, a bound `2 C ⟨a, d⟩ ≤ N a + K d` and a bound of the matrix of the traces `Φ s N Φ t` give
`C² ∑ (z s)² ≤ Γ |d|² K d`. The factor `|d|²` makes the soft directions of `K` harmless.

`lift_pairs`: the forms of the pairs of points. The points `0, …, n - 1` are completed by a point `n` that does not move, so that the forms of single points
are forms of pairs. The bound of the matrix of the traces is a bound of its rows with weights (Perron): a trace vanishes unless the two pairs share a point.
-/

@[expose] public section

namespace CAP.Slab
open Finset

section
variable {S I : Type*} [Fintype S] [Fintype I]

/-- The value of a feature. -/
def zf (Φ : S → I → I → ℝ) (d : I → ℝ) (s : S) : ℝ := ∑ r, ∑ c, Φ s r c * d r * d c

/-- The trace of `Φ s · N · Φ t`. -/
def tr (Φ : S → I → I → ℝ) (N : I → I → ℝ) (s t : S) : ℝ := ∑ r, ∑ c, ∑ c', Φ s r c * Φ t r c' * N c c'

theorem lift (Φ : S → I → I → ℝ) (N : I → I → ℝ) (K : (I → ℝ) → ℝ) (hK : ∀ (c : ℝ) d, K (fun r => c * d r) = c ^ 2 * K d) {C Γ : ℝ}
    (hC : 0 < C) (hΓ : 0 < Γ) (hN : ∀ a d : I → ℝ, 2 * C * ∑ r, a r * d r ≤ ∑ c, ∑ c', a c * N c c' * a c' + K d)
    (hG : ∀ v : S → ℝ, ∑ s, ∑ t, v s * v t * tr Φ N s t ≤ Γ * ∑ s, v s ^ 2) (d : I → ℝ) :
    C ^ 2 * ∑ s, zf Φ d s ^ 2 ≤ Γ * (∑ r, d r ^ 2) * K d := by
  set z := zf Φ d with hz
  have one := fun r : I => hN (fun c => ∑ s, z s * Φ s r c) fun c => Γ / C * d r * d c
  have sum := sum_le_sum fun r (_ : r ∈ univ) => one r
  rw [sum_add_distrib] at sum
  have l : ∑ r, 2 * C * ∑ c, (∑ s, z s * Φ s r c) * (Γ / C * d r * d c) = 2 * Γ * ∑ s, z s ^ 2 := by
    have : ∀ r, 2 * C * ∑ c, (∑ s, z s * Φ s r c) * (Γ / C * d r * d c) = ∑ s, 2 * Γ * z s * ∑ c, Φ s r c * d r * d c := by
      intro r
      simp only [mul_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun s _ => sum_congr rfl fun c _ => ?_
      field_simp
    rw [sum_congr rfl fun r _ => this r, sum_comm, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [← mul_sum]
    change 2 * Γ * z s * zf Φ d s = _
    rw [← hz]; ring
  have m : ∑ r, ∑ c, ∑ c', (∑ s, z s * Φ s r c) * N c c' * (∑ s, z s * Φ s r c') = ∑ s, ∑ t, z s * z t * tr Φ N s t := by
    have a : ∀ r c c', (∑ s, z s * Φ s r c) * N c c' * (∑ s, z s * Φ s r c') = ∑ s, ∑ t, z s * z t * (Φ s r c * Φ t r c' * N c c') := by
      intro r c c'
      rw [sum_mul, sum_mul]
      refine sum_congr rfl fun s _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun t _ => by ring
    simp only [a, tr, mul_sum]
    have b : ∀ r c, ∑ c', ∑ s, ∑ t, z s * z t * (Φ s r c * Φ t r c' * N c c') = ∑ s, ∑ t, ∑ c', z s * z t * (Φ s r c * Φ t r c' * N c c') := by
      intro r c; rw [sum_comm]; exact sum_congr rfl fun s _ => sum_comm
    have b' : ∀ r, ∑ c, ∑ s, ∑ t, ∑ c', z s * z t * (Φ s r c * Φ t r c' * N c c') = ∑ s, ∑ t, ∑ c, ∑ c', z s * z t * (Φ s r c * Φ t r c' * N c c') := by
      intro r; rw [sum_comm]; exact sum_congr rfl fun s _ => sum_comm
    simp only [b, b']
    rw [sum_comm]; exact sum_congr rfl fun s _ => sum_comm
  have k : ∑ r, K (fun c => Γ / C * d r * d c) = (Γ / C) ^ 2 * (∑ r, d r ^ 2) * K d := by
    rw [mul_sum, sum_mul]
    exact sum_congr rfl fun r _ => by rw [hK]; ring
  rw [l, m, k] at sum
  have g := hG z
  have f : Γ * ∑ s, z s ^ 2 ≤ (Γ / C) ^ 2 * (∑ r, d r ^ 2) * K d := by linarith
  have f := mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ C ^ 2 / Γ)
  calc C ^ 2 * ∑ s, z s ^ 2 = C ^ 2 / Γ * (Γ * ∑ s, z s ^ 2) := by field_simp
    _ ≤ _ := f
    _ = _ := by field_simp
end

section
variable {S : Type*} [Fintype S] {n : ℕ}

/-- A feature of the difference of two points: `Φ (p, e) (q, f) = X p · X q · A e f`. -/
def prodF (X : S → Fin n → ℝ) (A : S → Fin 3 → Fin 3 → ℝ) (s : S) (r c : Fin n × Fin 3) : ℝ := X s r.1 * X s c.1 * A s r.2 c.2

omit [Fintype S] in
theorem zf_prod (X : S → Fin n → ℝ) (A : S → Fin 3 → Fin 3 → ℝ) (d : Fin n × Fin 3 → ℝ) (s : S) :
    zf (prodF X A) d s = ∑ e, ∑ f, A s e f * (∑ p, X s p * d (p, e)) * ∑ q, X s q * d (q, f) := by
  have h : ∀ e f, A s e f * (∑ p, X s p * d (p, e)) * ∑ q, X s q * d (q, f) = ∑ p, ∑ q, X s p * X s q * A s e f * d (p, e) * d (q, f) := by
    intro e f
    rw [mul_assoc, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun q _ => by ring
  simp only [h, zf, prodF, Fintype.sum_prod_type]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  rw [sum_comm]
  refine Eq.trans (sum_congr rfl fun p _ => sum_comm) ?_
  rw [sum_comm]

omit [Fintype S] in
theorem tr_prod (X : S → Fin n → ℝ) (A : S → Fin 3 → Fin 3 → ℝ) (N : Fin n × Fin 3 → Fin n × Fin 3 → ℝ) (s t : S) :
    tr (prodF X A) N s t = (∑ p, X s p * X t p) * ∑ g, ∑ e, ∑ f, A s g e * A t g f * ∑ p, ∑ q, X s p * X t q * N (p, e) (q, f) := by
  simp only [tr, prodF, Fintype.sum_prod_type]
  rw [sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_sum]
  have : ∀ q, ∑ q', ∑ f, X s p * X s q * A s g e * (X t p * X t q' * A t g f) * N (q, e) (q', f) =
      ∑ f, ∑ q', X s p * X s q * A s g e * (X t p * X t q' * A t g f) * N (q, e) (q', f) := fun q => sum_comm
  rw [sum_congr rfl fun q _ => this q, sum_comm]
  refine sum_congr rfl fun f _ => ?_
  simp only [mul_sum]
  exact sum_congr rfl fun q _ => sum_congr rfl fun q' _ => by ring
end


/-- A bound of a symmetric matrix by its rows with positive weights. -/
theorem perron {S : Type*} [Fintype S] {T : S → S → ℝ} {w : S → ℝ} {Γ : ℝ} (hw : ∀ s, 0 < w s) (sy : ∀ s t, T s t = T t s) (h : ∀ s, ∑ t, |T s t| * w t ≤ Γ * w s)
    (v : S → ℝ) : ∑ s, ∑ t, v s * v t * T s t ≤ Γ * ∑ s, v s ^ 2 := by
  have one : ∀ s t, v s * v t * T s t ≤ |T s t| * w t * (v s ^ 2 / w s) / 2 + |T s t| * w s * (v t ^ 2 / w t) / 2 := by
    intro s t
    have a := hw s
    have b := hw t
    have q : |v s * v t| ≤ (w t * (v s ^ 2 / w s) + w s * (v t ^ 2 / w t)) / 2 := by
      have e : w t * (v s ^ 2 / w s) + w s * (v t ^ 2 / w t) = ((w t * v s) ^ 2 + (w s * v t) ^ 2) / (w s * w t) := by field_simp
      rw [e, div_div, le_div_iff₀ (by positivity)]
      have c := sq_nonneg (|w t * v s| - |w s * v t|)
      rw [sub_sq, sq_abs, sq_abs] at c
      have d : |w t * v s| * |w s * v t| = |v s * v t| * (w s * w t) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos a, abs_of_pos b]; ring
      nlinarith
    calc v s * v t * T s t ≤ |v s * v t * T s t| := le_abs_self _
      _ = |T s t| * |v s * v t| := by rw [abs_mul, mul_comm]
      _ ≤ |T s t| * ((w t * (v s ^ 2 / w s) + w s * (v t ^ 2 / w t)) / 2) := mul_le_mul_of_nonneg_left q (abs_nonneg _)
      _ = _ := by ring
  have half : ∑ s, ∑ t, |T s t| * w t * (v s ^ 2 / w s) / 2 ≤ Γ * (∑ s, v s ^ 2) / 2 := by
    rw [mul_sum, sum_div]
    refine sum_le_sum fun s _ => ?_
    have a := hw s
    have : ∑ t, |T s t| * w t * (v s ^ 2 / w s) / 2 = (∑ t, |T s t| * w t) * (v s ^ 2 / w s) / 2 := by rw [sum_mul, sum_div]
    rw [this]
    have m := mul_le_mul_of_nonneg_right (h s) (show 0 ≤ v s ^ 2 / w s by positivity)
    have e : Γ * w s * (v s ^ 2 / w s) = Γ * v s ^ 2 := by field_simp
    linarith
  have half' : ∑ s, ∑ t, |T s t| * w s * (v t ^ 2 / w t) / 2 = ∑ s, ∑ t, |T s t| * w t * (v s ^ 2 / w s) / 2 := by
    rw [sum_comm]; exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by rw [sy]
  calc _ ≤ ∑ s, ∑ t, (|T s t| * w t * (v s ^ 2 / w s) / 2 + |T s t| * w s * (v t ^ 2 / w t) / 2) := sum_le_sum fun s _ => sum_le_sum fun t _ => one s t
    _ = _ := by simp only [sum_add_distrib]; rfl
    _ ≤ _ := by rw [half']; linarith

/-! ### The forms of the pairs -/

/-- A quadratic form in the coordinates `d i a`, `i < n`, `a < 3`. -/
def qf (n : ℕ) (M : ℕ → ℕ → ℕ → ℕ → ℝ) (d : ℕ → ℕ → ℝ) : ℝ := ∑ i ∈ range n, ∑ a ∈ range 3, ∑ j ∈ range n, ∑ b ∈ range 3, M i a j b * d i a * d j b
/-- The form of a pair. -/
def zp (A : ℕ → ℕ → ℕ → ℕ → ℝ) (d : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ := ∑ e ∈ range 3, ∑ f ∈ range 3, A i j e f * (d i e - d j e) * (d i f - d j f)
/-- The trace of two pairs with the common point `i`. -/
def trp (A N : ℕ → ℕ → ℕ → ℕ → ℝ) (i j l : ℕ) : ℝ :=
  ∑ g ∈ range 3, ∑ e ∈ range 3, ∑ f ∈ range 3, A i j g e * A i l g f * (N i e i f - N i e l f - N j e i f + N j e l f)
/-- The sum of a row over the pairs with the common point `i`. -/
def rowp (n : ℕ) (A N : ℕ → ℕ → ℕ → ℕ → ℝ) (w : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ := if i < n then ∑ l ∈ range (n + 1), |trp A N i j l| * w i l else 0

/-- The incidence of a pair. -/
def inc {n : ℕ} (s : Fin (n + 1) × Fin (n + 1)) (p : Fin n) : ℝ := (if (p : ℕ) = s.1 then 1 else 0) - (if (p : ℕ) = s.2 then 1 else 0)

theorem sum_one {n : ℕ} {g : ℕ → ℝ} (hg : g n = 0) {i : ℕ} (hi : i < n + 1) : ∑ p : Fin n, (if (p : ℕ) = i then 1 else 0) * g p = g i := by
  rcases Nat.lt_or_ge i n with h | h
  · rw [sum_eq_single (⟨i, h⟩ : Fin n)]
    · simp
    · intro b _ hb; rw [if_neg (fun e => hb (Fin.ext e)), zero_mul]
    · intro h'; exact absurd (mem_univ _) h'
  · have : i = n := by omega
    subst this
    rw [hg]; exact sum_eq_zero fun p _ => by rw [if_neg (by have := p.isLt; omega), zero_mul]
theorem sum_inc {n : ℕ} {g : ℕ → ℝ} (hg : g n = 0) (s : Fin (n + 1) × Fin (n + 1)) : ∑ p : Fin n, inc s p * g p = g s.1 - g s.2 := by
  simp only [inc, sub_mul, sum_sub_distrib]
  rw [sum_one hg s.1.isLt, sum_one hg s.2.isLt]

/-- the same with natural indices -/
def inc' {n : ℕ} (t : Fin (n + 1) × Fin (n + 1)) (p : ℕ) : ℝ := (if p = t.1 then 1 else 0) - (if p = t.2 then 1 else 0)

section
variable {n : ℕ} {A N : ℕ → ℕ → ℕ → ℕ → ℝ}
/-- the general trace of two pairs without the factor of the incidences -/
def trg (A N : ℕ → ℕ → ℕ → ℕ → ℝ) (i j k l : ℕ) : ℝ :=
  ∑ g ∈ range 3, ∑ e ∈ range 3, ∑ f ∈ range 3, A i j g e * A k l g f * (N i e k f - N i e l f - N j e k f + N j e l f)

theorem tr_pair (N0 : ∀ e k f, N n e k f = 0) (N1 : ∀ i e f, N i e n f = 0) (s t : Fin (n + 1) × Fin (n + 1)) :
    tr (prodF inc fun s e f => A s.1 s.2 e f) (fun x y : Fin n × Fin 3 => N x.1 x.2 y.1 y.2) s t =
      ((if (s.1 : ℕ) < n then inc' t s.1 else 0) - (if (s.2 : ℕ) < n then inc' t s.2 else 0)) * trg A N s.1 s.2 t.1 t.2 := by
  rw [tr_prod]
  congr 1
  · have := sum_inc (n := n) (g := fun p => if p < n then inc' t p else 0) (by simp) s
    rw [← this]
    exact sum_congr rfl fun p _ => by rw [if_pos p.isLt]; rfl
  · unfold trg
    rw [sum_range]
    refine sum_congr rfl fun g _ => ?_
    rw [sum_range]
    refine sum_congr rfl fun e _ => ?_
    rw [sum_range]
    refine sum_congr rfl fun f _ => ?_
    congr 1
    have a : ∀ p : Fin n, ∑ q : Fin n, inc s p * inc t q * N p e q f = inc s p * (N p e t.1 f - N p e t.2 f) := fun p => by
      rw [← sum_inc (n := n) (g := fun q => N p e q f) (N1 _ _ _) t, mul_sum]
      exact sum_congr rfl fun q _ => by ring
    rw [sum_congr rfl fun p _ => a p, sum_inc (n := n) (g := fun p => N p e t.1 f - N p e t.2 f) (by simp [N0]) s]
    ring
end
/-! ### The theorem -/

/-- coordinates with natural indices, zero outside -/
def ext {n : ℕ} (d : Fin n × Fin 3 → ℝ) (i a : ℕ) : ℝ := if h : i < n ∧ a < 3 then d (⟨i, h.1⟩, ⟨a, h.2⟩) else 0
theorem ext_val {n : ℕ} (d : Fin n × Fin 3 → ℝ) (i : Fin n) (a : Fin 3) : ext d i a = d (i, a) := by unfold ext; rw [dif_pos ⟨i.isLt, a.isLt⟩]
theorem sum_ext {n : ℕ} (f : ℕ → ℕ → ℝ) : ∑ x : Fin n × Fin 3, f x.1 x.2 = ∑ i ∈ range n, ∑ a ∈ range 3, f i a := by
  rw [Fintype.sum_prod_type, sum_range]
  exact sum_congr rfl fun i _ => by rw [sum_range]
theorem qf_ext {n : ℕ} (M : ℕ → ℕ → ℕ → ℕ → ℝ) (d : Fin n × Fin 3 → ℝ) :
    qf n M (ext d) = ∑ x : Fin n × Fin 3, ∑ y : Fin n × Fin 3, d x * M x.1 x.2 y.1 y.2 * d y := by
  unfold qf
  rw [← sum_ext (n := n) fun i a => ∑ j ∈ range n, ∑ b ∈ range 3, M i a j b * ext d i a * ext d j b]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_ext (n := n) fun j b => M x.1 x.2 j b * ext d x.1 x.2 * ext d j b]
  refine sum_congr rfl fun y _ => ?_
  rw [ext_val, ext_val]; ring
theorem qf_smul (n : ℕ) (M : ℕ → ℕ → ℕ → ℕ → ℝ) (c : ℝ) (d : ℕ → ℕ → ℝ) : qf n M (fun i a => c * d i a) = c ^ 2 * qf n M d := by
  unfold qf
  simp only [mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => sum_congr rfl fun j _ => sum_congr rfl fun b _ => by ring
theorem qf_congr {n : ℕ} (M : ℕ → ℕ → ℕ → ℕ → ℝ) {d d' : ℕ → ℕ → ℝ} (h : ∀ i < n, ∀ a < 3, d i a = d' i a) : qf n M d = qf n M d' := by
  unfold qf
  refine sum_congr rfl fun i hi => sum_congr rfl fun a ha => sum_congr rfl fun j hj => sum_congr rfl fun b hb => ?_
  rw [h i (mem_range.mp hi) a (mem_range.mp ha), h j (mem_range.mp hj) b (mem_range.mp hb)]

section
variable {n : ℕ} {A N k : ℕ → ℕ → ℕ → ℕ → ℝ} {w : ℕ → ℕ → ℝ} {C Γ : ℝ}

theorem inc'_le (t : Fin (n + 1) × Fin (n + 1)) (p : ℕ) : |inc' t p| ≤ (if p = t.1 then 1 else 0) + (if p = t.2 then 1 else 0) := by
  unfold inc'
  refine (abs_sub _ _).trans (le_of_eq ?_)
  congr 1 <;> split <;> simp

theorem trg_swap (Ap : ∀ i j g e, A j i g e = A i j g e) (i j k l : ℕ) : trg A N i j l k = -trg A N i j k l := by
  unfold trg
  simp only [← sum_neg_distrib]
  exact sum_congr rfl fun g _ => sum_congr rfl fun e _ => sum_congr rfl fun f _ => by rw [Ap k l]; ring
theorem trg_swap' (Ap : ∀ i j g e, A j i g e = A i j g e) (i j k l : ℕ) : trg A N j i k l = -trg A N i j k l := by
  unfold trg
  simp only [← sum_neg_distrib]
  exact sum_congr rfl fun g _ => sum_congr rfl fun e _ => sum_congr rfl fun f _ => by rw [Ap i j]; ring

/-- the sum of a row of the matrix of the traces -/
theorem row_le (N0 : ∀ e k f, N n e k f = 0) (N1 : ∀ i e f, N i e n f = 0) (Ap : ∀ i j g e, A j i g e = A i j g e) (w0 : ∀ i j, 0 < w i j) (ws : ∀ i j, w j i = w i j)
    (s : Fin (n + 1) × Fin (n + 1)) :
    ∑ t : Fin (n + 1) × Fin (n + 1), |tr (prodF inc fun s e f => A s.1 s.2 e f) (fun x y : Fin n × Fin 3 => N x.1 x.2 y.1 y.2) s t| * w t.1 t.2 ≤
      2 * (rowp n A N w s.1 s.2 + rowp n A N w s.2 s.1) := by
  have half : ∀ (i j p : ℕ) (hp : p < n + 1), ∑ t : Fin (n + 1) × Fin (n + 1), ((if p = t.1 then (1 : ℝ) else 0) + (if p = t.2 then 1 else 0)) * (|trg A N i j t.1 t.2| * w t.1 t.2) =
      2 * ∑ l ∈ range (n + 1), |trg A N i j p l| * w p l := by
    intro i j p hp
    have a : ∑ t : Fin (n + 1) × Fin (n + 1), (if p = t.1 then (1 : ℝ) else 0) * (|trg A N i j t.1 t.2| * w t.1 t.2) = ∑ l ∈ range (n + 1), |trg A N i j p l| * w p l := by
      rw [Fintype.sum_prod_type, sum_eq_single (⟨p, hp⟩ : Fin (n + 1)), sum_range]
      · exact sum_congr rfl fun l _ => by simp
      · intro b _ hb; exact sum_eq_zero fun l _ => by rw [if_neg (fun e => hb (Fin.ext e.symm)), zero_mul]
      · intro h; exact absurd (mem_univ _) h
    have b : ∑ t : Fin (n + 1) × Fin (n + 1), (if p = t.2 then (1 : ℝ) else 0) * (|trg A N i j t.1 t.2| * w t.1 t.2) = ∑ l ∈ range (n + 1), |trg A N i j p l| * w p l := by
      rw [← a, ← (Equiv.prodComm (Fin (n + 1)) (Fin (n + 1))).sum_comp]
      refine sum_congr rfl fun t _ => ?_
      show (if p = t.1 then (1 : ℝ) else 0) * (|trg A N i j t.2 t.1| * w t.2 t.1) = _
      rw [trg_swap Ap, abs_neg, ws]
    simp only [add_mul, sum_add_distrib]
    rw [a, b]; ring
  have row : ∀ t : Fin (n + 1) × Fin (n + 1), |tr (prodF inc fun s e f => A s.1 s.2 e f) (fun x y : Fin n × Fin 3 => N x.1 x.2 y.1 y.2) s t| * w t.1 t.2 ≤
      (if (s.1 : ℕ) < n then ((if (s.1 : ℕ) = t.1 then (1 : ℝ) else 0) + (if (s.1 : ℕ) = t.2 then 1 else 0)) * (|trg A N s.1 s.2 t.1 t.2| * w t.1 t.2) else 0) +
      (if (s.2 : ℕ) < n then ((if (s.2 : ℕ) = t.1 then (1 : ℝ) else 0) + (if (s.2 : ℕ) = t.2 then 1 else 0)) * (|trg A N s.1 s.2 t.1 t.2| * w t.1 t.2) else 0) := by
    intro t
    rw [tr_pair N0 N1, abs_mul, mul_assoc]
    have g : 0 ≤ |trg A N s.1 s.2 t.1 t.2| * w t.1 t.2 := mul_nonneg (abs_nonneg _) (w0 _ _).le
    refine (mul_le_mul_of_nonneg_right (abs_sub _ _) g).trans ?_
    rw [add_mul]
    refine add_le_add ?_ ?_ <;> split
    · exact mul_le_mul_of_nonneg_right (inc'_le _ _) g
    · simp
    · exact mul_le_mul_of_nonneg_right (inc'_le _ _) g
    · simp
  refine (sum_le_sum fun t _ => row t).trans (le_of_eq ?_)
  rw [sum_add_distrib, mul_add]
  congr 1
  · unfold rowp; split
    · rw [half _ _ _ s.1.isLt]; rfl
    · simp
  · unfold rowp; split
    · rw [half _ _ _ s.2.isLt]
      congr 1
      refine sum_congr rfl fun l _ => ?_
      rw [trg_swap' Ap s.2 s.1 s.2 l, abs_neg]; rfl
    · simp

/-- **Squares of the forms of the pairs.** -/
theorem lift_pairs (hC : 0 < C) (hΓ : 0 < Γ) (N0 : ∀ e k f, N n e k f = 0) (N1 : ∀ i e f, N i e n f = 0) (Ns : ∀ i e k f, N k f i e = N i e k f) (Ap : ∀ i j g e, A j i g e = A i j g e)
    (w0 : ∀ i j, 0 < w i j) (ws : ∀ i j, w j i = w i j) (hN : ∀ a d : ℕ → ℕ → ℝ, 2 * C * ∑ i ∈ range n, ∑ e ∈ range 3, a i e * d i e ≤ qf n N a + qf n k d)
    (hw : ∀ i < n + 1, ∀ j < n + 1, 2 * (rowp n A N w i j + rowp n A N w j i) ≤ Γ * w i j) {d : ℕ → ℕ → ℝ} (hd : ∀ e, d n e = 0) :
    C ^ 2 * ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), zp A d i j ^ 2 ≤ Γ * (∑ i ∈ range n, ∑ a ∈ range 3, d i a ^ 2) * qf n k d := by
  let Φ := prodF (n := n) inc fun (s : Fin (n + 1) × Fin (n + 1)) (e f : Fin 3) => A s.1 s.2 e f
  let N' : Fin n × Fin 3 → Fin n × Fin 3 → ℝ := fun x y => N x.1 x.2 y.1 y.2
  have G := perron (T := tr Φ N') (w := fun s : Fin (n + 1) × Fin (n + 1) => w s.1 s.2) (Γ := Γ) (fun s => w0 _ _) (fun s t => by
      unfold tr
      refine sum_congr rfl fun r _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun c _ => sum_congr rfl fun c' _ => by
        show Φ s r c' * Φ t r c * N c'.1 c'.2 c.1 c.2 = Φ t r c * Φ s r c' * N c.1 c.2 c'.1 c'.2
        rw [Ns]; ring)
    (fun s => (row_le N0 N1 Ap w0 ws s).trans (hw _ s.1.isLt _ s.2.isLt))
  have L := lift Φ N' (fun d => qf n k (ext d)) (fun c d => by
      rw [← qf_smul]
      refine qf_congr _ fun i hi a ha => ?_
      unfold ext; rw [dif_pos ⟨hi, ha⟩, dif_pos ⟨hi, ha⟩]) hC hΓ (fun a d => by
      have := hN (ext a) (ext d)
      rw [qf_ext, ← sum_ext (n := n) fun i e => ext a i e * ext d i e] at this
      refine le_trans (le_of_eq ?_) this
      congr 1
      exact sum_congr rfl fun x _ => by rw [ext_val, ext_val]) G (fun x => d x.1 x.2)
  have e1 : ∀ s : Fin (n + 1) × Fin (n + 1), zf Φ (fun x => d x.1 x.2) s = zp A d s.1 s.2 := by
    intro s
    rw [zf_prod]
    unfold zp
    rw [sum_range]
    refine sum_congr rfl fun e _ => ?_
    rw [sum_range]
    refine sum_congr rfl fun f _ => ?_
    rw [sum_inc (n := n) (g := fun p => d p e) (hd _) s, sum_inc (n := n) (g := fun p => d p f) (hd _) s]
  have e2 : qf n k (ext fun x : Fin n × Fin 3 => d x.1 x.2) = qf n k d := qf_congr _ fun i hi a ha => by unfold ext; rw [dif_pos ⟨hi, ha⟩]
  have e3 : ∑ s : Fin (n + 1) × Fin (n + 1), zf Φ (fun x => d x.1 x.2) s ^ 2 = ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), zp A d i j ^ 2 := by
    rw [Fintype.sum_prod_type, sum_range]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_range]
    exact sum_congr rfl fun j _ => by rw [e1]
  rw [e2, e3, sum_ext (n := n) fun i a => d i a ^ 2] at L
  exact L
end
end CAP.Slab
