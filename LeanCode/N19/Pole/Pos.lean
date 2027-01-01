import CAP.Pole.CheckSound
import N19.Zonal.Features
import N19.Two.Legendre
import Mathlib.Data.List.GetD

/-! # The kernel of the pole certificate is positive

`Cert` contains the coefficients of the kernel. The part for two free points is `∑_l a_l P_l(⟨y, y'⟩)`. The other parts come from vectors
`g_{k,l}`, which are polynomials in the size of an object, so that the quadratic form of `k, l` is
`a c |X|² + 2 Re X W̄ + ρ |W|²` with `a c ρ ≥ 1`. The addition theorem of the Legendre polynomials gives `form_nonneg`.

The checks of `CAP/Pole/Check.lean` use polynomials that are derived from these vectors (`Cert.ok`). `Kfree_eq`, `Kmark_eq` and `Kself_eq` say
that Horner's and Clenshaw's rule for them give the kernel. -/

noncomputable section
namespace N19.Pole
open CAP.TaylorModel CAP.Pole Finset Zonal

/-! ### Polynomials -/

theorem polyZ_eq (l : List ℤ) (x : ℝ) : polyZ l x = Two.ev l x := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [polyZ_cons, Two.ev_cons, ih]

theorem polyZ_add (p q : List ℤ) (x : ℝ) : polyZ (Two.add p q) x = polyZ p x + polyZ q x := by
  rw [polyZ_eq, polyZ_eq, polyZ_eq, Two.ev_add]
theorem polyZ_smul (c : ℤ) (p : List ℤ) (x : ℝ) : polyZ (Two.smul c p) x = c * polyZ p x := by rw [polyZ_eq, polyZ_eq, Two.ev_smul]

theorem polyZ_sum : ∀ (p : List ℤ) (x : ℝ) (n : ℕ), p.length ≤ n → polyZ p x = ∑ j ∈ range n, (p.getD j 0 : ℝ) * x ^ j
  | [], x, n, _ => by simp
  | a :: p, x, 0, h => by simp at h
  | a :: p, x, n + 1, h => by
    rw [polyZ_cons, polyZ_sum p x n (by simpa using h), sum_range_succ', mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
    rw [add_comm]; congr 1
    exact sum_congr rfl fun j _ => by ring

/-- `∑_i c_i p_i` for polynomials. -/
def comb : List ℤ → List (List ℤ) → List ℤ
  | c :: cs, p :: ps => Two.add (Two.smul c p) (comb cs ps)
  | _, _ => []

theorem polyZ_comb : ∀ (cs : List ℤ) (ps : List (List ℤ)) (x : ℝ), polyZ (comb cs ps) x = ∑ i ∈ range ps.length, (cs.getD i 0 : ℝ) * polyZ (ps.getD i []) x
  | [], ps, x => by cases ps <;> simp [comb]
  | c :: cs, [], x => by simp [comb]
  | c :: cs, p :: ps, x => by
    rw [comb, polyZ_add, polyZ_smul, polyZ_comb cs ps, List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]; ring

/-- The derivative of the order `k`. -/
def dern : ℕ → List ℤ → List ℤ
  | 0, q => q
  | k + 1, q => Two.der (dern k q)

theorem ev_dern {l : ℕ} (hl : l < 22) : ∀ (k : ℕ) (x : ℝ), polyZ (dern k (Two.leg.getD l [])) x = 2097152 * D l k x
  | 0, x => by
    rw [dern, polyZ_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [Two.leg_length]; exact hl), Option.getD_some]
    exact Two.leg_eq l hl x
  | k + 1, x => by
    have h1 := Two.ev_der (dern k (Two.leg.getD l [])) x
    have h2 := (Two.D_deriv_all l k x).const_mul (2097152 : ℝ)
    have e : Two.ev (dern k (Two.leg.getD l [])) = fun x => 2097152 * D l k x := funext fun x => by rw [← polyZ_eq, ev_dern hl k x]
    rw [e] at h1
    rw [dern, polyZ_eq]; exact h1.unique h2

/-! ### Data -/

structure Cert where
  D : PData
  L : ℕ
  /-- the number of the orders `k` with corners and planes, and of the powers in the polynomials of an object -/
  n : ℕ
  d : ℕ
  al : List ℤ
  gC : List (List (List ℤ))
  gN : List (List (List ℤ))
  rho : List (List ℤ)
  /-- further squares, for every `k`: polynomials for the corners and for the planes -/
  ex : List (List (List ℤ × List ℤ))
  ze : ℤ

/-- The entry `(k, i)` of a table of polynomials. -/
def ent (g : List (List (List ℤ))) (k i : ℕ) : List ℤ := (g.getD k []).getD i []

def legs (k m : ℕ) : List (List ℤ) := (List.range m).map fun i => dern k (Two.leg.getD (k + i) [])

/-- The table `H` of the polynomials in `z`: for the power `j` and for `k` the sum `∑_i g_{k,i}[j] P_{k+i}^{(k)}`. -/
def okH (L n d : ℕ) (H g : List (List (List ℤ))) : Bool :=
  decide (H.length = d) && (H.all (fun r => decide (r.length = n)) && ((List.range n).all fun k =>
    decide ((g.getD k []).length = L + 1 - k) && ((g.getD k []).all (fun p => decide (p.length ≤ d)) &&
    (List.range d).all fun j => decide (ent H j k = comb ((g.getD k []).map fun p => p.getD j 0) (legs k (L + 1 - k))))))

/-- The table `M` for two marks: for the power `j` of the second mark and for `k` the polynomial in the first one. -/
def okM (S n d : ℕ) (M g g' : List (List (List ℤ))) (rho : List (List ℤ)) (e e' : List (List (List ℤ))) : Bool :=
  decide (M.length = d) && (M.all (fun r => decide (r.length = n)) && ((List.range n).all fun k =>
    decide ((e.getD k []).length = (e'.getD k []).length) && ((e'.getD k []).all (fun p => decide (p.length ≤ d)) &&
    (List.range d).all fun j => decide (ent M j k = Two.add
      (comb ((List.range (g.getD k []).length).map fun i => (rho.getD k []).getD i 0 * (ent g' k i).getD j 0) (g.getD k []))
      (comb ((List.range (e.getD k []).length).map fun i => 2 ^ S * (ent e' k i).getD j 0) (e.getD k []))))))

/-- The polynomial `∑_{j,k} x^j M_{j,k}(x)`. -/
def selfP (M : List (List (List ℤ))) : List ℤ := M.foldr (fun r acc => Two.add (r.foldr Two.add []) (0 :: acc)) []

/-- `∏_{j<k} (l - j) (l + j + 1)` -/
def fall (l k : ℕ) : ℕ := ((List.range k).map fun j => (l - j) * (l + j + 1)).prod

def Cert.exC (C : Cert) : List (List (List ℤ)) := C.ex.map fun r => r.map Prod.fst
def Cert.exN (C : Cert) : List (List (List ℤ)) := C.ex.map fun r => r.map Prod.snd

/-- `a_l c_{l,k} ρ ≥ 1`, or the vector vanishes. -/
def okRho (S L n : ℕ) (al : List ℤ) (rho : List (List ℤ)) (gC gN : List (List (List ℤ))) : Bool :=
  (List.range (L + 1)).all (fun l => decide (0 ≤ al.getD l 0)) && ((List.range n).all fun k => (List.range (L + 1 - k)).all fun i =>
    decide (0 ≤ (rho.getD k []).getD i 0) && (decide ((2 ^ (2 * S) * fall (k + i) k : ℕ) ≤ al.getD (k + i) 0 * (if k = 0 then 1 else 2) * (rho.getD k []).getD i 0) ||
      (decide (ent gC k i = []) && decide (ent gN k i = []))))

def Cert.ok (C : Cert) : Bool :=
  decide (C.L < 22 ∧ C.n ≤ C.L + 1 ∧ 0 < C.n ∧ 0 < C.d ∧ C.gC.length = C.n ∧ C.gN.length = C.n ∧ C.ex.length = C.n ∧ C.al.length = C.L + 1 ∧
    C.D.al = C.al.sum + 2 * C.ze) &&
  (okH C.L C.n C.d C.D.HC C.gC && (okH C.L C.n C.d C.D.HN C.gN && (okM C.D.S C.n C.d C.D.CC C.gC C.gC C.rho C.exC C.exC &&
  (okM C.D.S C.n C.d C.D.CN C.gC C.gN C.rho C.exC C.exN && (okM C.D.S C.n C.d C.D.NN C.gN C.gN C.rho C.exN C.exN &&
  (decide (C.D.sC = selfP C.D.CC) && (decide (C.D.sN = selfP C.D.NN) && okRho C.D.S C.L C.n C.al C.rho C.gC C.gN)))))))

/-! ### The kernel -/

/-- The value of the vector `(k, i)` for an object with the variable `a`. -/
def Cert.γ (C : Cert) (g : List (List (List ℤ))) (k i : ℕ) (a : ℝ) : ℝ := polyZ (ent g k i) a / 2 ^ C.D.S
def Cert.ρ (C : Cert) (k i : ℕ) : ℝ := ((C.rho.getD k []).getD i 0 : ℝ) / 2 ^ C.D.S
def Cert.α (C : Cert) (l : ℕ) : ℝ := (C.al.getD l 0 : ℝ) / 2 ^ C.D.S

/-- Two free points with the product `u`. -/
def Cert.h (C : Cert) (u : ℝ) : ℝ := ∑ l ∈ range (C.L + 1), C.α l * Zonal.P l u
/-- A free point `t` and a mark with the vectors `g` and the variable `a`, at the angle `δ`. -/
def Cert.Kf (C : Cert) (g : List (List (List ℤ))) (t a δ : ℝ) : ℝ :=
  ∑ k ∈ range (C.L + 1), ∑ i ∈ range (C.L + 1 - k), ss t ^ k * Zonal.D (k + i) k (zz t) * C.γ g k i a * Real.cos (k * δ)
/-- Two marks. -/
def Cert.Km (C : Cert) (g g' e e' : List (List (List ℤ))) (a b δ : ℝ) : ℝ :=
  ∑ k ∈ range (C.L + 1), (∑ i ∈ range (C.L + 1 - k), C.ρ k i * C.γ g k i a * C.γ g' k i b * Real.cos (k * δ) +
    ∑ i ∈ range (e.getD k []).length, C.γ e k i a * C.γ e' k i b * Real.cos (k * δ))

/-! ### Horner's and Clenshaw's rule -/

theorem stepR_spec (t : ℝ) : ∀ (l r : List ℝ), r.length ≤ l.length → (stepR t l r).length = l.length ∧
    ∀ k, (stepR t l r).getD k 0 = l.getD k 0 + r.getD k 0 * t
  | [], [], _ => ⟨rfl, fun k => by simp [stepR]⟩
  | [], _ :: _, h => by simp at h
  | a :: l, [], _ => by
    obtain ⟨h1, h2⟩ := stepR_spec t l [] (Nat.zero_le _)
    refine ⟨by rw [stepR, List.length_cons, h1, List.length_cons], fun k => ?_⟩
    cases k with
    | zero => simp [stepR]
    | succ k => rw [stepR, List.getD_cons_succ, h2 k, List.getD_cons_succ]; simp
  | a :: l, r :: rs, h => by
    obtain ⟨h1, h2⟩ := stepR_spec t l rs (by simpa using h)
    refine ⟨by rw [stepR, List.length_cons, h1, List.length_cons], fun k => ?_⟩
    cases k with
    | zero => simp [stepR]
    | succ k => rw [stepR, List.getD_cons_succ, h2 k, List.getD_cons_succ, List.getD_cons_succ]

theorem vecR_spec (t : ℝ) (n : ℕ) : ∀ L : List (List ℝ), (∀ r ∈ L, r.length = n) → (vecR t L).length ≤ n ∧ (L ≠ [] → (vecR t L).length = n) ∧
    ∀ k, (vecR t L).getD k 0 = ∑ j ∈ range L.length, (L.getD j []).getD k 0 * t ^ j
  | [], _ => ⟨Nat.zero_le _, fun h => absurd rfl h, fun k => by simp [vecR]⟩
  | r :: L, h => by
    obtain ⟨h1, -, h3⟩ := vecR_spec t n L fun r hr => h r (List.mem_cons_of_mem _ hr)
    have hr := h r (List.mem_cons_self ..)
    obtain ⟨g1, g2⟩ := stepR_spec t r (vecR t L) (h1.trans_eq hr.symm)
    refine ⟨(g1.trans hr).le, fun _ => g1.trans hr, fun k => ?_⟩
    rw [vecR, g2 k, h3 k, List.length_cons, sum_range_succ', sum_mul]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
    rw [add_comm]; congr 1
    exact sum_congr rfl fun j _ => by ring

/-- Clenshaw's rule for lists of coefficients. -/
theorem clen_vec (δ t : ℝ) (n : ℕ) (L : List (List ℝ)) (hL : L ≠ []) (h : ∀ r ∈ L, r.length = n) : clenR (Real.cos δ) (vecR t L) =
    ∑ k ∈ range n, (∑ j ∈ range L.length, (L.getD j []).getD k 0 * t ^ j) * Real.cos (k * δ) := by
  obtain ⟨-, h2, h3⟩ := vecR_spec t n L h
  rw [clenR_cos, h2 hL]
  exact sum_congr rfl fun k _ => by rw [h3 k]

theorem getD_map {α β : Type*} (f : α → β) (l : List α) (k : ℕ) (d : α) (e : β) (h : k < l.length) : (l.map f).getD k e = f (l.getD k d) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]; rfl

theorem powR_spec (s : ℝ) : ∀ (n : ℕ) (w : ℝ), (powR s n w).length = n ∧ ∀ k, k < n → (powR s n w).getD k 0 = w * s ^ k
  | 0, _ => ⟨rfl, fun k h => absurd h (Nat.not_lt_zero k)⟩
  | n + 1, w => by
    obtain ⟨h1, h2⟩ := powR_spec s n (w * s)
    refine ⟨by rw [powR, List.length_cons, h1], fun k hk => ?_⟩
    cases k with
    | zero => simp [powR]
    | succ k => rw [powR, List.getD_cons_succ, h2 k (by omega)]; ring

theorem zip_getD (l : List ℝ) (r : List (List ℤ)) (f : ℝ × List ℤ → ℝ) (k : ℕ) (h : k < l.length) (h' : k < r.length) :
    ((List.zip l r).map f).getD k 0 = f (l.getD k 0, r.getD k []) := by
  have hz : k < (List.zip l r).length := by rw [List.length_zip]; exact lt_min h h'
  rw [getD_map f _ k (0, []) 0 hz, List.getD_eq_getElem _ _ hz, List.getElem_zip, List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ h']

section
variable {C : Cert}

/-- Orders above the last one do not contribute. -/
theorem cut_sum {n m : ℕ} (h : n ≤ m) (f : ℕ → ℝ) (h0 : ∀ k, n ≤ k → f k = 0) : ∑ k ∈ range m, f k = ∑ k ∈ range n, f k := by
  refine (sum_subset (range_subset_range.mpr h) fun k _ hk => h0 k ?_).symm
  simpa using hk

theorem ent_nil {g : List (List (List ℤ))} {k i : ℕ} (h : g.length ≤ k) : ent g k i = [] := by
  rw [ent, List.getD_eq_default _ _ h]; simp

theorem γ_nil {g : List (List (List ℤ))} {k i : ℕ} (h : ent g k i = []) (a : ℝ) : C.γ g k i a = 0 := by rw [Cert.γ, h]; simp

theorem Kfree_eq (hL : C.L < 22) (hn : C.n ≤ C.L + 1) (hd : 0 < C.d) {H g : List (List (List ℤ))} (hg : g.length = C.n) (h : okH C.L C.n C.d H g = true) (t a δ : ℝ) :
    clenR (Real.cos δ) (vecR a (C.D.rowsF H t)) = C.Kf g t a δ := by
  simp only [okH, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hne : H ≠ [] := by rintro rfl; simp at h1; omega
  have hh : (List.headD H []).length = C.n := by
    cases H with
    | nil => exact absurd rfl hne
    | cons r H => exact h2 r (List.mem_cons_self ..)
  have rl : ∀ r ∈ C.D.rowsF H t, r.length = C.n := by
    intro r hr
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    rw [List.length_map, List.length_zip, (powR_spec _ _ _).1, hh, h2 r' hr', min_self]
  rw [clen_vec δ a C.n _ (by simpa [PData.rowsF] using hne) rl, Cert.Kf, cut_sum hn]
  · refine sum_congr rfl fun k hk => ?_
    have hk := mem_range.mp hk
    obtain ⟨g1, g2, g3⟩ := h3 k hk
    have e1 : ∀ j ∈ range (C.D.rowsF H t).length, ((C.D.rowsF H t).getD j []).getD k 0 * a ^ j =
        ∑ i ∈ range (C.L + 1 - k), ss t ^ k * D (k + i) k (zz t) * (((ent g k i).getD j 0 : ℝ) * a ^ j / 2 ^ C.D.S) := by
      intro j hj
      have hj' : j < H.length := by simpa [PData.rowsF] using hj
      have hrow : (H.getD j []).length = C.n := by
        rw [List.getD_eq_getElem _ _ hj']; exact h2 _ (List.getElem_mem hj')
      rw [PData.rowsF, getD_map _ H j [] [] hj', zip_getD _ _ _ _ (by rw [(powR_spec _ _ _).1, hh]; exact hk) (by rw [hrow]; exact hk), (powR_spec _ _ _).2 k (by rw [hh]; exact hk)]
      have ep : (H.getD j []).getD k [] = comb ((g.getD k []).map fun p => p.getD j 0) (legs k (C.L + 1 - k)) := g3 j (hj'.trans_eq h1)
      simp only [ep, polyZ_comb]
      rw [show (legs k (C.L + 1 - k)).length = C.L + 1 - k by simp [legs], sum_div, mul_sum, sum_mul]
      refine sum_congr rfl fun i hi => ?_
      have hi := mem_range.mp hi
      rw [getD_map _ (g.getD k []) i [] 0 (by rw [g1]; exact hi), legs, getD_map _ _ i 0 [] (by simpa using hi), List.getD_eq_getElem (List.range (C.L + 1 - k)) 0 (by simpa using hi), List.getElem_range,
        ev_dern (by omega), pow_add]
      show 1 * ss t ^ k * (((ent g k i).getD j 0 : ℝ) * (2097152 * D (k + i) k (zz t)) / (2 ^ C.D.S * 2 ^ 21)) * a ^ j = _
      rw [show (2 : ℝ) ^ 21 = 2097152 by norm_num]
      first | (field_simp; ring) | field_simp
    rw [sum_congr rfl e1, sum_comm, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.mp hi
    have pl : (ent g k i).length ≤ C.d := by
      rw [ent, List.getD_eq_getElem _ _ (by rw [g1]; exact hi)]; exact g2 _ (List.getElem_mem _)
    rw [← mul_sum, ← sum_div, Cert.γ, polyZ_sum _ a C.d pl, show (C.D.rowsF H t).length = C.d by rw [PData.rowsF, List.length_map, h1]]
  · intro k hk
    refine sum_eq_zero fun i _ => ?_
    rw [γ_nil (ent_nil (hg.trans_le hk))]; ring

theorem rowsP_len {M : List (List (List ℤ))} {n : ℕ} (h : ∀ r ∈ M, r.length = n) (a : ℝ) : ∀ r ∈ C.D.rowsP M a, r.length = n := by
  intro r hr
  obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
  rw [List.length_map, h r' hr']

theorem Kmark_eq (hn : C.n ≤ C.L + 1) (hd : 0 < C.d) {M g g' e e' : List (List (List ℤ))} (hg : g.length = C.n) (hg' : ∀ k, k < C.n → (g.getD k []).length = C.L + 1 - k)
    (hp : ∀ k i, k < C.n → i < C.L + 1 - k → (ent g' k i).length ≤ C.d) (he : e.length = C.n)
    (h : okM C.D.S C.n C.d M g g' C.rho e e' = true) (a b δ : ℝ) :
    clenR (Real.cos δ) (vecR b (C.D.rowsP M a)) = C.Km g g' e e' a b δ := by
  simp only [okM, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hne : M ≠ [] := by rintro rfl; simp at h1; omega
  rw [clen_vec δ b C.n _ (by simpa [PData.rowsP] using hne) (rowsP_len h2 a), Cert.Km, cut_sum hn]
  · refine sum_congr rfl fun k hk => ?_
    have hk := mem_range.mp hk
    obtain ⟨g1, g2, g3⟩ := h3 k hk
    have e1 : ∀ j ∈ range (C.D.rowsP M a).length, ((C.D.rowsP M a).getD j []).getD k 0 * b ^ j =
        ∑ i ∈ range (C.L + 1 - k), C.ρ k i * C.γ g k i a * (((ent g' k i).getD j 0 : ℝ) * b ^ j / 2 ^ C.D.S) +
          ∑ i ∈ range (e.getD k []).length, C.γ e k i a * (((ent e' k i).getD j 0 : ℝ) * b ^ j / 2 ^ C.D.S) := by
      intro j hj
      have hj' : j < M.length := by simpa [PData.rowsP] using hj
      have hrow : (M.getD j []).length = C.n := by
        rw [List.getD_eq_getElem _ _ hj']; exact h2 _ (List.getElem_mem hj')
      rw [PData.rowsP, getD_map _ M j [] [] hj', getD_map _ (M.getD j []) k [] 0 (by rw [hrow]; exact hk)]
      have ep := g3 j (hj'.trans_eq h1)
      rw [ent] at ep
      rw [ep, polyZ_add, polyZ_comb, polyZ_comb, hg' k hk, add_div, add_mul, sum_div, sum_div, sum_mul, sum_mul]
      congr 1
      · refine sum_congr rfl fun i hi => ?_
        have hi := mem_range.mp hi
        rw [getD_map _ _ i 0 0 (by simpa using hi), List.getD_eq_getElem (List.range (C.L + 1 - k)) 0 (by simpa using hi), List.getElem_range, Cert.ρ, Cert.γ, two_mul, pow_add, pow_add]
        simp only [ent]
        push_cast
        first | (field_simp; ring) | field_simp
      · refine sum_congr rfl fun i hi => ?_
        have hi := mem_range.mp hi
        rw [getD_map _ _ i 0 0 (by simpa using hi), List.getD_eq_getElem (List.range (e.getD k []).length) 0 (by simpa using hi), List.getElem_range, Cert.γ, two_mul, pow_add, pow_add]
        simp only [ent]
        push_cast
        first | (field_simp; ring) | field_simp
    rw [sum_congr rfl e1, sum_add_distrib, sum_comm, sum_comm (s := range (C.D.rowsP M a).length) (t := range (e.getD k []).length), add_mul, sum_mul, sum_mul,
      show (C.D.rowsP M a).length = C.d by rw [PData.rowsP, List.length_map, h1]]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      rw [← mul_sum, ← sum_div, Cert.γ, Cert.γ, polyZ_sum (ent g' k i) b C.d (hp k i hk (mem_range.mp hi))]
    · refine sum_congr rfl fun i hi => ?_
      have hi := mem_range.mp hi
      have pl : (ent e' k i).length ≤ C.d := by
        rw [ent, List.getD_eq_getElem _ _ (by rw [← g1]; exact hi)]; exact g2 _ (List.getElem_mem _)
      rw [← mul_sum, ← sum_div, Cert.γ, Cert.γ, polyZ_sum (ent e' k i) b C.d pl]
  · intro k hk
    rw [List.getD_eq_default _ _ (he.trans_le hk), List.length_nil, range_zero, sum_empty, add_zero]
    refine sum_eq_zero fun i _ => ?_
    rw [γ_nil (ent_nil (hg.trans_le hk))]; ring

theorem polyZ_foldr : ∀ (r : List (List ℤ)) (a : ℝ), polyZ (r.foldr Two.add []) a = ∑ k ∈ range r.length, polyZ (r.getD k []) a
  | [], a => by simp
  | p :: r, a => by
    rw [List.foldr_cons, polyZ_add, polyZ_foldr r a, List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]; ring

theorem polyZ_selfP : ∀ (M : List (List (List ℤ))) (a : ℝ), polyZ (selfP M) a = ∑ j ∈ range M.length, (∑ k ∈ range (M.getD j []).length, polyZ ((M.getD j []).getD k []) a) * a ^ j
  | [], a => by simp [selfP]
  | r :: M, a => by
    rw [selfP, List.foldr_cons, polyZ_add, polyZ_foldr, polyZ_cons, show M.foldr _ [] = selfP M from rfl, polyZ_selfP M a, List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, Int.cast_zero, zero_add]
    rw [add_comm, mul_sum]; congr 1
    exact sum_congr rfl fun j _ => by ring

/-- The diagonal. -/
theorem Kself_eq {M : List (List (List ℤ))} (hd : 0 < C.d) (h1 : M.length = C.d) (h2 : ∀ r ∈ M, r.length = C.n) (a : ℝ) :
    polyZ (selfP M) a / 2 ^ (C.D.S + 2 * C.D.S) = clenR (Real.cos 0) (vecR a (C.D.rowsP M a)) := by
  have hne : M ≠ [] := by rintro rfl; simp at h1; omega
  rw [clen_vec 0 a C.n _ (by simpa [PData.rowsP] using hne) (rowsP_len h2 a), polyZ_selfP, sum_div]
  simp only [mul_zero, Real.cos_zero, mul_one]
  rw [sum_comm, show (C.D.rowsP M a).length = M.length by rw [PData.rowsP, List.length_map]]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  have hrow : (M.getD j []).length = C.n := by
    rw [List.getD_eq_getElem _ _ hj']; exact h2 _ (List.getElem_mem hj')
  rw [hrow, sum_mul, sum_div]
  refine sum_congr rfl fun k hk => ?_
  rw [PData.rowsP, getD_map _ M j [] [] hj', getD_map _ (M.getD j []) k [] 0 (by rw [hrow]; exact mem_range.mp hk)]
  ring

/-! ### The quadratic form -/

/-- `∑ u_a v_b cos (k (α_a - β_b))` is a sum of two products. -/
theorem bil {A B : Type} [Fintype A] [Fintype B] (k : ℕ) (u : A → ℝ) (v : B → ℝ) (α : A → ℝ) (β : B → ℝ) :
    ∑ a, ∑ b, u a * v b * Real.cos (k * (α a - β b)) = (∑ a, u a * Real.cos (k * α a)) * (∑ b, v b * Real.cos (k * β b)) +
      (∑ a, u a * Real.sin (k * α a)) * (∑ b, v b * Real.sin (k * β b)) := by
  rw [sum_mul_sum, sum_mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sub, Real.cos_sub]; ring

theorem Q_cos (s s' δ : ℝ) {u v : ℝ} (hu : s ^ 2 = 1 - u ^ 2) (hv : s' ^ 2 = 1 - v ^ 2) :
    ∀ k : ℕ, Q k u v (u * v + s * s' * Real.cos δ) = s ^ k * s' ^ k * Real.cos (k * δ)
  | 0 => by simp [Q]
  | 1 => by simp [Q]
  | k + 2 => by
    rw [Q_step, Q_cos s s' δ hu hv (k + 1), Q_cos s s' δ hu hv k, ← hu, ← hv]
    have h1 := Real.cos_add ((k + 1 : ℕ) * δ) δ
    have h2 := Real.cos_sub ((k + 1 : ℕ) * δ) δ
    have e1 : ((k + 1 : ℕ) : ℝ) * δ + δ = ((k + 2 : ℕ) : ℝ) * δ := by push_cast; ring
    have e2 : ((k + 1 : ℕ) : ℝ) * δ - δ = (k : ℝ) * δ := by push_cast; ring
    rw [e1] at h1; rw [e2] at h2
    rw [h1, h2]; ring

/-- The weight of the order `k` in the addition theorem. -/
def cw (l k : ℕ) : ℝ := (if k = 0 then 1 else 2) * coef l k

theorem S_sum (l : ℕ) (u v w : ℝ) : ∀ k, S l k u v w = ∑ j ∈ range (k + 1), cw l j * D l j u * D l j v * Q j u v w
  | 0 => by simp [S, cw, coef, Q]
  | k + 1 => by
    rw [S, S_sum l u v w k, sum_range_succ _ (k + 1), cw, if_neg (Nat.succ_ne_zero k)]

/-- **The addition theorem** in polar coordinates. -/
theorem P_polar (l : ℕ) {t t' : ℝ} (ht : ss t ^ 2 = 1 - zz t ^ 2) (ht' : ss t' ^ 2 = 1 - zz t' ^ 2) (δ : ℝ) :
    P l (zz t * zz t' + ss t * ss t' * Real.cos δ) = ∑ k ∈ range (l + 1), cw l k * (ss t ^ k * D l k (zz t)) * (ss t' ^ k * D l k (zz t')) * Real.cos (k * δ) := by
  have h1 : zz t ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (ss t)]) zero_le_one)
  rw [← addition l h1 (zz t') _, S_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Q_cos _ _ δ ht ht' k]; ring

theorem zz_ss (t : ℝ) : ss t ^ 2 = 1 - zz t ^ 2 := by
  have h : (1 + t * t) ≠ 0 := (by nlinarith [mul_self_nonneg t] : (0 : ℝ) < 1 + t * t).ne'
  simp only [ss, zz, iq]; field_simp; ring

theorem swap_sum (L : ℕ) (f : ℕ → ℕ → ℝ) : ∑ l ∈ range (L + 1), ∑ k ∈ range (l + 1), f l k = ∑ k ∈ range (L + 1), ∑ i ∈ range (L + 1 - k), f (k + i) k := by
  have h : ∑ l ∈ range (L + 1), ∑ k ∈ range (l + 1), f l k = ∑ k ∈ range (L + 1), ∑ l ∈ Ico k (L + 1), f l k := by
    refine sum_comm' fun l k => ?_
    simp only [mem_range, mem_Ico]; omega
  rw [h]
  exact sum_congr rfl fun k _ => sum_Ico_eq_sum_range _ _ _

theorem fall_eq {l : ℕ} : ∀ k, k ≤ l → coef l k * (fall l k : ℝ) = 1
  | 0, _ => by simp [coef, fall]
  | k + 1, h => by
    have hk : k < l := h
    have ih := fall_eq k hk.le
    rw [coef, prod_range_succ, fall, List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
    have e : ((l - k) * (l + k + 1) : ℕ) = μ l k := by rw [μ]; push_cast [Nat.cast_sub hk.le]; ring
    have p := (μ_pos hk).ne'
    push_cast at e ⊢
    rw [coef, fall] at ih
    calc _ = (∏ j ∈ range k, (μ l j)⁻¹) * (((List.range k).map fun j => (l - j) * (l + j + 1)).prod : ℕ) * ((μ l k)⁻¹ * ((((l - k : ℕ) : ℝ)) * ((l : ℝ) + k + 1))) := by push_cast; ring
      _ = 1 := by rw [ih, e, one_mul, inv_mul_cancel₀ p]

/-- **The form of the kernel is not negative.** `F` are the free points, the marks are three corners and three planes. -/
theorem form_nonneg (hr : okRho C.D.S C.L C.n C.al C.rho C.gC C.gN = true) (hC : C.gC.length = C.n) (hN : C.gN.length = C.n) (hx : C.ex.length = C.n)
    {F M M' : Type} [Fintype F] [Fintype M] [Fintype M'] (t φ : F → ℝ) (a ψ : M → ℝ) (b χ : M' → ℝ) :
    0 ≤ ∑ y, ∑ y', C.h (zz (t y) * zz (t y') + ss (t y) * ss (t y') * Real.cos (φ y - φ y')) + 2 * ∑ y, ∑ c, C.Kf C.gC (t y) (a c) (φ y - ψ c) +
      2 * ∑ y, ∑ n, C.Kf C.gN (t y) (b n) (φ y - χ n) + ∑ c, ∑ c', C.Km C.gC C.gC C.exC C.exC (a c) (a c') (ψ c - ψ c') +
      2 * ∑ c, ∑ n, C.Km C.gC C.gN C.exC C.exN (a c) (b n) (ψ c - χ n) + ∑ n, ∑ n', C.Km C.gN C.gN C.exN C.exN (b n) (b n') (χ n - χ n') := by
  simp only [okRho, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true] at hr
  obtain ⟨r1, r2⟩ := hr
  have p2 : (0 : ℝ) < 2 ^ C.D.S := by positivity
  have elen : ∀ k, (C.exN.getD k []).length = (C.exC.getD k []).length := by
    intro k
    by_cases hk : k < C.ex.length
    · rw [Cert.exN, Cert.exC, getD_map _ _ k [] [] hk, getD_map _ _ k [] [] hk, List.length_map, List.length_map]
    · rw [List.getD_eq_default _ _ (by simpa [Cert.exN] using not_lt.mp hk), List.getD_eq_default _ _ (by simpa [Cert.exC] using not_lt.mp hk)]
  -- all parts as sums over the orders
  have e1 : ∑ y, ∑ y', C.h (zz (t y) * zz (t y') + ss (t y) * ss (t y') * Real.cos (φ y - φ y')) = ∑ k ∈ range (C.L + 1), ∑ i ∈ range (C.L + 1 - k),
      C.α (k + i) * cw (k + i) k * ((∑ y, ss (t y) ^ k * D (k + i) k (zz (t y)) * Real.cos (k * φ y)) * (∑ y, ss (t y) ^ k * D (k + i) k (zz (t y)) * Real.cos (k * φ y)) +
        (∑ y, ss (t y) ^ k * D (k + i) k (zz (t y)) * Real.sin (k * φ y)) * (∑ y, ss (t y) ^ k * D (k + i) k (zz (t y)) * Real.sin (k * φ y))) := by
    have : ∀ y y', C.h (zz (t y) * zz (t y') + ss (t y) * ss (t y') * Real.cos (φ y - φ y')) = ∑ k ∈ range (C.L + 1), ∑ i ∈ range (C.L + 1 - k),
        C.α (k + i) * cw (k + i) k * (ss (t y) ^ k * D (k + i) k (zz (t y)) * (ss (t y') ^ k * D (k + i) k (zz (t y'))) * Real.cos (k * (φ y - φ y'))) := by
      intro y y'
      rw [← swap_sum C.L fun l k => C.α l * cw l k * (ss (t y) ^ k * D l k (zz (t y)) * (ss (t y') ^ k * D l k (zz (t y'))) * Real.cos (k * (φ y - φ y')))]
      refine sum_congr rfl fun l _ => ?_
      rw [P_polar l (zz_ss _) (zz_ss _), mul_sum]
      exact sum_congr rfl fun k _ => by ring
    simp only [this]
    rw [sum_congr rfl fun y _ => sum_comm, sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_congr rfl fun y _ => sum_comm, sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← bil k _ _ φ φ, mul_sum]
    exact sum_congr rfl fun y _ => by rw [mul_sum]
  have e2 : ∀ {B : Type} [Fintype B] (g : List (List (List ℤ))) (b : B → ℝ) (χ : B → ℝ), ∑ y, ∑ c, C.Kf g (t y) (b c) (φ y - χ c) = ∑ k ∈ range (C.L + 1), ∑ i ∈ range (C.L + 1 - k),
      ((∑ y, ss (t y) ^ k * D (k + i) k (zz (t y)) * Real.cos (k * φ y)) * (∑ c, C.γ g k i (b c) * Real.cos (k * χ c)) +
        (∑ y, ss (t y) ^ k * D (k + i) k (zz (t y)) * Real.sin (k * φ y)) * (∑ c, C.γ g k i (b c) * Real.sin (k * χ c))) := by
    intro B _ g b χ
    simp only [Cert.Kf]
    rw [sum_congr rfl fun y _ => sum_comm, sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_congr rfl fun y _ => sum_comm, sum_comm]
    exact sum_congr rfl fun i _ => (bil k _ _ φ χ)
  have e3 : ∀ {A B : Type} [Fintype A] [Fintype B] (g g' e e' : List (List (List ℤ))) (a : A → ℝ) (b : B → ℝ) (ψ : A → ℝ) (χ : B → ℝ),
      ∑ c, ∑ n, C.Km g g' e e' (a c) (b n) (ψ c - χ n) = ∑ k ∈ range (C.L + 1), (∑ i ∈ range (C.L + 1 - k),
        C.ρ k i * ((∑ c, C.γ g k i (a c) * Real.cos (k * ψ c)) * (∑ c, C.γ g' k i (b c) * Real.cos (k * χ c)) +
          (∑ c, C.γ g k i (a c) * Real.sin (k * ψ c)) * (∑ c, C.γ g' k i (b c) * Real.sin (k * χ c))) +
        ∑ i ∈ range (e.getD k []).length, ((∑ c, C.γ e k i (a c) * Real.cos (k * ψ c)) * (∑ c, C.γ e' k i (b c) * Real.cos (k * χ c)) +
          (∑ c, C.γ e k i (a c) * Real.sin (k * ψ c)) * (∑ c, C.γ e' k i (b c) * Real.sin (k * χ c)))) := by
    intro A B _ _ g g' e e' a b ψ χ
    simp only [Cert.Km]
    rw [sum_congr rfl fun y _ => sum_comm, sum_comm]
    refine sum_congr rfl fun k _ => ?_
    simp only [sum_add_distrib]
    congr 1
    · rw [sum_congr rfl fun y _ => sum_comm, sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← bil k _ _ ψ χ, mul_sum]
      exact sum_congr rfl fun y _ => by rw [mul_sum]; exact sum_congr rfl fun z _ => by ring
    · rw [sum_congr rfl fun y _ => sum_comm, sum_comm, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => (bil k _ _ ψ χ)
  rw [e1, e2, e2, e3, e3, e3]
  have six : ∀ (n : ℕ) (a b c d e f : ℕ → ℝ), ∑ k ∈ range n, a k + 2 * ∑ k ∈ range n, b k + 2 * ∑ k ∈ range n, c k + ∑ k ∈ range n, d k +
      2 * ∑ k ∈ range n, e k + ∑ k ∈ range n, f k = ∑ k ∈ range n, (a k + 2 * b k + 2 * c k + d k + 2 * e k + f k) := by
    intros; simp only [sum_add_distrib, mul_sum]
  rw [six]
  refine sum_nonneg fun k hk => ?_
  have hk := mem_range.mp hk
  rw [elen k]
  have split : ∀ (n m : ℕ) (a b c d1 d2 d3 e1 e2 e3 : ℕ → ℝ), ∑ i ∈ range n, a i + 2 * ∑ i ∈ range n, b i + 2 * ∑ i ∈ range n, c i +
      (∑ i ∈ range n, d1 i + ∑ i ∈ range m, e1 i) + 2 * (∑ i ∈ range n, d2 i + ∑ i ∈ range m, e2 i) + (∑ i ∈ range n, d3 i + ∑ i ∈ range m, e3 i) =
      ∑ i ∈ range n, (a i + 2 * b i + 2 * c i + d1 i + 2 * d2 i + d3 i) + ∑ i ∈ range m, (e1 i + 2 * e2 i + e3 i) := by
    intros; simp only [sum_add_distrib, mul_add, mul_sum]; ring
  rw [split]
  refine add_nonneg (sum_nonneg fun i hi => ?_) (sum_nonneg fun i _ => ?_)
  · have hi := mem_range.mp hi
    generalize (∑ y, ss (t y) ^ k * D (k + i) k (zz (t y)) * Real.cos (k * φ y)) = X
    generalize (∑ y, ss (t y) ^ k * D (k + i) k (zz (t y)) * Real.sin (k * φ y)) = X'
    have al0 : 0 ≤ C.α (k + i) := div_nonneg (by exact_mod_cast r1 (k + i) (by omega)) p2.le
    have cw0 : 0 ≤ cw (k + i) k := mul_nonneg (by split_ifs <;> norm_num) (coef_nonneg (by omega))
    by_cases kn : k < C.n
    · obtain ⟨q1, q2⟩ := r2 k kn i hi
      rcases q2 with q2 | ⟨q2, q3⟩
      · -- the weight is large enough
        have key : 1 ≤ C.α (k + i) * cw (k + i) k * C.ρ k i := by
          have f := fall_eq (l := k + i) k (by omega)
          have q : (2 ^ (2 * C.D.S) * fall (k + i) k : ℝ) ≤ C.al.getD (k + i) 0 * (if k = 0 then 1 else 2) * (C.rho.getD k []).getD i 0 := by
            have := q2; push_cast at this; exact_mod_cast this
          have c0 : 0 ≤ coef (k + i) k := coef_nonneg (by omega)
          have h := mul_le_mul_of_nonneg_left q c0
          have e : (2 : ℝ) ^ (2 * C.D.S) = 2 ^ C.D.S * 2 ^ C.D.S := by rw [two_mul, pow_add]
          rw [Cert.α, Cert.ρ, cw, div_mul_eq_mul_div, div_mul_div_comm, le_div_iff₀ (by positivity), one_mul, ← e]
          calc (2 : ℝ) ^ (2 * C.D.S) = coef (k + i) k * (2 ^ (2 * C.D.S) * fall (k + i) k) := by linear_combination (-(2 : ℝ) ^ (2 * C.D.S)) * f
            _ ≤ _ := h
            _ = _ := by push_cast; split_ifs <;> ring
        have ρ0 : 0 ≤ C.ρ k i := div_nonneg (by exact_mod_cast q1) p2.le
        generalize C.α (k + i) * cw (k + i) k = A at key ⊢
        generalize C.ρ k i = R at key ρ0 ⊢
        generalize (∑ c, C.γ C.gC k i (a c) * Real.cos (k * ψ c)) = U
        generalize (∑ c, C.γ C.gC k i (a c) * Real.sin (k * ψ c)) = U'
        generalize (∑ c, C.γ C.gN k i (b c) * Real.cos (k * χ c)) = W
        generalize (∑ c, C.γ C.gN k i (b c) * Real.sin (k * χ c)) = W'
        have R0 : 0 < R := by
          rcases ρ0.lt_or_eq with h | h
          · exact h
          · rw [← h] at key; norm_num at key
        have q4 : ∀ x w : ℝ, 0 ≤ A * (x * x) + 2 * (x * w) + R * (w * w) := by
          intro x w
          have : 0 ≤ R * (A * (x * x) + 2 * (x * w) + R * (w * w)) := by
            have e : R * (A * (x * x) + 2 * (x * w) + R * (w * w)) = (x + R * w) ^ 2 + (A * R - 1) * x ^ 2 := by ring
            rw [e]; exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
          exact nonneg_of_mul_nonneg_right this R0
        have h1 := q4 X (U + W); have h2 := q4 X' (U' + W')
        nlinarith [h1, h2]
      · simp only [γ_nil q2, γ_nil q3, zero_mul, sum_const_zero, mul_zero, add_zero]
        exact mul_nonneg (mul_nonneg al0 cw0) (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
    · have g1 : ent C.gC k i = [] := ent_nil (hC.trans_le (not_lt.mp kn))
      have g2 : ent C.gN k i = [] := ent_nil (hN.trans_le (not_lt.mp kn))
      simp only [γ_nil g1, γ_nil g2, zero_mul, sum_const_zero, mul_zero, add_zero]
      exact mul_nonneg (mul_nonneg al0 cw0) (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
  · generalize (∑ c, C.γ C.exC k i (a c) * Real.cos (k * ψ c)) = U
    generalize (∑ c, C.γ C.exC k i (a c) * Real.sin (k * ψ c)) = U'
    generalize (∑ c, C.γ C.exN k i (b c) * Real.cos (k * χ c)) = W
    generalize (∑ c, C.γ C.exN k i (b c) * Real.sin (k * χ c)) = W'
    nlinarith [sq_nonneg (U + W), sq_nonneg (U' + W')]

end
end N19.Pole
