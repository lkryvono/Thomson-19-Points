module

public import CAP.Face.Fun
public import CAP.Face.RowKernel

/-! # Meaning of the tests of the side functions -/

@[expose] public noncomputable section
namespace CAP.Face
open Real K

/-! ### Sums over lists -/
theorem dot_eq (H P : List ℕ) (h : H.length ≤ P.length) : dot H P = ∑ l ∈ Finset.range H.length, H.getD l 0 * P.getD l 0 := by
  induction H generalizing P with
  | nil => simp [dot]
  | cons a H ih => cases P with
    | nil => simp at h
    | cons p P =>
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      rw [← ih P (by simpa using h), Nat.add_comm]; rfl
theorem sum_eq (H : List ℕ) : K.sum H = ∑ l ∈ Finset.range H.length, H.getD l 0 := by
  induction H with
  | nil => simp [K.sum]
  | cons a H ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [← ih, Nat.add_comm]; rfl

/-! ### The series -/
/-- `∑ H_l φ_l` with the unit `2^-26`. -/
def ser (φ : ℕ → ℝ → ℝ) (H : List ℕ) (t : ℝ) : ℝ := ∑ l ∈ Finset.range H.length, (H.getD l 0 : ℝ) / 2 ^ 26 * φ l t

/-- Width of an interval in the unit of the corrections. -/
def sq8 (L : List Nd) (i : ℕ) : ℝ := (pt L (i+1) - pt L i) ^ 2 / 8

/-- Table of the basis functions `φ l`, `l < N`, on an axis. -/
structure Basis (φ : ℕ → ℝ → ℝ) (N : ℕ) (L : List Nd) (P Q : ℕ → List ℕ) : Prop where
  len : ∀ i < L.length, N ≤ (P i).length ∧ N ≤ (Q i).length
  val : ∀ i < L.length, ∀ l < N, φ l (pt L i) + 1 ≤ ((P i).getD l 0 : ℝ) / 2 ^ 24
  cur : ∀ i, i + 1 < L.length → ∀ l < N, ∃ c : ℝ, 1 + c * sq8 L i ≤ ((Q i).getD l 0 : ℝ) / 2 ^ 24 ∧
    Curved (fun t => -φ l t) (pt L i) (pt L (i+1)) c

theorem Basis.series {φ : ℕ → ℝ → ℝ} {N : ℕ} {L : List Nd} {P Q : ℕ → List ℕ} (B : Basis φ N L P Q) {H : List ℕ} (hH : H.length ≤ N)
    {i : ℕ} (hi : i + 1 < L.length) : ∃ c : ℝ, One L i (fun t => -ser φ H t) (fun a => -ser φ H (pt L a)) c ∧
      c * sq8 L i ≤ ((dot H (Q i) : ℕ) : ℝ) / 2 ^ 50 - (K.sum H * 16777216 : ℕ) / 2 ^ 50 := by
  have cur := B.cur i hi
  choose! c hc using cur
  have O := One.sum (L := L) (i := i) (Finset.range H.length) (F := fun l t => (H.getD l 0 : ℝ) / 2 ^ 26 * -φ l t)
    (V := fun l a => (H.getD l 0 : ℝ) / 2 ^ 26 * -φ l (pt L a)) (C := fun l => (H.getD l 0 : ℝ) / 2 ^ 26 * c l)
    fun l hl => (One.of_curved (hc l ((Finset.mem_range.mp hl).trans_le hH)).2).smul (by positivity)
  have e : ∀ t, ∑ l ∈ Finset.range H.length, (H.getD l 0 : ℝ) / 2 ^ 26 * -φ l t = -ser φ H t := fun t => by
    unfold ser; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun l _ => by ring
  refine ⟨∑ l ∈ Finset.range H.length, (H.getD l 0 : ℝ) / 2 ^ 26 * c l, ?_, ?_⟩
  · intro t ht
    have := O t ht
    simp only [e] at this
    exact this
  · rw [dot_eq H _ (hH.trans (B.len i (by omega)).2), sum_eq, ← sub_div, le_div_iff₀ (by positivity)]
    push_cast
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun l hl => ?_
    have := (hc l ((Finset.mem_range.mp hl).trans_le hH)).1
    rw [le_div_iff₀ (by positivity)] at this
    have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) (H.getD l 0))
    nlinarith

theorem Basis.value {φ : ℕ → ℝ → ℝ} {N : ℕ} {L : List Nd} {P Q : ℕ → List ℕ} (B : Basis φ N L P Q) {H : List ℕ} (hH : H.length ≤ N)
    {i : ℕ} (hi : i < L.length) :
    (K.sum H * 16777216 : ℕ) / 2 ^ 50 - ((dot H (P i) : ℕ) : ℝ) / 2 ^ 50 ≤ -ser φ H (pt L i) := by
  rw [dot_eq H _ (hH.trans (B.len i hi).1), sum_eq, ← sub_div, div_le_iff₀ (by positivity), ser]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, Finset.sum_mul]
  refine Finset.sum_le_sum fun l hl => ?_
  have := B.val i hi l ((Finset.mem_range.mp hl).trans_le hH)
  rw [le_div_iff₀ (by positivity)] at this
  have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) (H.getD l 0))
  nlinarith

/-! ### The inverse chord -/
theorem two_sub {x : ℕ} (hx : x < 16384) : (2 - 2 * (x / 16384 : ℝ)) = 2 * (Nat.sub 16384 x : ℕ) / 16384 ∧ (0 : ℝ) < (Nat.sub 16384 x : ℕ) := by
  have p : 0 < Nat.sub 16384 x := Nat.sub_pos_of_lt hx
  exact ⟨by rw [sub_eq hx.le]; push_cast; ring, by exact_mod_cast p⟩

theorem invOK_sound {x I : ℕ} (hx : x < 16384) (h : invOK x I = true) : (I : ℝ) / 2 ^ 50 ≤ (√(2 - 2 * (x / 16384)))⁻¹ := by
  have h := Nat.le_of_ble_eq_true h
  obtain ⟨e, p⟩ := two_sub hx
  rw [e]
  generalize Nat.sub 16384 x = r at *
  have h' : (I : ℝ) * I * (2 * r) ≤ 20769187434139310514121985316880384 := by exact_mod_cast h
  have s := sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * r / 16384)
  rw [← one_div, div_le_div_iff₀ (by positivity) s, one_mul]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, sq_sqrt (by positivity)]
  have : (I : ℝ) ^ 2 * (2 * r / 16384) = I * I * (2 * r) / 16384 := by ring
  rw [this, div_le_iff₀ (by norm_num)]
  exact h'.trans (by norm_num)

theorem invC_sound {x y C : ℕ} (hxy : x < y) (hy : y < 16384) (h : invC x y C = true) :
    ∃ c : ℝ, c * ((y / 16384 - x / 16384 : ℝ) ^ 2 / 8) ≤ C / 2 ^ 50 ∧ Curved (fun t => (√(2 - 2 * t))⁻¹) (x / 16384) (y / 16384) c := by
  simp only [invC, Bool.and_eq_true] at h
  obtain ⟨h0, h⟩ := h
  have h := Nat.le_of_ble_eq_true h
  have h0 : (0 : ℝ) < C := by exact_mod_cast Nat.le_of_ble_eq_true h0
  obtain ⟨e, p⟩ := two_sub hy
  have d : ((Nat.sub y x : ℕ) : ℝ) = y - x := sub_eq hxy.le
  have dp : (0 : ℝ) < (Nat.sub y x : ℕ) := by have : 0 < Nat.sub y x := Nat.sub_pos_of_lt hxy
                                              exact_mod_cast this
  generalize Nat.sub 16384 y = r at *
  generalize Nat.sub y x = w at *
  have h' : (3 * (w * w) * 140737488355328 : ℝ) * (3 * (w * w) * 140737488355328) * 16384 ≤ C * C * (2 * r * (2 * r) * (2 * r * (2 * r)) * (2 * r)) := by
    exact_mod_cast h
  have lt : (x / 16384 : ℝ) < y / 16384 := div_lt_div_of_pos_right (by linarith) (by norm_num)
  have wd : (y / 16384 - x / 16384 : ℝ) = w / 16384 := by rw [d]; ring
  refine ⟨3 / (3 * ((w / 16384 : ℝ) ^ 2 / 8) * 2 ^ 50 / C), ?_, inv_curved lt (by
    have : (y : ℝ) < 16384 := by exact_mod_cast hy
    exact (div_lt_one (by norm_num)).mpr this) (by positivity) ?_⟩
  · rw [wd]; refine le_of_eq ?_; field_simp
  · rw [e, div_pow, div_le_iff₀ (by positivity)]
    have : (3 * ((w / 16384 : ℝ) ^ 2 / 8) * 2 ^ 50) ^ 2 = (3 * (w * w) * 140737488355328) * (3 * (w * w) * 140737488355328) * 16384 / 16384 ^ 5 := by
      ring
    rw [this, div_le_iff₀ (by positivity)]
    refine h'.trans (le_of_eq ?_); field_simp

/-! ### The side property -/
/-- `β` is the table of the side function `f`: with the coefficient `d` of a further correction and weights up to `Λ`. -/
def SideP (L : List Nd) (i : ℕ) (f : ℝ → ℝ) (β : ℕ → ℝ) (Λ d : ℝ) : Prop :=
  ∃ (v : ℕ → ℝ) (c M : ℝ), One L i f v c ∧ (c + d) * sq8 L i ≤ M ∧ Λ * ((iv L i).e / 2 ^ 30) ≤ M ∧
    β i + M ≤ v i ∧ β (i+1) + M ≤ v (i+1)

/-! ### The table of an axis -/
def r0 : Row := ⟨0, 0, 0, 0, [], []⟩
/-- The table of the axis: `φ` are the basis functions, `far / 8192` is a lower bound for the squares of the sides. -/
structure TabR (φ : ℕ → ℝ → ℝ) (N far : ℕ) (L : List Nd) (R : List Row) : Prop where
  ax : Axis L
  len : R.length = L.length
  x : ∀ i < L.length, (R.getD i r0).x = (nd L i).x
  e : ∀ i, i + 1 < L.length → (iv L i).e ≤ (R.getD i r0).e
  I : ∀ i < L.length, invOK (R.getD i r0).x (R.getD i r0).I = true
  C : ∀ i, i + 1 < L.length → invC (R.getD i r0).x (R.getD (i+1) r0).x (R.getD i r0).C = true
  B : Basis φ N L (fun i => (R.getD i r0).P) (fun i => (R.getD i r0).Q)
  far0 : 0 < far
  far1 : ∀ i < L.length, (nd L i).x + far ≤ 16384

/-- The multiplier of the convexity: piecewise linear with the values `U i / 2^30` at the nodes. -/
def mu (L : List Nd) (U : List ℕ) : ℝ → ℝ := plf L fun i => (U.getD i 0 : ℝ) / 2 ^ 30
/-- The function of a side. -/
def side (φ : ℕ → ℝ → ℝ) (L : List Nd) (H U : List ℕ) (u : ℝ) : ℝ := (√(2 - 2 * u))⁻¹ - ser φ H u - 4 * mu L U u

theorem chk_len {lam far hs : ℕ} {H : List ℕ} {R : List Row} {U B : List ℕ} {M : ℕ} (h : chk lam far hs H M R U B = true) :
    U.length = R.length ∧ B.length = R.length := by
  induction R generalizing U B M with
  | nil => cases U <;> cases B <;> simp [chk] at h
  | cons r R ih =>
    cases U with
    | nil => simp [chk] at h
    | cons u U =>
      cases B with
      | nil => simp [chk] at h
      | cons b B =>
        rw [chk.eq_def] at h
        dsimp only at h
        cases R with
        | nil =>
          cases U with
          | nil => cases B with
            | nil => exact ⟨rfl, rfl⟩
            | cons b' B => simp at h
          | cons u' U => simp at h
        | cons r' R =>
          cases U with
          | nil => simp at h
          | cons u' U =>
            rw [Bool.and_eq_true] at h
            have := ih h.2
            simp only [List.length_cons] at this ⊢
            omega

/-- What the test says about an interval. -/
theorem chk_get {lam far hs : ℕ} {H : List ℕ} {R : List Row} {U B : List ℕ} {M : ℕ} (h : chk lam far hs H M R U B = true) :
    ∀ i, i + 1 < R.length → ∃ M', corr lam far hs H (R.getD i r0) (R.getD (i+1) r0) (U.getD i 0) (U.getD (i+1) 0) ≤ M' ∧
      nod hs H (R.getD i r0) (U.getD i 0) (B.getD i 0) M' = true ∧
      ∃ M'', corr lam far hs H (R.getD i r0) (R.getD (i+1) r0) (U.getD i 0) (U.getD (i+1) 0) ≤ M'' ∧
        nod hs H (R.getD (i+1) r0) (U.getD (i+1) 0) (B.getD (i+1) 0) M'' = true := by
  -- the first node of the list pays for `M`
  have first : ∀ {R : List Row} {U B : List ℕ} {M : ℕ}, chk lam far hs H M R U B = true → ∃ M', M ≤ M' ∧ nod hs H (R.getD 0 r0) (U.getD 0 0) (B.getD 0 0) M' = true := by
    intro R U B M h
    cases R with
    | nil => cases U <;> cases B <;> simp [chk] at h
    | cons r R =>
      cases U with
      | nil => simp [chk] at h
      | cons u U =>
        cases B with
        | nil => simp [chk] at h
        | cons b B =>
          rw [chk.eq_def] at h
          dsimp only at h
          cases R with
          | nil =>
            cases U with
            | nil => rw [Bool.and_eq_true] at h; exact ⟨M, le_rfl, by simpa using h.1⟩
            | cons u' U => simp at h
          | cons r' R =>
            cases U with
            | nil => simp at h
            | cons u' U =>
              rw [Bool.and_eq_true] at h
              exact ⟨mx M (corr lam far hs H r r' u u'), by rw [mx_eq]; exact Nat.le_max_left .., by simpa using h.1⟩
  induction R generalizing U B M with
  | nil => intro i hi; simp at hi
  | cons r R ih =>
    cases U with
    | nil => simp [chk] at h
    | cons u U =>
      cases B with
      | nil => simp [chk] at h
      | cons b B =>
        rw [chk.eq_def] at h
        dsimp only at h
        cases R with
        | nil => intro i hi; simp at hi
        | cons r' R =>
          cases U with
          | nil => simp at h
          | cons u' U =>
            rw [Bool.and_eq_true] at h
            intro i hi
            cases i with
            | zero =>
              obtain ⟨M'', m1, m2⟩ := first h.2
              exact ⟨mx M (corr lam far hs H r r' u u'), by rw [mx_eq]; exact Nat.le_max_right .., by simpa using h.1, M'',
                by simpa using m1, by simpa using m2⟩
            | succ i => simpa using ih h.2 i (by simpa using hi)

/-- The coefficient that the quotient needs on the interval `i`, see `Tri.quot`. -/
def quoC (L : List Nd) (U : List ℕ) (far i : ℕ) : ℝ :=
  4 * ((Nat.sub (U.getD i 0) (U.getD (i+1) 0) : ℕ) / 2 ^ 30 : ℝ) / ((pt L (i+1) - pt L i) * (far / 8192))

/-- The two tests at the ends of an interval, for any corrections `M0`, `M1` that are large enough. -/
theorem side_core {φ : ℕ → ℝ → ℝ} {N far : ℕ} {L : List Nd} {R : List Row} (T : TabR φ N far L R) {lam : ℕ} {H U : List ℕ} (hH : H.length ≤ N)
    {i : ℕ} (hi : i + 1 < L.length) {M0 M1 y0 y1 : ℕ}
    (l0 : corr lam far (K.sum H) H (R.getD i r0) (R.getD (i+1) r0) (U.getD i 0) (U.getD (i+1) 0) ≤ M0) (n0 : nod (K.sum H) H (R.getD i r0) (U.getD i 0) y0 M0 = true)
    (l1 : corr lam far (K.sum H) H (R.getD i r0) (R.getD (i+1) r0) (U.getD i 0) (U.getD (i+1) 0) ≤ M1) (n1 : nod (K.sum H) H (R.getD (i+1) r0) (U.getD (i+1) 0) y1 M1 = true)
    {β : ℕ → ℝ} (hβ0 : β i = (y0 : ℝ) / 2 ^ 50 - 128) (hβ1 : β (i+1) = (y1 : ℝ) / 2 ^ 50 - 128) :
    SideP L i (side φ L H U) β (lam / 2 ^ 20) (quoC L U far i) := by
  have hi' : i < L.length := by omega
  have ex := T.x i hi'
  have ex' := T.x (i+1) hi
  have he := T.e i hi
  have I0 := invOK_sound (by rw [ex]; exact (lt_of_le_of_lt (T.ax.nice i hi').2.1 (T.ax.nice i hi').2.2)) (T.I i hi')
  have I1 := invOK_sound (by rw [ex']; exact (lt_of_le_of_lt (T.ax.nice (i+1) hi).2.1 (T.ax.nice (i+1) hi).2.2)) (T.I (i+1) hi)
  obtain ⟨c1, C1, O1⟩ := invC_sound (by rw [ex, ex']; exact (T.ax.step i hi).2.2.1)
    (by rw [ex']; exact (lt_of_le_of_lt (T.ax.nice (i+1) hi).2.1 (T.ax.nice (i+1) hi).2.2)) (T.C i hi)
  obtain ⟨c2, O2, C2⟩ := T.B.series hH hi
  have V0 := T.B.value hH hi'
  have V1 := T.B.value hH hi
  have O7 := One.pl_mul T.ax (fun i => (U.getD i 0 : ℝ) / 2 ^ 30) (-4) 0 hi
  have lt : (nd L i).x < (nd L (i+1)).x := (T.ax.step i hi).2.2.1
  have p0 : pt L i = ((R.getD i r0).x : ℝ) / 16384 := by rw [ex]; rfl
  have p1 : pt L (i+1) = ((R.getD (i+1) r0).x : ℝ) / 16384 := by rw [ex']; rfl
  rw [← ex, ← ex'] at lt
  rw [← p0, ← p1] at O1 C1
  rw [← p0] at I0
  rw [← p1] at I1
  have F0 : (0 : ℝ) < far := by exact_mod_cast T.far0
  unfold quoC
  generalize hr : R.getD i r0 = r at *
  generalize hr' : R.getD (i+1) r0 = r' at *
  generalize hm : U.getD i 0 = m at *
  generalize hm' : U.getD (i+1) 0 = m' at *
  simp only [nod, Nat.mul_eq, Nat.add_eq] at n0 n1
  have h0 := Nat.le_of_ble_eq_true n0
  have h1 := Nat.le_of_ble_eq_true n1
  have wp : (0 : ℝ) < pt L (i+1) - pt L i := sub_pos.mpr (pt_lt T.ax hi)
  have wx : ((Nat.sub r'.x r.x : ℕ) : ℝ) = 16384 * (pt L (i+1) - pt L i) := by rw [sub_eq lt.le, p0, p1]; ring
  have Q := div_ge (Nat.sub m m' * Nat.sub r'.x r.x * 262144) far
  simp only [corr, Nat.mul_eq, Nat.add_eq] at l0 l1
  generalize hdm : Nat.sub m m' = dm at *
  generalize Nat.div (dm * Nat.sub r'.x r.x * 262144) far = G2 at *
  have S := sub_ge (r.C + (dot H r.Q + (G2 + 1))) (K.sum H * 16777216)
  rw [mx_eq] at l0 l1
  have m1 : ((lam * r.e : ℕ) : ℝ) ≤ min (M0 : ℝ) M1 := by
    rw [le_min_iff]; exact ⟨by exact_mod_cast (le_max_left _ _).trans l0, by exact_mod_cast (le_max_left _ _).trans l1⟩
  have m2 : ((Nat.sub (r.C + (dot H r.Q + (G2 + 1))) (K.sum H * 16777216) : ℕ) : ℝ) ≤ min (M0 : ℝ) M1 := by
    rw [le_min_iff]; exact ⟨by exact_mod_cast (le_max_right _ _).trans l0, by exact_mod_cast (le_max_right _ _).trans l1⟩
  have S' := S.trans m2
  clear S m2 l0 l1
  have b0 : min (M0 : ℝ) M1 ≤ M0 := min_le_left ..
  have b1 : min (M0 : ℝ) M1 ≤ M1 := min_le_right ..
  generalize min (M0 : ℝ) M1 = M at *
  generalize K.sum H = hs at *
  have h0' := (Nat.cast_le (α := ℝ)).mpr h0
  have h1' := (Nat.cast_le (α := ℝ)).mpr h1
  push_cast at h0' h1' S' m1 Q V0 V1 C2
  rw [wx] at Q
  have O := ((One.of_curved O1).add O2).add O7
  refine ⟨_, _, M / 2 ^ 50, O.congr fun t _ => ?_, ?_, ?_, ?_, ?_⟩
  · unfold side mu; ring
  · rw [le_div_iff₀ (by positivity)]
    unfold sq8 at *
    generalize pt L (i+1) - pt L i = w at *
    have e5 : (4 * ((dm : ℝ) / 2 ^ 30) / (w * (far / 8192))) * (w ^ 2 / 8) * 2 ^ 50 = dm * (16384 * w) * 262144 / far := by
      field_simp; ring
    rw [le_div_iff₀ (by positivity)] at C1
    rw [← sub_div, le_div_iff₀ (by positivity)] at C2
    simp only [mul_zero, zero_mul, zero_div, add_zero]
    linarith
  · have : ((iv L i).e : ℝ) ≤ r.e := by exact_mod_cast he
    have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) lam)
    rw [le_div_iff₀ (by positivity)]
    calc (lam : ℝ) / 2 ^ 20 * ((iv L i).e / 2 ^ 30) * 2 ^ 50 = lam * (iv L i).e := by ring
      _ ≤ _ := this.trans m1
  · simp only [hm, hβ0]
    have : (y0 : ℝ) / 2 ^ 50 - 128 + M / 2 ^ 50 = (y0 + M - 128 * 2 ^ 50) / 2 ^ 50 := by ring
    rw [this, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at I0
    rw [← sub_div, div_le_iff₀ (by positivity)] at V0
    linarith
  · simp only [hm', hβ1]
    have : (y1 : ℝ) / 2 ^ 50 - 128 + M / 2 ^ 50 = (y1 + M - 128 * 2 ^ 50) / 2 ^ 50 := by ring
    rw [this, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at I1
    rw [← sub_div, div_le_iff₀ (by positivity)] at V1
    linarith
theorem chk_sound {φ : ℕ → ℝ → ℝ} {N far : ℕ} {L : List Nd} {R : List Row} (T : TabR φ N far L R) {lam : ℕ} {H U : List ℕ} (hH : H.length ≤ N)
    {B : List ℕ} (h : chk lam far (K.sum H) H 0 R U B = true) {i : ℕ} (hi : i + 1 < L.length) :
    SideP L i (side φ L H U) (fun a => (B.getD a 0 : ℝ) / 2 ^ 50 - 128) (lam / 2 ^ 20) (quoC L U far i) := by
  obtain ⟨M0, l0, n0, M1, l1, n1⟩ := chk_get h i (by rw [T.len]; exact hi)
  exact side_core T hH hi l0 n0 l1 n1 rfl rfl
end CAP.Face
