module

public import CAP.Face.FastMat
public import CAP.Face.Outer

/-! # The pairs of the fast test: lanes of the functions, pairs that are no edges -/

@[expose] public noncomputable section
namespace CAP.Face
open Real K

local notation "W" => (18446744073709551616 : ℕ)
attribute [local irreducible] pk

/-- six tables with `M` lanes -/
structure T6P (M : ℕ) (t : T6) (V : ℕ → ℕ → ℕ) : Prop where
  p1 : t.p1 = pk W M (V 0)
  p2 : t.p2 = pk W M (V 1)
  p3 : t.p3 = pk W M (V 2)
  p4 : t.p4 = pk W M (V 3)
  p5 : t.p5 = pk W M (V 4)
  p6 : t.p6 = pk W M (V 5)
  le : ∀ k < 6, ∀ j < M, V k j ≤ 33554432

/-- `∑ₖ s_k V_k` -/
def dt (s V : ℕ → ℕ) : ℕ := s 0 * V 0 + (s 1 * V 1 + (s 2 * V 2 + (s 3 * V 3 + (s 4 * V 4 + s 5 * V 5))))
def ht (s : ℕ → ℕ) : ℕ := s 0 + (s 1 + (s 2 + (s 3 + (s 4 + s 5))))
theorem dt_le {s V : ℕ → ℕ} (hs : ∀ k < 6, s k < 268435456) (hV : ∀ k < 6, V k ≤ 33554432) : dt s V ≤ 54043195528445952 := by
  have m : ∀ k < 6, s k * V k ≤ 9007199254740992 := fun k hk => (Nat.mul_le_mul (hs k hk).le (hV k hk)).trans (by norm_num)
  have := m 0 (by norm_num); have := m 1 (by norm_num); have := m 2 (by norm_num); have := m 3 (by norm_num); have := m 4 (by norm_num); have := m 5 (by norm_num)
  unfold dt; omega

theorem dt_congr {s V V' : ℕ → ℕ} (h : ∀ k < 6, V k = V' k) : dt s V = dt s V' := by
  unfold dt; rw [h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num), h 4 (by norm_num), h 5 (by norm_num)]
theorem ht_le {s : ℕ → ℕ} (hs : ∀ k < 6, s k < 268435456) : ht s ≤ 1610612736 := by
  have := hs 0 (by norm_num); have := hs 1 (by norm_num); have := hs 2 (by norm_num); have := hs 3 (by norm_num); have := hs 4 (by norm_num); have := hs 5 (by norm_num)
  unfold ht; omega

section
variable {S : S6} {σ : ℕ → ℕ → ℕ → ℕ} (H : S6P S σ) {M : ℕ} {t : T6} {V : ℕ → ℕ → ℕ} (T : T6P M t V)
include H T
/-- the function of the pair `y, z` in lanes -/
theorem pairE_eq {b K : ℕ} {β : ℕ → ℕ} (hb : b = pk W M β) (lb : ∀ j < M, 4611686018427387904 ≤ β j) (hK : K = pk W M fun _ => 16777216) {y z : ℕ} (hy : y < 19)
    (hz : z < 19) (ne : y ≠ z) : pairE S t b K (64 * (20 * y + z)) = pk W M fun j => β j + ht (fun k => σ k y z) * 16777216 - dt (fun k => σ k y z) fun k => V k j := by
  have L : ∀ k, lnS (mt (σ k)) (64 * (20 * y + z)) = σ k y z := fun k => lnS_mt (fun i _ j _ => (H.lt k i j).trans (by norm_num)) hy (by omega)
  have Lh : lnS S.h (64 * (20 * y + z)) = ht fun k => σ k y z := by
    rw [H.h]
    exact lnS_mt (fun i _ j _ => by
      have := H.lt 0 i j; have := H.lt 1 i j; have := H.lt 2 i j; have := H.lt 3 i j; have := H.lt 4 i j; have := H.lt 5 i j; omega) hy (by omega)
  unfold pairE
  show b + lnS S.h _ * K - (lnS S.s1 _ * t.p1 + (lnS S.s2 _ * t.p2 + (lnS S.s3 _ * t.p3 + (lnS S.s4 _ * t.p4 + (lnS S.s5 _ * t.p5 + lnS S.s6 _ * t.p6))))) = _
  rw [Lh, H.s1, H.s2, H.s3, H.s4, H.s5, H.s6, L, L, L, L, L, L, T.p1, T.p2, T.p3, T.p4, T.p5, T.p6, hb, hK]
  simp only [pk_mul, pk_add]
  rw [pk_sub]
  · rfl
  · intro j hj
    have d := dt_le (s := fun k => σ k y z) (V := fun k => V k j) (fun k hk => H.off k hk y hy z hz ne) fun k hk => T.le k hk j hj
    have := lb j hj
    simp only [dt] at d
    omega
end

/-! ### The grid -/
/-- **What the tables of the grid say**, as `OuP` without the lanes. -/
structure OuR (φ : ℕ → ℝ → ℝ) (n N : ℕ) (p : ℕ → ℝ) (V Q : ℕ → List ℕ) (iv ic l l' : ℕ → ℕ) : Prop where
  mono : ∀ i < n, p i < p (i + 1)
  lV : ∀ a ≤ n, N ≤ (V a).length
  lQ : ∀ i < n, N ≤ (Q i).length
  val : ∀ a ≤ n, ∀ j < N, φ j (p a) + 1 ≤ ((V a).getD j 0 : ℝ) / 2 ^ 24
  cur : ∀ i < n, ∀ j < N, ∃ c : ℝ, 1 + c * ((p (i + 1) - p i) ^ 2 / 8) ≤ ((Q i).getD j 0 : ℝ) / 2 ^ 24 ∧ Curved (fun t => -φ j t) (p i) (p (i + 1)) c
  inv : ∀ a ≤ n, (iv a : ℝ) / 2 ^ 50 ≤ (√(2 - 2 * p a))⁻¹
  inc : ∀ i < n, ∃ c : ℝ, c * ((p (i + 1) - p i) ^ 2 / 8) ≤ (ic i : ℝ) / 2 ^ 50 ∧ Curved (fun t => (√(2 - 2 * t))⁻¹) (p i) (p (i + 1)) c
  mon : ∀ i < n, l' i ≤ l i ∧ l' i ≤ l (i + 1)

theorem outer_core {φ : ℕ → ℝ → ℝ} {n N : ℕ} {p : ℕ → ℝ} {V Q : ℕ → List ℕ} {iv ic l l' : ℕ → ℕ} (P : OuR φ n N p V Q iv ic l l') (hn : 0 < n) {H : List ℕ}
    (len : H.length ≤ N) {k : ℕ} (nd : ∀ a ≤ n, k + l a + dot H (V a) ≤ iv a + K.sum H * 16777216) (iw : ∀ i < n, ic i + dot H (Q i) ≤ l' i + K.sum H * 16777216)
    {t : ℝ} (h0 : p 0 ≤ t) (h1 : t ≤ p n) : (k : ℝ) / 2 ^ 50 ≤ (√(2 - 2 * t))⁻¹ - ser φ H t := by
  obtain ⟨i, hi, ht⟩ := grid_cell hn h0 h1
  generalize hs : K.sum H = s at *
  have node : ∀ a ≤ n, (k : ℝ) / 2 ^ 50 + (l a : ℝ) / 2 ^ 50 ≤ (√(2 - 2 * p a))⁻¹ + -ser φ H (p a) := fun a ha => by
    have g := ser_value (P.lV a ha) (P.val a ha) len
    have ivh := P.inv a ha
    rw [hs] at g
    have key := (Nat.cast_le (α := ℝ)).mpr (nd a ha)
    push_cast at key g ⊢
    have : ((k : ℝ) / 2 ^ 50 + (l a : ℝ) / 2 ^ 50) = (k + l a) / 2 ^ 50 := by ring
    rw [this]
    have e2 : ((k + l a : ℝ)) / 2 ^ 50 ≤ (iv a : ℝ) / 2 ^ 50 + (s * 16777216 / 2 ^ 50 - (dot H (V a) : ℕ) / 2 ^ 50) := by
      rw [← sub_div, ← add_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  obtain ⟨c1, k1, u1⟩ := P.inc i hi
  obtain ⟨c2, u2, k2⟩ := ser_curved (P.lQ i hi) (P.cur i hi) len
  have m := P.mon i hi
  have fin := (u1.add u2).ge (P.mono i hi) (m := (k : ℝ) / 2 ^ 50) (e := (l' i : ℝ) / 2 ^ 50) (by positivity) ?_ ?_ ?_ ht
  · linarith
  · rw [hs] at k2
    have key := (Nat.cast_le (α := ℝ)).mpr (iw i hi)
    push_cast at key k2 ⊢
    rw [add_mul]
    refine (add_le_add k1 k2).trans ?_
    rw [← sub_div, ← add_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · have := node i (by omega)
    have : ((l' i : ℕ) : ℝ) / 2 ^ 50 ≤ l i / 2 ^ 50 := div_le_div_of_nonneg_right (by exact_mod_cast m.1) (by positivity)
    linarith
  · have := node (i + 1) (by omega)
    have : ((l' i : ℕ) : ℝ) / 2 ^ 50 ≤ l (i + 1) / 2 ^ 50 := div_le_div_of_nonneg_right (by exact_mod_cast m.2) (by positivity)
    linarith

/-- the coefficients of a pair as a list: `s₁, o₁, s₂, o₂, …` -/
def hh (o1 o2 : ℕ) (s : ℕ → ℕ) : List ℕ := [s 0, o1, s 1, o2, s 2, o2, s 3, o2, s 4, o2, s 5, o2]
theorem sum_hh (o1 o2 : ℕ) (s : ℕ → ℕ) : K.sum (hh o1 o2 s) = ht s + (o1 + 5 * o2) := by
  simp only [hh, K.sum, ht, Nat.add_eq]; ring
theorem dot_hh {o1 o2 : ℕ} {s : ℕ → ℕ} {P : List ℕ} (h : 12 ≤ P.length) : dot (hh o1 o2 s) P =
    dt s (fun k => P.getD (2 * k) 0) + (o1 * P.getD 1 0 + o2 * (P.getD 3 0 + P.getD 5 0 + P.getD 7 0 + P.getD 9 0 + P.getD 11 0)) := by
  match P, h with
  | p0 :: p1 :: p2 :: p3 :: p4 :: p5 :: p6 :: p7 :: p8 :: p9 :: p10 :: p11 :: P, _ => simp [hh, dot, dt]; ring

/-- the lanes of the grid -/
structure OgP (n o1 o2 : ℕ) (g : Og) (V Q : ℕ → List ℕ) (iv ic l l' : ℕ → ℕ) : Prop where
  T : ∃ X : ℕ → ℕ → ℕ, T6P (2 * n + 2) g.t X ∧ (∀ a ≤ n, ∀ k < 6, X k a = (V a).getD (2 * k) 0) ∧ ∀ i < n, ∀ k < 6, X k (n + 1 + i) = (Q i).getD (2 * k) 0
  B : ∃ β : ℕ → ℕ, g.B = pk W (2 * n + 2) β ∧ (∀ j < 2 * n + 2, 4611686018427387904 ≤ β j ∧ β j < 13835058055282163712) ∧
    (∀ a ≤ n, β a + l a + (o1 * (V a).getD 1 0 + o2 * ((V a).getD 3 0 + (V a).getD 5 0 + (V a).getD 7 0 + (V a).getD 9 0 + (V a).getD 11 0)) ≤
      9223372036854775808 + iv a + (o1 + 5 * o2) * 16777216) ∧
    ∀ i < n, β (n + 1 + i) + ic i + (o1 * (Q i).getD 1 0 + o2 * ((Q i).getD 3 0 + (Q i).getD 5 0 + (Q i).getD 7 0 + (Q i).getD 9 0 + (Q i).getD 11 0)) ≤
      9223372036854775808 + l' i + (o1 + 5 * o2) * 16777216
  K : g.K = pk W (2 * n + 2) fun _ => 16777216
  O : g.O = pk W (n + 1) fun _ => 1
  H : g.H = pk W (2 * n + 2) fun _ => 9223372036854775808

/-- **A pair that is no edge.** -/
theorem outF_sound {φ : ℕ → ℝ → ℝ} {n o1 o2 : ℕ} {p : ℕ → ℝ} {V Q : ℕ → List ℕ} {iv ic l l' : ℕ → ℕ} (R : OuR φ n 12 p V Q iv ic l l') (hn : 0 < n)
    {g : Og} (G : OgP n o1 o2 g V Q iv ic l l') {S : S6} {σ : ℕ → ℕ → ℕ → ℕ} (H : S6P S σ) {y z k : ℕ} (hy : y < 19) (hz : z < 19) (ne : y ≠ z) (hk : k < 1125899906842624)
    (h : allB (pairE S g.t g.B g.K (64 * (20 * y + z)) - k * g.O) g.H = true) {t : ℝ} (h0 : p 0 ≤ t) (h1 : t ≤ p n) :
    (k : ℝ) / 2 ^ 50 ≤ (√(2 - 2 * t))⁻¹ - ser φ (hh o1 o2 fun k => σ k y z) t := by
  obtain ⟨X, T, Xv, Xq⟩ := G.T
  obtain ⟨β, B, bb, Bv, Bq⟩ := G.B
  rw [pairE_eq H T B (fun j hj => (bb j hj).1) G.K hy hz ne, G.O, G.H, allB_iff, pk_mul] at h
  have s1 : ∀ k < 6, (fun k => σ k y z) k < 268435456 := fun k hk => H.off k hk y hy z hz ne
  generalize (fun k => σ k y z) = s at *
  have hts := ht_le s1
  have e : pk W (n + 1) (fun _ => k * 1) = pk W (2 * n + 2) fun j => if j < n + 1 then k else 0 := by
    rw [pk_extend (n := n + 1) (fun i hi => if_neg (by omega)) (by omega)]; exact pk_congr fun i hi => by rw [if_pos hi, mul_one]
  have d1 : ∀ j < 2 * n + 2, dt s (fun k => X k j) ≤ 54043195528445952 := fun j hj => dt_le s1 fun k hk => T.le k hk j hj
  rw [e, pk_sub (fun j hj => by
    have := d1 j hj; have := (bb j hj).1
    split_ifs <;> omega)] at h
  have A' := top_lanes (t := h) (hf := fun j hj => by
    have := (bb j hj).2
    refine lt_of_le_of_lt ((Nat.sub_le _ _).trans (Nat.sub_le _ _)) ?_
    omega)
  refine outer_core R hn (H := hh o1 o2 s) (by simp [hh]) (fun a ha => ?_) (fun i hi => ?_) h0 h1
  · have a1 := A' a (by omega)
    rw [if_pos (by omega)] at a1
    have a2 := Bv a ha
    have a3 := d1 a (by omega)
    have dv : dt s (fun k => (V a).getD (2 * k) 0) = dt s fun k => X k a := dt_congr fun k hk => (Xv a ha k hk).symm
    rw [sum_hh, dot_hh (R.lV a ha), dv]
    omega
  · have a1 := A' (n + 1 + i) (by omega)
    rw [if_neg (by omega)] at a1
    have a2 := Bq i hi
    have a3 := d1 (n + 1 + i) (by omega)
    have dv : dt s (fun k => (Q i).getD (2 * k) 0) = dt s fun k => X k (n + 1 + i) := dt_congr fun k hk => (Xq i hi k hk).symm
    rw [sum_hh, dot_hh (R.lQ i hi), dv]
    omega
end CAP.Face
