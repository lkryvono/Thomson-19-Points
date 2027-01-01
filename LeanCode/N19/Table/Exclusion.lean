import N19.Table.Energy
import CAP.Slice.Sound

/-! # A table excludes a labelled triangulation

The values of the types and of the labels are integers with the unit `2^-13` for twice the energy. `Tbl` collects what the tests of a table prove, `table_excl` says that no minimizer has a hull whose
labels satisfy the test of `CAP/Slice/Kernel.lean`. -/
noncomputable section
namespace N19.Lab
open Finset CAP.Face CAP.Face.K CaseGeometry N19.Hull CAP.Census CAP.Slice
open scoped RealInnerProductSpace
local notation "B" => (4294967296 : ℕ)
attribute [local irreducible] CAP.Face.pk

/-- the bits of a key and of a label, the highest one first -/
def b6 (κ : ℕ) : List Bool := [κ.testBit 5, κ.testBit 4, κ.testBit 3, κ.testBit 2, κ.testBit 1, κ.testBit 0]
def b4 (x : ℕ) : List Bool := [x.testBit 3, x.testBit 2, x.testBit 1, x.testBit 0]

theorem TyP.mono {L : List Nd} {U : List ℕ} {l : Lq} {o : ℝ} {x1 x2 x3 : ℕ} {v1 v2 v3 : ℕ → ℝ} {k k' : ℝ} (h : TyP L U l o x1 x2 x3 v1 v2 v3 k) (le : k' ≤ k) : TyP L U l o x1 x2 x3 v1 v2 v3 k' :=
  fun x y z a1 a2 a3 a4 a5 a6 a7 a8 a9 => (sub_le_sub_right le _).trans (h x y z a1 a2 a3 a4 a5 a6 a7 a8 a9)
/-- the bound that belongs to the value `v` -/
def vb (K0 v : ℕ) : ℝ := (2147483648 - K0 - 8192 * v) / 2 ^ 26

/-- **What the tests of a table prove.** `t`, `u`: the trees of the types and of the labels; `l`: the numbers; `K0`: the offset of the values; `κ`: the bound of the pairs that are no edges, unit `2^-32`. -/
structure Tbl (L : List Nd) (hats : List ℕ) (oc : ℕ) (t u : Mx) (l : Lq) (K0 : ℕ) : Prop where
  tab : TabP 240 l
  ty : ∀ κ1 < 64, ∀ κ2 < 64, ∀ κ3 < 64, ∀ v, look t (b6 κ1 ++ (b6 κ2 ++ b6 κ3)) = v → v ≠ 0 →
    TyP L (uL 50 (nuL l) hats) l (oc / 2 ^ 50 + 65535 * (240 : ℕ) / 2 ^ 27) (κ1 % 16) (κ2 % 16) (κ3 % 16) (tf 240 l κ1) (tf 240 l κ2) (tf 240 l κ3) (vb K0 v) ∨
    TyP L (uL 50 (nuL l) hats) l (oc / 2 ^ 50 + 65535 * (240 : ℕ) / 2 ^ 27) (κ2 % 16) (κ3 % 16) (κ1 % 16) (tf 240 l κ2) (tf 240 l κ3) (tf 240 l κ1) (vb K0 v) ∨
    TyP L (uL 50 (nuL l) hats) l (oc / 2 ^ 50 + 65535 * (240 : ℕ) / 2 ^ 27) (κ3 % 16) (κ1 % 16) (κ2 % 16) (tf 240 l κ3) (tf 240 l κ1) (tf 240 l κ2) (vb K0 v)
  lbl : ∀ x < 16, ∀ v, look u (b4 x) = v → v ≠ 0 → 6908435304716 * ln l.d x + 137438953472 ≤ v * 137438953472
  out : ∀ x : ℝ, -1 ≤ x → x ≤ conp% → ((ln l.ks 0 * 262144 : ℕ) : ℝ) / 2 ^ 50 ≤ (√(2 - 2 * x))⁻¹ - serR l x

theorem perm3 {α : Type*} {k1 k2 k3 x y z : α} (h : [k1, k2, k3].Perm [x, y, z]) : (k1 = x ∧ k2 = y ∧ k3 = z) ∨ (k1 = x ∧ k2 = z ∧ k3 = y) ∨ (k1 = y ∧ k2 = x ∧ k3 = z) ∨ (k1 = y ∧ k2 = z ∧ k3 = x) ∨
    (k1 = z ∧ k2 = x ∧ k3 = y) ∨ (k1 = z ∧ k2 = y ∧ k3 = x) := by
  have m := List.mem_permutations.mpr h
  simp [List.permutations] at m
  tauto

variable {L : List Nd} {hats : List ℕ} {oc : ℕ} {t u : Mx} {l : Lq} {K0 : ℕ}
theorem set_rot {a b e : Label} : ({b, e, a} : Finset Label) = {a, b, e} := by ext; simp only [mem_insert, mem_singleton]; tauto
theorem set_sw {a b e : Label} : ({a, e, b} : Finset Label) = {a, b, e} := by ext; simp only [mem_insert, mem_singleton]; tauto
theorem ky_lt {T : Tri Label} {lab : Label → ℕ} (hl : ∀ v, lab v < 16) (x y z : Label) : ky T lab x y z < 64 ∧ ky T lab x y z % 16 = lab x := by
  have := hl x; have := Nat.mod_lt (lab (beh T y z x)) (show 0 < 4 by norm_num); unfold ky; omega
/-- the key does not depend on the order of the two other corners -/
theorem ky_sw {Y : Config} {A : Faceted Y} {T : Tri Label} (c : Compat A T) (lab : Label → ℕ) {a b e : Label} (t : ({a, b, e} : Finset Label) ∈ A.tiles) : ky T lab a b e = ky T lab a e b := by
  have t1 : ({b, e, a} : Finset Label) ∈ A.tiles := by rw [set_rot]; exact t
  obtain ⟨n1, n2, n3⟩ := tile_ne A t1
  unfold ky; rw [(beh_tile c n1 n2.symm n3.symm t1).2]
/-- the bound `k` for the triangle `x y z`, with its corners in one of their orders -/
def TyQ (L : List Nd) (hats : List ℕ) (oc : ℕ) (l : Lq) (T : Tri Label) (lab : Label → ℕ) (x y z : Label) (k : ℝ) : Prop :=
  ∃ a b e : Label, ({a, b, e} : Finset Label) = {x, y, z} ∧ TyP L (uL 50 (nuL l) hats) l (oc / 2 ^ 50 + 65535 * (240 : ℕ) / 2 ^ 27) (lab a) (lab b) (lab e)
    (tf 240 l (ky T lab a b e)) (tf 240 l (ky T lab b a e)) (tf 240 l (ky T lab e a b)) k
/-- the bound of a type for the corners `a, b, e` in one of their orders -/
theorem type_of (W : Tbl L hats oc t u l K0) {Y : Config} {A : Faceted Y} {T : Tri Label} (c : Compat A T) {lab : Label → ℕ} (hl : ∀ v, lab v < 16) {a b e : Label} (s : ({a, b, e} : Finset Label) ∈ A.tiles)
    {q : ℕ} (q0 : q ≠ 0) (h : look t (b6 (ky T lab a b e) ++ (b6 (ky T lab b e a) ++ b6 (ky T lab e a b))) = q) :
    TyQ L hats oc l T lab a b e (vb K0 q) := by
  have s1 : ({b, e, a} : Finset Label) ∈ A.tiles := by rw [set_rot]; exact s
  have s2 : ({e, a, b} : Finset Label) ∈ A.tiles := by rw [set_rot]; exact s1
  have h := W.ty _ (ky_lt hl a b e).1 _ (ky_lt hl b e a).1 _ (ky_lt hl e a b).1 _ h q0
  rw [(ky_lt hl a b e).2, (ky_lt hl b e a).2, (ky_lt hl e a b).2] at h
  rcases h with h | h | h
  · rw [ky_sw c lab s1] at h; exact ⟨a, b, e, rfl, h⟩
  · rw [ky_sw c lab s2] at h; exact ⟨b, e, a, set_rot, h⟩
  · rw [ky_sw c lab s] at h; exact ⟨e, a, b, set_rot.trans set_rot, h⟩
/-- the bound of a type for a triangle, from its keys in the order of the table -/
theorem type_tile (W : Tbl L hats oc t u l K0) {Y : Config} {A : Faceted Y} {T : Tri Label} (c : Compat A T) {lab : Label → ℕ} (hl : ∀ v, lab v < 16) {x y z : Label} (s : ({x, y, z} : Finset Label) ∈ A.tiles)
    {q : ℕ} (q0 : q ≠ 0) {k1 k2 k3 : List Bool} (perm : [k1, k2, k3].Perm [b6 (ky T lab x y z), b6 (ky T lab y z x), b6 (ky T lab z x y)]) (e : q = look t (k1 ++ (k2 ++ k3))) :
    TyQ L hats oc l T lab x y z (vb K0 q) := by
  have s1 : ({y, z, x} : Finset Label) ∈ A.tiles := by rw [set_rot]; exact s
  have s2 : ({z, x, y} : Finset Label) ∈ A.tiles := by rw [set_rot]; exact s1
  have s3 : ({x, z, y} : Finset Label) ∈ A.tiles := by rw [set_sw]; exact s
  have s4 : ({y, x, z} : Finset Label) ∈ A.tiles := by rw [set_sw]; exact s1
  have s5 : ({z, y, x} : Finset Label) ∈ A.tiles := by rw [set_sw]; exact s2
  have e1 := ky_sw c lab s
  have e2 := ky_sw c lab s1
  have e3 := ky_sw c lab s2
  have c1 : ({y, z, x} : Finset Label) = {x, y, z} := set_rot
  have c2 : ({z, x, y} : Finset Label) = {x, y, z} := set_rot.trans set_rot
  have c3 : ({x, z, y} : Finset Label) = {x, y, z} := set_sw
  have c4 : ({y, x, z} : Finset Label) = {x, y, z} := set_sw.trans c1
  have c5 : ({z, y, x} : Finset Label) = {x, y, z} := set_sw.trans c2
  have use : ∀ {a b e : Label}, ({a, b, e} : Finset Label) = {x, y, z} → ({a, b, e} : Finset Label) ∈ A.tiles → look t (b6 (ky T lab a b e) ++ (b6 (ky T lab b e a) ++ b6 (ky T lab e a b))) = q → TyQ L hats oc l T lab x y z (vb K0 q) :=
    fun {a b e} cs ts h => by
      obtain ⟨a', b', e', h1, h2⟩ := type_of W c hl ts q0 h
      exact ⟨a', b', e', h1.trans cs, h2⟩
  rcases perm3 perm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact use rfl s e.symm
  · exact use c3 s3 (by rw [← e1, ← e2, ← e3]; exact e.symm)
  · exact use c4 s4 (by rw [← e1, ← e2, ← e3]; exact e.symm)
  · exact use c1 s1 e.symm
  · exact use c2 s2 e.symm
  · exact use c5 s5 (by rw [← e1, ← e2, ← e3]; exact e.symm)

/-- the numbers of the final test -/
theorem num_end {G ks K0 oc lm cc Q D PP E : ℝ} (H : -(19 * (G / 2 ^ 26)) + 240 * (ks * 262144 / 2 ^ 50) + (34 * ((2147483648 - K0) / 2 ^ 26) - Q / 2 ^ 13 - 102 * (oc / 2 ^ 50 + 65535 * 240 / 2 ^ 27)) - PP ≤ 2 * E)
    (num : (304194437875691955 : ℝ) + 34 * K0 * 16777216 + 102 * (oc + 65535 * 240 * 8388608) + 19 * G * 16777216 + 6908435304716 * (19 * lm) + (1048575 - cc) * 137438953472 ≤
      240 * (ks * 262144) + 34 * 36028797018963968 + 19 * 137438953472)
    (s2 : PP ≤ (6908435304716 * (19 * lm) + 137438953472 * (D - 19)) / 2 ^ 50) (sum : Q + D + cc + 1 ≤ 1048576) (lt : E ≤ N19.U) : False := by
  have uu : N19.U * 2 ^ 51 < (304194437875691955 : ℝ) := by unfold N19.U; norm_num
  have H2 := mul_le_mul_of_nonneg_right H (show (0 : ℝ) ≤ 2 ^ 50 by positivity)
  have s4 := mul_le_mul_of_nonneg_right s2 (show (0 : ℝ) ≤ 2 ^ 50 by positivity)
  rw [div_mul_cancel₀ _ (by positivity)] at s4
  have e1 : (-(19 * (G / 2 ^ 26 : ℝ)) + 240 * (ks * 262144 / 2 ^ 50) + (34 * ((2147483648 - K0) / 2 ^ 26) - Q / 2 ^ 13 - 102 * (oc / 2 ^ 50 + 65535 * 240 / 2 ^ 27)) - PP) * 2 ^ 50 =
      -(19 * G * 16777216) + 240 * (ks * 262144) + 34 * 36028797018963968 - 34 * K0 * 16777216 - Q * 137438953472 - 102 * (oc + 65535 * 240 * 8388608) - PP * 2 ^ 50 := by ring
  rw [e1] at H2
  have s5 := mul_le_mul_of_nonneg_right sum (show (0 : ℝ) ≤ 137438953472 by norm_num)
  linarith

/-- the weights of the labels -/
theorem weights_sum (W : Tbl L hats oc t u l K0) {lab : Label → ℕ} (hl : ∀ v, lab v < 16) (hv : ∀ v, look u (b4 (lab v)) ≠ 0) :
    2 * Real.pi * ∑ v, wL l lab v ≤ (6908435304716 * (19 * l.m) + 137438953472 * (((∑ v, look u (b4 (lab v)) : ℕ) : ℝ) - 19)) / 2 ^ 50 := by
  have pi := Real.pi_lt_d20
  have e : ∑ v, wL l lab v = (19 * l.m + ∑ v, (ln l.d (lab v) : ℝ)) / 2 ^ 10 := by
    unfold wL; rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_div]; push_cast; ring
  have w : ∀ v, 6908435304716 * (ln l.d (lab v) : ℝ) ≤ 137438953472 * (look u (b4 (lab v)) : ℝ) - 137438953472 := fun v => by
    have := W.lbl _ (hl v) _ rfl (hv v)
    have : (6908435304716 * ln l.d (lab v) + 137438953472 : ℝ) ≤ look u (b4 (lab v)) * 137438953472 := by exact_mod_cast this
    linarith
  have w' : 6908435304716 * ∑ v, (ln l.d (lab v) : ℝ) ≤ 137438953472 * (((∑ v, look u (b4 (lab v)) : ℕ) : ℝ) - 19) := by
    rw [mul_sum]
    refine (sum_le_sum fun v _ => w v).trans (le_of_eq ?_)
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, Nat.cast_sum]; push_cast; ring
  have nn : 0 ≤ (19 * l.m + ∑ v, (ln l.d (lab v) : ℝ)) := add_nonneg (by positivity) (sum_nonneg fun v _ => Nat.cast_nonneg _)
  rw [e, le_div_iff₀ (by positivity)]
  have p2 : Real.pi * 2 ^ 41 ≤ 6908435304716 := by nlinarith
  have := mul_le_mul_of_nonneg_right p2 nn
  generalize (∑ v, (ln l.d (lab v) : ℝ)) = x at *
  have q : 2 * Real.pi * ((19 * l.m + x) / 2 ^ 10) * 2 ^ 50 = Real.pi * 2 ^ 41 * (19 * l.m + x) := by ring
  rw [q]; linarith

/-- **A labelled triangulation that satisfies the test is not the hull of a minimizer.** `cc`: `2 ^ 20 - 1` minus the bound for the sum of the values. -/
theorem table_excl (K : Known) (len : L.length = 50) (x0 : pt L 0 ≤ 2 * cap% ^ 2 - 1) (x1 : (2 - sep% ^ 2) / 2 ≤ pt L 49) (W : Tbl L hats oc t u l K0) {cc : ℕ} {G : ℤ}
    (hG : G = ∑ k ∈ range 6, gk l k)
    (num : (304194437875691955 : ℤ) + 34 * K0 * 16777216 + 102 * (oc + 65535 * 240 * 8388608) + 19 * G * 16777216 + 6908435304716 * (19 * l.m) + (1048575 - cc) * 137438953472 ≤
      240 * (ln l.ks 0 * 262144) + 34 * 36028797018963968 + 19 * 137438953472)
    {Y : Config} (hY : minimizes Y) {A : Faceted Y} {T : Tri Label} (c : Compat A T) {lab : Label → ℕ} (hl : ∀ v, lab v < 16)
    {F : Fin 34 → Label × Label × Label} (hF : ∀ d, T.adj (F d).1 (F d).2.1 ∧ T.ap (F d).1 (F d).2.1 = (F d).2.2)
    (cov : ∀ x y, T.adj x y → ∃ d, ({(F d).1, (F d).2.1, (F d).2.2} : Finset Label) = {x, y, T.ap x y}) {q : Fin 34 → ℕ}
    (hq : ∀ d, q d ≠ 0 ∧ ∃ k1 k2 k3, [k1, k2, k3].Perm [b6 (ky T lab (F d).1 (F d).2.1 (F d).2.2), b6 (ky T lab (F d).2.1 (F d).2.2 (F d).1), b6 (ky T lab (F d).2.2 (F d).1 (F d).2.1)] ∧
      q d = look t (k1 ++ (k2 ++ k3))) (hv : ∀ v, look u (b4 (lab v)) ≠ 0) (sum : ∑ d, q d + ∑ v, look u (b4 (lab v)) + cc < 1048576) : False := by
  have H := table_bound c K hY len x0 x1 W.tab hl W.out hF cov (q := fun d => vb K0 (q d)) fun d => by
    obtain ⟨q0, k1, k2, k3, perm, e⟩ := hq d
    have tile := c.tile _ _ (hF d).1
    rw [(hF d).2] at tile
    exact type_tile W c hl tile q0 perm e
  have s1 : ∑ d, (vb K0 (q d) - ((oc / 2 ^ 50 + 65535 * (240 : ℕ) / 2 ^ 27) + (oc / 2 ^ 50 + 65535 * (240 : ℕ) / 2 ^ 27) + (oc / 2 ^ 50 + 65535 * (240 : ℕ) / 2 ^ 27))) =
      34 * ((2147483648 - K0) / 2 ^ 26 : ℝ) - ((∑ d, q d : ℕ) : ℝ) / 2 ^ 13 - 102 * (oc / 2 ^ 50 + 65535 * 240 / 2 ^ 27) := by
    have e : ∀ d, vb K0 (q d) = (2147483648 - K0) / 2 ^ 26 - (q d : ℝ) / 2 ^ 13 := fun d => by unfold vb; ring
    rw [sum_sub_distrib, sum_congr rfl fun d _ => e d, sum_sub_distrib, sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, ← sum_div, Nat.cast_sum]; push_cast; ring
  have s3 : ∑ k ∈ range 6, (gk l k : ℝ) / 2 ^ 26 = (G : ℝ) / 2 ^ 26 := by rw [← sum_div, hG]; push_cast; rfl
  rw [s1, s3, Nat.cast_mul] at H
  have num := (Int.cast_le (R := ℝ)).mpr num
  push_cast at num
  have sum : ((∑ d, q d : ℕ) : ℝ) + ((∑ v, look u (b4 (lab v)) : ℕ) : ℝ) + cc + 1 ≤ 1048576 := by exact_mod_cast sum
  exact num_end H (by linarith) (weights_sum W hl hv) sum (K.h07 Y hY).1.le
end N19.Lab
