module

public import CAP.Lanes.Ops
public import CAP.Census.Kernel
public import CAP.Census.Step

/-!
# The census: what the kernel code does in a lane

`Rep l s S` says that the lane `l` of the packed state `s` is the state `S`. The packed filter is the filter `St.adm`, and
the packed step is the step `St.upd`.
-/

@[expose] public section

namespace CAP.Census

open CAP CAP.Lanes

/-- The lane `l` of the packed state is the state `S`. -/
structure Rep (ω L l : ℕ) (s : PS) (S : St) : Prop where
  q : ∀ i j, i < ω → j < ω → (bt ω (s.q i) l j = true ↔ S.q i j)
  t : ∀ i j, i < ω → j < ω → (bt ω (s.t j) l i = true ↔ S.q i j)
  u : ∀ i, i < ω → (bt ω s.u l i = true ↔ S.u i)
  g : ∀ k i, i < ω → (bt ω (s.g k) l i = true ↔ S.g k i)
  wf : s.s < 2 ^ (ω * L)
  s : slot ω s.s l = S.sl
  sl : S.sl < half ω

variable {ω β L l : ℕ} [hw : Wd ω β] {s : PS} {S : St} {D δ N : ℕ}

include hw

theorem bt_a {j : ℕ} (hl : l < L) (hj : j < ω) : bt ω (decode ω β (ones ω L) D).a l j = bt ω D l (3 * β) := bt_sp hl (by lane) hj

theorem bt_k {j : ℕ} (hl : l < L) (hj : j < ω) : bt ω (decode ω β (ones ω L) D).k l j = bt ω D l (3 * β + 1) := bt_sp hl (by lane) hj

theorem bt_x {j : ℕ} (hl : l < L) (hj : j < ω) :
    bt ω (decode ω β (ones ω L) D).x l j = (decide (j = nib ω β D l 0) && (bt ω D l (3 * β) || bt ω D l (3 * β + 1))) := by
  show bt ω (Nat.land (oh ω β _ D 0) (Nat.lor (sp ω _ (3 * β) D) (sp ω _ (3 * β + 1) D))) l j = _
  rw [bt_land, bt_lor, bt_oh hl (by lane) hj, bt_sp hl (by lane) hj, bt_sp hl (by lane) hj]

theorem bt_y {j : ℕ} (hl : l < L) (hj : j < ω) :
    bt ω (decode ω β (ones ω L) D).y l j = (decide (j = nib ω β D l β) && (bt ω D l (3 * β) || bt ω D l (3 * β + 1))) := by
  show bt ω (Nat.land (oh ω β _ D β) (Nat.lor (sp ω _ (3 * β) D) (sp ω _ (3 * β + 1) D))) l j = _
  rw [bt_land, bt_lor, bt_oh hl (by lane) hj, bt_sp hl (by lane) hj, bt_sp hl (by lane) hj]

theorem bt_c {j : ℕ} (hl : l < L) (hj : j < ω) :
    bt ω (decode ω β (ones ω L) D).c l j = (decide (j = nib ω β D l (2 * β)) && bt ω D l (3 * β)) := by
  show bt ω (Nat.land (oh ω β _ D (2 * β)) (sp ω _ (3 * β) D)) l j = _
  rw [bt_land, bt_oh hl (by lane) hj, bt_sp hl (by lane) hj]

/-- The test that a set has a common element with a singleton. -/
theorem bt_nz_one {X Y a j : ℕ} {b : Bool} (hl : l < L) (hj : j < ω) (ha : a < ω) (h : ∀ i, i < ω → bt ω Y l i = (decide (i = a) && b)) :
    bt ω (nz ω (ones ω L) (Nat.land X Y)) l j = (bt ω X l a && b) := by
  rw [bt_nz hl hj, Bool.eq_iff_iff, decide_eq_true_eq, Ne, slot_eq_zero, Bool.and_eq_true]
  push Not
  constructor
  · rintro ⟨i, hi, h1⟩
    rw [bt_land, h i hi, Bool.ne_false_iff, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨h1, rfl, h2⟩ := h1
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨a, ha, by rw [bt_land, h a ha, h1, h2]; simp⟩

theorem bt_sel_one {f : ℕ → ℕ} {Y a j : ℕ} {b : Bool} (hl : l < L) (hj : j < ω) (ha : a < ω)
    (h : ∀ i, i < ω → bt ω Y l i = (decide (i = a) && b)) : bt ω (sel ω (ones ω L) f Y) l j = (bt ω (f a) l j && b) := by
  rw [Bool.eq_iff_iff, bt_sel f Y hl hj, Bool.and_eq_true]
  constructor
  · rintro ⟨i, hi, h1, h2⟩
    rw [h i hi, Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨rfl, h1⟩ := h1
    exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨a, ha, by rw [h a ha, h2]; simp, h1⟩

omit hw in
theorem xor_iff {a b : Bool} {p q : Prop} (h1 : a = true ↔ p) (h2 : b = true ↔ q) : (a ^^ b) = true ↔ ¬ (p ↔ q) := by
  rw [← h1, ← h2]; cases a <;> cases b <;> simp

theorem bt_opn (h : Rep ω L l s S) {i : ℕ} (hi : i < ω) : bt ω (opn ω s) l i = true ↔ ¬ S.shut ω i := by
  unfold opn St.shut
  rw [bt_orN, not_forall]
  refine exists_congr fun j => ?_
  rw [Classical.not_imp]
  refine and_congr_right fun hj => ?_
  rw [bt_xor, xor_iff (h.q j i hj hi) (h.t i j hi hj)]
  exact not_congr iff_comm

omit hw in
theorem slot_nat {c : ℕ} (hl : l < L) (hc : c < 2 ^ ω) : slot ω (Nat.mul c (ones ω L)) l = c := by
  rcases Nat.eq_zero_or_pos ω with rfl | h
  · rw [slot_eq, pow_zero, Nat.mod_one]; omega
  · exact slot_const h hc hl

/-- The candidates that would raise the sum of the degrees too much. -/
theorem bt_bad {a1 a2 a3 a4 : ℕ} {j : ℕ} (hl : l < L) (hj : j < ω) (h1 : slot ω s.s l = S.sl) (h2 : S.sl < half ω) {p1 p2 p3 p4 : Prop}
    (e1 : bt ω a1 l j = true ↔ p1) (e2 : bt ω a2 l j = true ↔ p2) (e3 : bt ω a3 l j = true ↔ p3) (e4 : bt ω a4 l j = true ↔ p4) :
    bt ω (bad ω (ones ω L) a1 a2 a3 a4 s.s) l j = true ↔ ∃ k, k < 4 ∧ St.geq p1 p2 p3 p4 k ∧ ¬ k < S.sl := by
  have hs : ∀ k, k < 4 → bt ω (lt ω (ones ω L) (Nat.mul k (ones ω L)) s.s) l j = decide (k < S.sl) := by
    intro k hk
    have := half_ge ω β
    rw [bt_lt hl hj, h1, slot_nat hl (small_lt ω β (by omega)), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2]
  unfold bad
  simp only [bt_lor, bt_land, bt_no hl hj, hs 0 (by decide), hs 1 (by decide), hs 2 (by decide), hs 3 (by decide),
    Bool.or_eq_true, Bool.and_eq_true, e1, e2, e3, e4, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ((⟨h, h'⟩ | ⟨h, h'⟩) | (⟨h, h'⟩ | ⟨h, h'⟩))
    · exact ⟨0, by decide, h, h'⟩
    · exact ⟨1, by decide, h, h'⟩
    · exact ⟨2, by decide, h, h'⟩
    · exact ⟨3, by decide, h, h'⟩
  · rintro ⟨k, hk, h, h'⟩
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl ⟨h, h'⟩)
    · exact Or.inl (Or.inr ⟨h, h'⟩)
    · exact Or.inr (Or.inl ⟨h, h'⟩)
    · exact Or.inr (Or.inr ⟨h, h'⟩)

/-- What the filter computes in a lane. -/
structure FiltOk (ω l : ℕ) (f : Flt) (S : St) (δ N x y : ℕ) : Prop where
  qx : ∀ j, j < ω → (bt ω f.qx l j = true ↔ S.q x j)
  qy : ∀ j, j < ω → (bt ω f.qy l j = true ↔ S.q y j)
  nx : ∀ j, j < ω → (bt ω f.nx l j = true ↔ S.nbr x j)
  ny : ∀ j, j < ω → (bt ω f.ny l j = true ↔ S.nbr y j)
  a1 : ∀ j, j < ω → (bt ω f.a1 l j = true ↔ S.un1 δ x j)
  a2 : ∀ j, j < ω → (bt ω f.a2 l j = true ↔ S.un1 δ y j)
  a3 : ∀ j, j < ω → (bt ω f.a3 l j = true ↔ S.un3 δ x y j)
  a4 : ∀ j, j < ω → (bt ω f.a4 l j = true ↔ S.un4 δ x y j)
  ad : ∀ j, j < ω → (bt ω f.ad l j = true ↔ S.adm ω N δ (x, y) j)

theorem filt_ok (h : Rep ω L l s S) (hl : l < L) (hN : N ≤ ω) (hE : (bt ω D l (3 * β) || bt ω D l (3 * β + 1)) = true) :
    FiltOk ω l (filt ω (ones ω L) δ (2 ^ N - 1) s (decode ω β (ones ω L) D)) S δ N (nib ω β D l 0) (nib ω β D l β) := by
  have hx : ∀ i, i < ω → bt ω (decode ω β (ones ω L) D).x l i = (decide (i = nib ω β D l 0) && true) := fun i hi => by
    rw [bt_x hl hi, hE]
  have hy : ∀ i, i < ω → bt ω (decode ω β (ones ω L) D).y l i = (decide (i = nib ω β D l β) && true) := fun i hi => by
    rw [bt_y hl hi, hE]
  have bx := nib_lt (ω := ω) D l 0
  have by' := nib_lt (ω := ω) D l β
  generalize nib ω β D l 0 = x at *
  generalize nib ω β D l β = y at *
  generalize decode ω β (ones ω L) D = d at *
  have qx : ∀ j, j < ω → (bt ω (sel ω (ones ω L) s.q d.x) l j = true ↔ S.q x j) := fun j hj => by
    rw [bt_sel_one hl hj bx hx, Bool.and_true]; exact h.q x j bx hj
  have qy : ∀ j, j < ω → (bt ω (sel ω (ones ω L) s.q d.y) l j = true ↔ S.q y j) := fun j hj => by
    rw [bt_sel_one hl hj by' hy, Bool.and_true]; exact h.q y j by' hj
  have tx : ∀ j, j < ω → (bt ω (sel ω (ones ω L) s.t d.x) l j = true ↔ S.q j x) := fun j hj => by
    rw [bt_sel_one hl hj bx hx, Bool.and_true]; exact h.t j x hj bx
  have ty : ∀ j, j < ω → (bt ω (sel ω (ones ω L) s.t d.y) l j = true ↔ S.q j y) := fun j hj => by
    rw [bt_sel_one hl hj by' hy, Bool.and_true]; exact h.t j y hj by'
  have nx : ∀ j, j < ω → (bt ω (Nat.lor (sel ω (ones ω L) s.q d.x) (sel ω (ones ω L) s.t d.x)) l j = true ↔ S.nbr x j) :=
    fun j hj => by rw [bt_lor, Bool.or_eq_true, qx j hj, tx j hj]; rfl
  have ny : ∀ j, j < ω → (bt ω (Nat.lor (sel ω (ones ω L) s.q d.y) (sel ω (ones ω L) s.t d.y)) l j = true ↔ S.nbr y j) :=
    fun j hj => by rw [bt_lor, Bool.or_eq_true, qy j hj, ty j hj]; rfl
  have a1 : ∀ j, j < ω → (bt ω (filt ω (ones ω L) δ (2 ^ N - 1) s d).a1 l j = true ↔ S.un1 δ x j) := fun j hj => by
    show bt ω (Nat.land (no ω _ (Nat.lor _ _)) (nz ω _ (Nat.land _ _))) l j = true ↔ _
    rw [bt_land, bt_no hl hj, bt_nz_one hl hj bx hx, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
      nx j hj, h.g δ x bx]
    rfl
  have a2 : ∀ j, j < ω → (bt ω (filt ω (ones ω L) δ (2 ^ N - 1) s d).a2 l j = true ↔ S.un1 δ y j) := fun j hj => by
    show bt ω (Nat.land (no ω _ (Nat.lor _ _)) (nz ω _ (Nat.land _ _))) l j = true ↔ _
    rw [bt_land, bt_no hl hj, bt_nz_one hl hj by' hy, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
      ny j hj, h.g δ y by']
    rfl
  have a3 : ∀ j, j < ω → (bt ω (filt ω (ones ω L) δ (2 ^ N - 1) s d).a3 l j = true ↔ S.un3 δ x y j) := fun j hj => by
    show bt ω (Nat.land (no ω _ (Nat.land (Nat.lor _ _) (Nat.lor _ _))) _) l j = true ↔ _
    rw [bt_land, bt_no hl hj, bt_land, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true,
      nx j hj, ny j hj, h.g δ j hj, not_and_or]
    rfl
  have a4 : ∀ j, j < ω → (bt ω (filt ω (ones ω L) δ (2 ^ N - 1) s d).a4 l j = true ↔ S.un4 δ x y j) := fun j hj => by
    show bt ω (Nat.land (no ω _ (Nat.lor (Nat.lor _ _) (Nat.lor _ _))) _) l j = true ↔ _
    rw [bt_land, bt_no hl hj, bt_lor, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, Bool.or_eq_true,
      nx j hj, ny j hj, h.g _ j hj, not_or]
    rfl
  refine ⟨qx, qy, nx, ny, a1, a2, a3, a4, fun j hj => ?_⟩
  have hb := bt_bad hl hj h.s h.sl (a1 j hj) (a2 j hj) (a3 j hj) (a4 j hj)
  have hn : bt ω (Nat.mul (2 ^ N - 1) (ones ω L)) l j = decide (j < N) := by
    have h1 : 2 ^ N ≤ 2 ^ ω := Nat.pow_le_pow_right (by decide) hN
    have h2 := Nat.two_pow_pos N
    rw [bt_con hl (by omega) hj, Nat.testBit_two_pow_sub_one]
  have ho := bt_opn h hj
  have hu := h.u j hj
  have hj1 : (decide (j = 0) || bt ω s.u l (j - 1)) = true ↔ j = 0 ∨ S.u (j - 1) := by
    rw [Bool.or_eq_true, decide_eq_true_eq, h.u (j - 1) (by omega)]
  show bt ω (Nat.land (Nat.lor (Nat.land (Nat.land s.u (opn ω s)) (no ω _ (Nat.lor (Nat.lor d.x d.y) (Nat.lor _ _))))
    (Nat.land (Nat.land (next ω _ s.u) (no ω _ s.u)) (Nat.mul (2 ^ N - 1) _))) (no ω _ (bad ω _ _ _ _ _ s.s))) l j = true ↔ _
  rw [bt_land, bt_lor, bt_land, bt_land, bt_no hl hj, bt_lor, bt_lor, bt_lor, bt_land, bt_land, bt_no hl hj, bt_no hl hj, hn,
    bt_next hl hj, hx j hj, hy j hj]
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, decide_eq_true_eq, and_true,
    hu, ho, qy j hj, tx j hj, h.u (j - 1) (by omega)]
  unfold St.adm
  refine and_congr (or_congr ?_ ?_) ?_
  · unfold St.shut
    push Not
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩
      obtain ⟨k, hk, h7⟩ := h2
      exact ⟨h1, h3, h4, h5, h6, k, hk, h7⟩
    · rintro ⟨h1, h3, h4, h5, h6, k, hk, h7⟩
      exact ⟨⟨h1, k, hk, h7⟩, ⟨h3, h4⟩, h5, h6⟩
  · constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h2, h1, h3⟩
    · rintro ⟨h2, h1, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
  · constructor
    · intro h1 k hk h2
      by_contra h3
      exact h1 (hb.mpr ⟨k, hk, h2, h3⟩)
    · intro h1 h2
      obtain ⟨k, hk, h3, h4⟩ := hb.mp h2
      exact h4 (h1 k hk h3)

end CAP.Census
