module

public import CAP.Census.Run

/-!
# The census: all steps, and consecutive lanes

`pathOf ω β ds l` is the path that the lane `l` of the numbers `ds` describes. If the errors of the run are zero, then the lane
`l` of the state after `d` steps is the state of the path after `d` steps (`rep`), and two consecutive lanes pass the
tests of `CAP.Lanes.Next` (`next`).
-/

@[expose] public section

namespace CAP.Census

open CAP CAP.Lanes

variable {ω β L l : ℕ} [hw : Wd ω β] {D δ N : ℕ}

include hw

omit hw in
theorem nth_nil (i : ℕ) : nth [] i = 0 := rfl

omit hw in
theorem nth_cons_zero (a : ℕ) (l : List ℕ) : nth (a :: l) 0 = a := rfl

omit hw in
theorem nth_cons_succ (a : ℕ) (l : List ℕ) (i : ℕ) : nth (a :: l) (i + 1) = nth l i := rfl

/-- The state of the run after `d` steps. -/
noncomputable def at' (ω β O δ NN : ℕ) (ds : List ℕ) (r : RS) : ℕ → RS
  | 0 => r
  | d + 1 => stepR ω β O δ NN (nth ds d) (at' ω β O δ NN ds r d)

omit hw in
theorem run_eq (O δ NN : ℕ) (ds : List ℕ) (r : RS) : run ω β O δ NN ds r = at' ω β O δ NN ds r ds.length := by
  have key : ∀ (ds : List ℕ) (r : RS) (n : ℕ), at' ω β O δ NN ds r (n + 1) = at' ω β O δ NN ds.tail (stepR ω β O δ NN (nth ds 0) r) n := by
    intro ds r n
    induction n with
    | zero => rfl
    | succ n ih =>
      show stepR ω β O δ NN (nth ds (n + 1)) (at' ω β O δ NN ds r (n + 1)) = stepR ω β O δ NN (nth ds.tail n) _
      rw [ih]
      cases ds with
      | nil => rfl
      | cons a ds => rfl
  induction ds generalizing r with
  | nil => rfl
  | cons a ds ih =>
    show run ω β O δ NN ds (stepR ω β O δ NN a r) = _
    rw [ih, List.length_cons, key]; rfl

/-- The path in the lane `l`. -/
noncomputable def pathOf (ω β : ℕ) (ds : List ℕ) (l : ℕ) : Path (ℕ × ℕ) where
  act d := bt ω (nth ds d) l (3 * β) = true
  foc d := (nib ω β (nth ds d) l 0, nib ω β (nth ds d) l β)
  cho d := nib ω β (nth ds d) l (2 * β)

/-- The rules of the census. -/
noncomputable def rules (ω N δ : ℕ) : Rules St (ℕ × ℕ) := ⟨St.upd δ, St.adm ω N δ⟩

omit hw in
theorem inc_le {S : St} {x y c : ℕ} (h : ∀ k, k < 4 → S.ge δ x y c k → k < S.sl) : S.inc δ x y c ≤ S.sl := by
  classical
  have h4 : S.inc δ x y c ≤ 4 := by
    unfold St.inc; split_ifs <;> omega
  by_contra hn
  have h1 := h S.sl (by omega) ((St.ge_iff (by omega)).mpr (by omega))
  omega

omit hw in
theorem slot_single {X c : ℕ} (h : ∀ j, j < ω → bt ω X l j = decide (j = c)) (hc : c < ω) : slot ω X l = 2 ^ c := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_two_pow]
  by_cases hj : j < ω
  · rw [bt_slot hj, h j hj]; congr 1; exact propext eq_comm
  · rw [slot_testBit]; simp [hj, show c ≠ j by omega]

theorem c_lt (D : ℕ) : (decode ω β (ones ω L) D).c < 2 ^ (ω * L) := by
  have h1 : sp ω (ones ω L) (3 * β) D < 2 ^ (ω * L) := by
    unfold sp
    have h2 : Nat.land (Nat.shiftRight D (3 * β)) (ones ω L) ≤ ones ω L := Nat.and_le_right
    exact lt_of_le_of_lt (Nat.mul_le_mul_left (full ω) h2) (con_lt (by lane) (full_lt ω))
  exact lt_of_le_of_lt Nat.and_le_right h1

theorem bt_blw {j : ℕ} (hl : l < L) (ha : bt ω D l (3 * β) = true) (hj : j < ω) :
    bt ω (blw ω (ones ω L) (decode ω β (ones ω L) D).c) l j = decide (j < nib ω β D l (2 * β)) := by
  rw [← bt_slot hj, slot_blw (c_lt D) hl (nib_lt (ω := ω) D l (2 * β)) (slot_single (fun j hj => by rw [bt_c hl hj, ha, Bool.and_true]) (nib_lt (ω := ω) D l (2 * β))),
    Nat.testBit_two_pow_sub_one]

/-- The facts that the errors of one lane give. -/
structure LaneOk (ω β N δ : ℕ) (D l : ℕ) (S : St) (w : Bool) : Prop where
  stuck : bt ω D l (3 * β + 1) = true → ∀ j, j < ω → ¬ S.adm ω N δ (nib ω β D l 0, nib ω β D l β) j
  cho : bt ω D l (3 * β) = true → S.adm ω N δ (nib ω β D l 0, nib ω β D l β) (nib ω β D l (2 * β))
  foc : (bt ω D l (3 * β) || bt ω D l (3 * β + 1)) = true → S.q (nib ω β D l β) (nib ω β D l 0) ∧ ¬ S.q (nib ω β D l 0) (nib ω β D l β)
  low : bt ω D l (3 * β) = true → w = true → ∀ j, j < nib ω β D l (2 * β) → ¬ S.adm ω N δ (nib ω β D l 0, nib ω β D l β) j

theorem lane_ok {s : PS} {S : St} {W : ℕ} {w : Bool} (h : Rep ω L l s S) (hl : l < L) (hN : N ≤ ω) (hw : ∀ j, j < ω → bt ω W l j = w)
    (he : ∀ j, j < ω → bt ω (err1 ω (ones ω L) (decode ω β (ones ω L) D) (filt ω (ones ω L) δ (2 ^ N - 1) s (decode ω β (ones ω L) D)) W) l j =
      false) : LaneOk ω β N δ D l S w := by
  by_cases hE : (bt ω D l (3 * β) || bt ω D l (3 * β + 1)) = true
  swap
  · rw [Bool.not_eq_true, Bool.or_eq_false_iff] at hE
    refine ⟨fun h1 => ?_, fun h1 => ?_, fun h1 => ?_, fun h1 => ?_⟩
    · rw [hE.2] at h1; cases h1
    · rw [hE.1] at h1; cases h1
    · rw [hE.1, hE.2] at h1; cases h1
    · rw [hE.1] at h1; cases h1
  have hf := filt_ok (δ := δ) h hl hN hE
  have bx := nib_lt (ω := ω) D l 0
  have by' := nib_lt (ω := ω) D l β
  have bc := nib_lt (ω := ω) D l (2 * β)
  have hk : ∀ j, j < ω → bt ω (decode ω β (ones ω L) D).k l j = bt ω D l (3 * β + 1) := fun j hj => bt_k hl hj
  have ha : ∀ j, j < ω → bt ω (decode ω β (ones ω L) D).a l j = bt ω D l (3 * β) := fun j hj => bt_a hl hj
  have hx : ∀ i, i < ω → bt ω (decode ω β (ones ω L) D).x l i = decide (i = nib ω β D l 0) := fun i hi => by
    rw [bt_x hl hi, hE, Bool.and_true]
  have hy : ∀ i, i < ω → bt ω (decode ω β (ones ω L) D).y l i = decide (i = nib ω β D l β) := fun i hi => by
    rw [bt_y hl hi, hE, Bool.and_true]
  have hc : ∀ i, i < ω → bt ω (decode ω β (ones ω L) D).c l i = (decide (i = nib ω β D l (2 * β)) && bt ω D l (3 * β)) := fun i hi => bt_c hl hi
  have hb : bt ω D l (3 * β) = true → ∀ j, j < ω → bt ω (blw ω (ones ω L) (decode ω β (ones ω L) D).c) l j = decide (j < nib ω β D l (2 * β)) :=
    fun h1 j hj => bt_blw hl h1 hj
  generalize filt ω (ones ω L) δ (2 ^ N - 1) s (decode ω β (ones ω L) D) = f at *
  generalize decode ω β (ones ω L) D = d at *
  have he' : ∀ j, j < ω → ((bt ω d.k l j && bt ω f.ad l j) = false ∧ (bt ω d.c l j && !bt ω f.ad l j) = false) ∧
      ((bt ω d.x l j && !bt ω f.qy l j) = false ∧ (bt ω d.y l j && bt ω f.qx l j) = false) ∧
      (bt ω d.a l j && (bt ω (blw ω (ones ω L) d.c) l j && bt ω f.ad l j) && bt ω W l j) = false := by
    intro j hj
    have := he j hj
    unfold err1 at this
    rw [bt_lor, bt_lor, bt_lor, bt_lor, bt_land, bt_land, bt_no hl hj, bt_land, bt_no hl hj, bt_land, bt_land, bt_land, bt_land] at this
    simpa only [Bool.or_eq_false_iff] using this
  refine ⟨fun h1 j hj h2 => ?_, fun h1 => ?_, fun _ => ⟨?_, fun h2 => ?_⟩, fun h1 h2 j hj h3 => ?_⟩
  · have := (he' j hj).1.1
    rw [hk j hj, h1, (hf.ad j hj).mpr h2] at this
    cases this
  · have := (he' _ bc).1.2
    rw [hc _ bc, h1] at this
    simp only [decide_true, Bool.and_true, Bool.true_and, Bool.not_eq_false'] at this
    exact (hf.ad _ bc).mp this
  · have := (he' _ bx).2.1.1
    rw [hx _ bx] at this
    simp only [decide_true, Bool.true_and, Bool.not_eq_false'] at this
    exact (hf.qy _ bx).mp this
  · have := (he' _ by').2.1.2
    rw [hy _ by', (hf.qx _ by').mpr h2] at this
    simp at this
  · have hj' : j < ω := by omega
    have := (he' j hj').2.2
    rw [ha j hj', h1, hb h1 j hj', (hf.ad j hj').mpr h3, hw j hj', h2] at this
    simp [hj] at this

theorem LaneOk.inc {S : St} {w : Bool} (h : LaneOk ω β N δ D l S w) (ha : bt ω D l (3 * β) = true) :
    S.inc δ (nib ω β D l 0) (nib ω β D l β) (nib ω β D l (2 * β)) ≤ S.sl := inc_le (h.cho ha).2

/-- The facts that the errors of a pair of lanes give; `v` says that the lanes differ before this step. -/
structure PairOk (ω β N δ : ℕ) (D l : ℕ) (S : St) (v : Bool) : Prop where
  same : v = false → slot ω D l = slot ω D (l + 1) ∨ (bt ω D l (3 * β) = true ∧ bt ω D (l + 1) (3 * β) = true ∧
    nib ω β D l 0 = nib ω β D (l + 1) 0 ∧ nib ω β D l β = nib ω β D (l + 1) β ∧ nib ω β D l (2 * β) < nib ω β D (l + 1) (2 * β) ∧
    ∀ j, nib ω β D l (2 * β) < j → j < nib ω β D (l + 1) (2 * β) → ¬ S.adm ω N δ (nib ω β D l 0, nib ω β D l β) j)
  high : bt ω D l (3 * β) = true → v = true → ∀ j, nib ω β D l (2 * β) < j → j < ω → ¬ S.adm ω N δ (nib ω β D l 0, nib ω β D l β) j

/-- The lanes that differ from the next lane first at this step. -/
theorem bt_now {V : ℕ} {v : Bool} (hl : l < L) (hv : ∀ j, j < ω → bt ω V l j = v) {j : ℕ} (hj : j < ω) :
    bt ω (Nat.land (nz ω (ones ω L) (Nat.xor D (Nat.shiftRight D ω))) (no ω (ones ω L) V)) l j =
      (decide (slot ω D l ≠ slot ω D (l + 1)) && !v) := by
  rw [bt_land, bt_nz hl hj, bt_no hl hj, hv j hj]
  congr 2
  apply propext
  rw [not_iff_not, slot_eq_zero]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < ω
    · have := h i hi
      rw [bt_xor, bt_shr] at this
      rw [bt_slot hi, bt_slot hi]
      revert this; cases bt ω D l i <;> cases bt ω D (l + 1) i <;> simp
    · rw [slot_testBit, slot_testBit]; simp [hi]
  · intro h i hi
    rw [bt_xor, bt_shr, ← bt_slot hi, ← bt_slot hi, h, Bool.xor_self]

omit hw in
theorem fixed_lt (ω β : ℕ) [hw : Wd ω β] : fixed β < 2 ^ ω := by
  rcases hw.cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel

omit hw in
/-- The bits of the two labels and of the first flag. -/
theorem fixed_test (ω β : ℕ) [hw : Wd ω β] {j : ℕ} (hj : j < 2 * β ∨ j = 3 * β) : Nat.testBit (fixed β) j = true := by
  rcases hw.cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hj with hj | rfl
    · exact (by decide +kernel : ∀ j < 2 * 4, Nat.testBit (fixed 4) j = true) j hj
    · decide +kernel
  · rcases hj with hj | rfl
    · exact (by decide +kernel : ∀ j < 2 * 5, Nat.testBit (fixed 5) j = true) j hj
    · decide +kernel

theorem pair_ok {s : PS} {S : St} {V : ℕ} {v : Bool} (h : Rep ω L l s S) (hl : l < L) (hl' : v = false → l + 1 < L) (hN : N ≤ ω)
    (hv : ∀ j, j < ω → bt ω V l j = v)
    (he : ∀ j, j < ω → bt ω (err2 ω β (ones ω L) D (decode ω β (ones ω L) D) (filt ω (ones ω L) δ (2 ^ N - 1) s (decode ω β (ones ω L) D)) V
      (Nat.land (nz ω (ones ω L) (Nat.xor D (Nat.shiftRight D ω))) (no ω (ones ω L) V))) l j = false) :
    PairOk ω β N δ D l S v := by
  have hnow := fun j (hj : j < ω) => bt_now (D := D) hl hv hj
  generalize Nat.land (nz ω (ones ω L) (Nat.xor D (Nat.shiftRight D ω))) (no ω (ones ω L) V) = now at *
  have bc := nib_lt (ω := ω) D l (2 * β)
  have ha : ∀ j, j < ω → bt ω (decode ω β (ones ω L) D).a l j = bt ω D l (3 * β) := fun j hj => bt_a hl hj
  have hc : ∀ i, i < ω → bt ω (decode ω β (ones ω L) D).c l i = (decide (i = nib ω β D l (2 * β)) && bt ω D l (3 * β)) := fun i hi => bt_c hl hi
  have hb : bt ω D l (3 * β) = true → ∀ j, j < ω → bt ω (blw ω (ones ω L) (decode ω β (ones ω L) D).c) l j = decide (j < nib ω β D l (2 * β)) :=
    fun h1 j hj => bt_blw hl h1 hj
  have hc' : v = false → ∀ i, i < ω → bt ω (decode ω β (ones ω L) D).c (l + 1) i = (decide (i = nib ω β D (l + 1) (2 * β)) && bt ω D (l + 1) (3 * β)) :=
    fun h1 i hi => bt_c (hl' h1) hi
  have hb' : v = false → bt ω D (l + 1) (3 * β) = true → ∀ j, j < ω →
      bt ω (blw ω (ones ω L) (decode ω β (ones ω L) D).c) (l + 1) j = decide (j < nib ω β D (l + 1) (2 * β)) :=
    fun h1 h2 j hj => bt_blw (hl' h1) h2 hj
  have hE : bt ω D l (3 * β) = true → (bt ω D l (3 * β) || bt ω D l (3 * β + 1)) = true := fun h1 => by rw [h1]; rfl
  have hf : bt ω D l (3 * β) = true → FiltOk ω l (filt ω (ones ω L) δ (2 ^ N - 1) s (decode ω β (ones ω L) D)) S δ N (nib ω β D l 0) (nib ω β D l β) :=
    fun h1 => filt_ok h hl hN (hE h1)
  generalize filt ω (ones ω L) δ (2 ^ N - 1) s (decode ω β (ones ω L) D) = f at *
  generalize decode ω β (ones ω L) D = d at *
  have he' : ∀ j, j < ω → ((bt ω d.a l j && (!(bt ω d.c l j || bt ω (blw ω (ones ω L) d.c) l j) && bt ω f.ad l j)) && bt ω V l j) = false ∧
      (bt ω now l j && ((((!(bt ω d.c l j || bt ω (blw ω (ones ω L) d.c) l j) && bt ω f.ad l j) && bt ω (blw ω (ones ω L) d.c) (l + 1) j) ||
        ((bt ω D l j ^^ bt ω D (l + 1) j) && Nat.testBit (fixed β) j)) ||
          (!bt ω d.a l j || (bt ω d.c (l + 1) j && (bt ω d.c l j || bt ω (blw ω (ones ω L) d.c) l j))))) = false := by
    intro j hj
    have := he j hj
    unfold err2 at this
    have hc0 : bt ω (Nat.mul (fixed β) (ones ω L)) l j = Nat.testBit (fixed β) j := bt_con hl (fixed_lt ω β) hj
    simp only [bt_lor, bt_land, bt_no hl hj, bt_xor, bt_shr, hc0] at this
    simpa only [Bool.or_eq_false_iff] using this
  refine ⟨fun h1 => ?_, fun h1 h2 j hj hj' h3 => ?_⟩
  · subst h1
    by_cases hD : slot ω D l = slot ω D (l + 1)
    · exact Or.inl hD
    right
    have hn : ∀ j, j < ω → bt ω now l j = true := fun j hj => by rw [hnow j hj]; simp [hD]
    have e2 : ∀ j, j < ω → (((!(bt ω d.c l j || bt ω (blw ω (ones ω L) d.c) l j) && bt ω f.ad l j) && bt ω (blw ω (ones ω L) d.c) (l + 1) j) = false ∧
        ((bt ω D l j ^^ bt ω D (l + 1) j) && Nat.testBit (fixed β) j) = false) ∧
          bt ω d.a l j = true ∧ (bt ω d.c (l + 1) j && (bt ω d.c l j || bt ω (blw ω (ones ω L) d.c) l j)) = false := by
      intro j hj
      have := (he' j hj).2
      rw [hn j hj, Bool.true_and] at this
      simpa only [Bool.or_eq_false_iff, Bool.not_eq_false'] using this
    have a1 : bt ω D l (3 * β) = true := by rw [← ha 0 (by lane)]; exact (e2 0 (by lane)).2.1
    have eqb : ∀ j, j < ω → Nat.testBit (fixed β) j = true → bt ω D l j = bt ω D (l + 1) j := by
      intro j hj ht
      have := (e2 j hj).1.2
      rw [ht, Bool.and_true] at this
      revert this; cases bt ω D l j <;> cases bt ω D (l + 1) j <;> simp
    have a2 : bt ω D (l + 1) (3 * β) = true := (eqb (3 * β) (by lane) (fixed_test ω β (Or.inr rfl))).symm.trans a1
    have t8 : ∀ j, j < 2 * β → Nat.testBit (fixed β) j = true := fun j hj => fixed_test ω β (Or.inl hj)
    have x1 : nib ω β D l 0 = nib ω β D (l + 1) 0 := nib_congr fun j _ hj => eqb j (by lane) (t8 j (by omega))
    have x2 : nib ω β D l β = nib ω β D (l + 1) β := nib_congr fun j _ hj => eqb j (by lane) (t8 j (by omega))
    have bc' := nib_lt (ω := ω) D (l + 1) (2 * β)
    refine ⟨a1, a2, x1, x2, ?_, fun j h3 h4 h5 => ?_⟩
    · have := (e2 _ bc').2.2
      rw [hc' rfl _ bc', a2, hc _ bc', a1, hb a1 _ bc'] at this
      simp only [decide_true, Bool.and_true, Bool.true_and, Bool.or_eq_false_iff, decide_eq_false_iff_not] at this
      omega
    · have hj : j < ω := by omega
      have := (e2 j hj).1.1
      rw [hc j hj, a1, hb a1 j hj, hb' rfl a2 j hj, ((hf a1).ad j hj).mpr h5] at this
      simp [h4, show ¬ j = nib ω β D l (2 * β) by omega, show ¬ j < nib ω β D l (2 * β) by omega] at this
  · have := (he' j hj').1
    rw [ha j hj', h1, hc j hj', h1, hb h1 j hj', ((hf h1).ad j hj').mpr h3, hv j hj', h2] at this
    simp [show ¬ j = nib ω β D l (2 * β) by omega, show ¬ j < nib ω β D l (2 * β) by omega] at this

end CAP.Census
