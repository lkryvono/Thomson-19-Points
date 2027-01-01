module

public import CAP.Census.Lane
public import CAP.Lanes.Reach

/-!
# The census: a step of all lanes
-/

@[expose] public section

namespace CAP.Census

open CAP CAP.Lanes

variable {ω β L l : ℕ} [hw : Wd ω β] {s : PS} {S : St} {D δ N : ℕ}

include hw

theorem slot_dec1 {A M a : ℕ} {b : Bool} (hA : A < 2 ^ (ω * L)) (hl : l < L) (ha : slot ω A l = a) (h : a < half ω)
    (hb : bt ω M l 0 = b) (hba : (if b then 1 else 0) ≤ a) :
    slot ω (dec ω (ones ω L) A M) l = a - if b then 1 else 0 := by
  have h3 := half_pos ω
  rw [slot_dec (by lane) hA hl, ha, hb, Nat.mod_eq_of_lt h]
  split_ifs at hba ⊢
  · rw [show a + half ω - 1 = a - 1 + half ω by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt h, Nat.sub_zero]

theorem dec_lt (A M : ℕ) : dec ω (ones ω L) A M < 2 ^ (ω * L) := lo_lt (by lane) _

omit hw in
theorem not_iff_true {b : Bool} {p : Prop} (h : b = true ↔ p) : (!b) = true ↔ ¬ p := by
  rw [← h]; cases b <;> simp

open Classical in
/-- The packed step in a lane that has a step here. -/
theorem step_act (h : Rep ω L l s S) (hl : l < L) (ha : bt ω D l (3 * β) = true) {f : Flt}
    (hf : FiltOk ω l f S δ N (nib ω β D l 0) (nib ω β D l β)) (hc : S.inc δ (nib ω β D l 0) (nib ω β D l β) (nib ω β D l (2 * β)) ≤ S.sl) :
    Rep ω L l (step ω (ones ω L) s (decode ω β (ones ω L) D) f) (S.upd δ (nib ω β D l 0, nib ω β D l β) (nib ω β D l (2 * β))) := by
  have hE : (bt ω D l (3 * β) || bt ω D l (3 * β + 1)) = true := by rw [ha]; rfl
  have hx : ∀ i, i < ω → bt ω (decode ω β (ones ω L) D).x l i = (decide (i = nib ω β D l 0) && true) := fun i hi => by
    rw [bt_x hl hi, hE]
  have hy : ∀ i, i < ω → bt ω (decode ω β (ones ω L) D).y l i = (decide (i = nib ω β D l β) && true) := fun i hi => by
    rw [bt_y hl hi, hE]
  have hz : ∀ i, i < ω → bt ω (decode ω β (ones ω L) D).c l i = (decide (i = nib ω β D l (2 * β)) && true) := fun i hi => by
    rw [bt_c hl hi, ha]
  have hA : ∀ i, i < ω → bt ω (decode ω β (ones ω L) D).a l i = true := fun i hi => by rw [bt_a hl hi, ha]
  have bx := nib_lt (ω := ω) D l 0
  have by' := nib_lt (ω := ω) D l β
  have bc := nib_lt (ω := ω) D l (2 * β)
  generalize nib ω β D l 0 = x at *
  generalize nib ω β D l β = y at *
  generalize nib ω β D l (2 * β) = c at *
  generalize decode ω β (ones ω L) D = d at *
  simp only [Bool.and_true] at hx hy hz
  have hxa : ∀ i, i < ω → bt ω (Nat.land d.x d.a) l i = decide (i = x) := fun i hi => by
    rw [bt_land, hx i hi, hA i hi, Bool.and_true]
  have one : ∀ {A : ℕ} {p : Prop}, (bt ω A l c = true ↔ p) → ∀ i, i < ω → (bt ω (nz ω (ones ω L) (Nat.land A d.c)) l i = true ↔ p) :=
    fun {A p} hp i hi => by
      rw [bt_nz_one (b := true) hl hi bc (fun i hi => by rw [hz i hi, Bool.and_true]), Bool.and_true]; exact hp
  have hnx := one (hf.nx c bc)
  have hny := one (hf.ny c bc)
  refine ⟨fun i j hi hj => ?_, fun i j hi hj => ?_, fun i hi => ?_, fun k i hi => ?_, lo_lt (by lane) _, ?_, ?_⟩
  · show bt ω (Nat.lor (s.q i) (Nat.lor (Nat.land (sp ω _ i _) d.y) (Nat.lor (Nat.land (sp ω _ i d.y) d.c)
      (Nat.land (sp ω _ i d.c) d.x)))) l j = true ↔ _
    simp only [bt_lor, bt_land, bt_sp hl hi hj, hxa i hi, hx j hj, hy i hi, hy j hj, hz i hi, hz j hj, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, h.q i j hi hj]
    rfl
  · show bt ω (Nat.lor (s.t j) (Nat.lor (Nat.land (sp ω _ j d.y) _) (Nat.lor (Nat.land (sp ω _ j d.c) d.y)
      (Nat.land (sp ω _ j d.x) d.c)))) l i = true ↔ _
    simp only [bt_lor, bt_land, bt_sp hl hj hi, hxa i hi, hx j hj, hy i hi, hy j hj, hz i hi, hz j hj, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, h.t i j hi hj]
    show _ ↔ S.q i j ∨ (i = x ∧ j = y) ∨ (i = y ∧ j = c) ∨ (i = c ∧ j = x)
    rw [and_comm (a := j = y), and_comm (a := j = c), and_comm (a := j = x)]
  · show bt ω (Nat.lor s.u d.c) l i = true ↔ S.u i ∨ i = c
    rw [bt_lor, Bool.or_eq_true, h.u i hi, hz i hi, decide_eq_true_eq]
  · have e1 : bt ω (Nat.land d.a (Nat.lor (Nat.lor (Nat.land d.x (no ω (ones ω L) (nz ω (ones ω L) (Nat.land f.nx d.c))))
        (Nat.land d.y (no ω (ones ω L) (nz ω (ones ω L) (Nat.land f.ny d.c)))))
        (Nat.land d.c (no ω (ones ω L) (Nat.land (nz ω (ones ω L) (Nat.land f.nx d.c)) (nz ω (ones ω L) (Nat.land f.ny d.c))))))) l i = true ↔
        ((i = x ∧ ¬ S.nbr x c) ∨ (i = y ∧ ¬ S.nbr y c) ∨ (i = c ∧ (¬ S.nbr x c ∨ ¬ S.nbr y c))) := by
      simp only [bt_land, bt_lor, bt_no hl hi, hA i hi, hx i hi, hy i hi, hz i hi, Bool.true_and, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq, not_iff_true (hnx i hi), not_iff_true (hny i hi)]
      rw [or_assoc, show ((!(bt ω (nz ω (ones ω L) (Nat.land f.nx d.c)) l i && bt ω (nz ω (ones ω L) (Nat.land f.ny d.c)) l i)) = true ↔
        (¬ S.nbr x c ∨ ¬ S.nbr y c)) by rw [Bool.not_and, Bool.or_eq_true, not_iff_true (hnx i hi), not_iff_true (hny i hi)]]
    have e2 : bt ω (Nat.land d.c (no ω (ones ω L) (Nat.lor (nz ω (ones ω L) (Nat.land f.nx d.c)) (nz ω (ones ω L) (Nat.land f.ny d.c))))) l i =
        true ↔ (i = c ∧ ¬ S.nbr x c ∧ ¬ S.nbr y c) := by
      rw [bt_land, bt_no hl hi, bt_lor, hz i hi, Bool.and_eq_true, decide_eq_true_eq, Bool.not_or, Bool.and_eq_true,
        not_iff_true (hnx i hi), not_iff_true (hny i hi)]
    cases k with
    | zero =>
      show bt ω (s.g 0) l i = true ↔ S.g 0 i ∨ _ ∧ S.g 0 i ∨ _ ∧ S.g 0 i
      rw [h.g 0 i hi]
      constructor
      · exact Or.inl
      · rintro (h1 | ⟨_, h1⟩ | ⟨_, h1⟩) <;> exact h1
    | succ k =>
      show bt ω (Nat.lor (s.g (k + 1)) (Nat.lor (Nat.land _ (s.g k)) (Nat.land _ (s.g (Nat.pred k))))) l i = true ↔ _
      rw [bt_lor, bt_lor, bt_land _ (s.g k), bt_land _ (s.g (Nat.pred k)), Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true,
        Bool.and_eq_true, e1, e2,
        h.g _ i hi, h.g _ i hi, h.g _ i hi]
      rfl
  · have u1 := one (hf.a1 c bc) 0 (by lane)
    have u2 := one (hf.a2 c bc) 0 (by lane)
    have u3 := one (hf.a3 c bc) 0 (by lane)
    have u4 := one (hf.a4 c bc) 0 (by lane)
    have dt : ∀ {b : Bool} {p : Prop}, (b = true ↔ p) → b = decide p := fun {b p} h => by
      rw [Bool.eq_iff_iff, h, decide_eq_true_eq]
    show slot ω (dec ω _ (dec ω _ (dec ω _ (dec ω _ s.s _) _) _) _) l = S.sl - S.inc δ x y c
    have hs := h.sl
    have hi : S.inc δ x y c = (if decide (S.un1 δ x c) then 1 else 0) + (if decide (S.un1 δ y c) then 1 else 0) +
      (if decide (S.un3 δ x y c) then 1 else 0) + if decide (S.un4 δ x y c) then 1 else 0 := by
      simp only [St.inc, decide_eq_true_eq]
    rw [hi] at hc ⊢
    have s1 := slot_dec1 h.wf hl h.s h.sl (dt u1) (by omega)
    have s2 := slot_dec1 (dec_lt _ _) hl s1 (by omega) (dt u2) (by omega)
    have s3 := slot_dec1 (dec_lt _ _) hl s2 (by omega) (dt u3) (by omega)
    have s4 := slot_dec1 (dec_lt _ _) hl s3 (by omega) (dt u4) (by omega)
    rw [s4]; omega
  · have := h.sl
    show S.sl - _ < _
    omega

/-- The packed step in a lane that has no step here. -/
theorem step_idle (h : Rep ω L l s S) (hl : l < L) (ha : bt ω D l (3 * β) = false) (f : Flt) :
    Rep ω L l (step ω (ones ω L) s (decode ω β (ones ω L) D) f) S := by
  have hz : ∀ i, i < ω → bt ω (decode ω β (ones ω L) D).c l i = false := fun i hi => by
    rw [bt_c hl hi, ha, Bool.and_false]
  have hA : ∀ i, i < ω → bt ω (decode ω β (ones ω L) D).a l i = false := fun i hi => by rw [bt_a hl hi, ha]
  generalize decode ω β (ones ω L) D = d at *
  have hnz : ∀ A, bt ω (nz ω (ones ω L) (Nat.land A d.c)) l 0 = false := fun A => by
    rw [bt_nz hl (by lane), decide_eq_false_iff_not, not_not, slot_eq_zero]
    intro j hj; rw [bt_land, hz j hj, Bool.and_false]
  refine ⟨fun i j hi hj => ?_, fun i j hi hj => ?_, fun i hi => ?_, fun k i hi => ?_, lo_lt (by lane) _, ?_, h.sl⟩
  · show bt ω (Nat.lor (s.q i) (Nat.lor (Nat.land (sp ω _ i _) d.y) (Nat.lor (Nat.land (sp ω _ i d.y) d.c)
      (Nat.land (sp ω _ i d.c) d.x)))) l j = true ↔ _
    simp only [bt_lor, bt_land, bt_sp hl hi hj, hz i hi, hz j hj, hA i hi, Bool.and_false, Bool.false_and, Bool.or_false,
      h.q i j hi hj]
  · show bt ω (Nat.lor (s.t j) (Nat.lor (Nat.land (sp ω _ j d.y) _) (Nat.lor (Nat.land (sp ω _ j d.c) d.y)
      (Nat.land (sp ω _ j d.x) d.c)))) l i = true ↔ _
    simp only [bt_lor, bt_land, bt_sp hl hj hi, hz i hi, hz j hj, hA i hi, Bool.and_false, Bool.false_and, Bool.or_false,
      h.t i j hi hj]
  · show bt ω (Nat.lor s.u d.c) l i = true ↔ S.u i
    rw [bt_lor, hz i hi, Bool.or_false, h.u i hi]
  · cases k with
    | zero => exact h.g 0 i hi
    | succ k =>
      show bt ω (Nat.lor (s.g (k + 1)) (Nat.lor (Nat.land (Nat.land d.a _) (s.g k)) (Nat.land (Nat.land d.c _) (s.g (Nat.pred k))))) l i =
        true ↔ _
      rw [bt_lor, bt_lor, bt_land, bt_land, bt_land, bt_land, hA i hi, hz i hi]
      simp only [Bool.false_and, Bool.or_false]
      exact h.g _ i hi
  · show slot ω (dec ω _ (dec ω _ (dec ω _ (dec ω _ s.s _) _) _) _) l = S.sl
    have hs := h.sl
    have s1 := slot_dec1 h.wf hl h.s h.sl (hnz f.a1) (Nat.zero_le _)
    have s2 := slot_dec1 (dec_lt _ _) hl s1 (by simpa using h.sl) (hnz f.a2) (Nat.zero_le _)
    have s3 := slot_dec1 (dec_lt _ _) hl s2 (by simpa using h.sl) (hnz f.a3) (Nat.zero_le _)
    have s4 := slot_dec1 (dec_lt _ _) hl s3 (by simpa using h.sl) (hnz f.a4) (Nat.zero_le _)
    rw [s4]; simp

end CAP.Census
