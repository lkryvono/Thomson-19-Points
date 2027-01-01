module

public import CAP.Census.Glue
public import CAP.Census.FewKernel

/-!
# A census with two further tests at the ends

`CompleteF`: every triangulation with a chosen start, with degrees of at most `Δ`, and where two adjacent vertices have at most two common neighbours, is one of the final paths.
-/

@[expose] public section

namespace CAP.Census

open CAP CAP.Lanes Finset

/-- Degrees of at most `Δ`; two adjacent vertices have at most two common neighbours. -/
structure Few {V : Type} [Fintype V] (Δ : ℕ) (T : Tri V) : Prop where
  deg : ∀ v, T.deg v ≤ Δ
  com : ∀ x y z1 z2 z3, T.adj x y → T.adj x z1 → T.adj x z2 → T.adj x z3 → T.adj y z1 → T.adj y z2 → T.adj y z3 → z1 = z2 ∨ z1 = z3 ∨ z2 = z3
theorem Few.mirror {V : Type} [Fintype V] {Δ : ℕ} {T : Tri V} (c : Few Δ T) : Few Δ T.mirror := ⟨c.deg, c.com⟩

section
variable {ω β L l : ℕ} [inst : Wd ω β] {s : PS} {S : St} {δ Δ N : ℕ} {V : Type} [Fintype V] {T : Tri V} {r : ℕ → V}
  (h : Rep ω L l s S) (hl : l < L) (hN : N ≤ ω) (hR : Real ω T N δ r S) (hF : Few Δ T)
include inst h hl hN hR hF

theorem big_end {dg : ℕ → ℕ} (hg : ∀ i, i < ω → slot ω (dg i) l = S.dg ω i) (hΔ : Δ ≤ 1024) (h0 : bt ω (endBig ω (ones ω L) Δ dg) l 0 = true) : False := by
  have fa := Wd.facts ω β
  have hh := half_ge ω β
  have md : ∀ {a}, a ≤ 1024 → a % half ω = a := fun h => Nat.mod_eq_of_lt (by omega)
  unfold endBig at h0
  rw [bt_orN] at h0
  obtain ⟨i, hi, h1⟩ := h0
  have l1 := dg_le_width (ω := ω) S i
  rw [bt_lt hl (show 0 < ω by lane), decide_eq_true_eq, hg i hi, slot_const (by lane) (small_lt ω β (by omega)) hl, md hΔ, md (by omega)] at h1
  obtain ⟨p, hp, -⟩ := hR
  have := St.dg_le hp.inj (fun i j hij => hp.lt hij) (m := ω) i
  have := hF.deg (p i)
  omega

theorem three_end {W : ℕ} (h0 : bt ω (endThree ω β (ones ω L) W s) l 0 = true) : False := by
  classical
  have hv : ∀ i, i < ω → bt ω (oh ω β (ones ω L) W 0) l i = decide (i = nib ω β W l 0) := fun i hi => bt_oh hl (by lane) hi
  have hw : ∀ i, i < ω → bt ω (oh ω β (ones ω L) W β) l i = decide (i = nib ω β W l β) := fun i hi => bt_oh hl (by lane) hi
  have bv := nib_lt (ω := ω) W l 0
  have bw := nib_lt (ω := ω) W l β
  have fa := Wd.facts ω β
  have hh := half_ge ω β
  have md : ∀ {a}, a ≤ 1024 → a % half ω = a := fun h => Nat.mod_eq_of_lt (by omega)
  have nb : ∀ (X v : ℕ), v < ω → (∀ i, i < ω → bt ω X l i = decide (i = v)) → ∀ j, j < ω → (bt ω (nbs ω (ones ω L) s X) l j = true ↔ S.nbr v j) := fun X v bv hv j hj => by
    unfold nbs
    rw [bt_lor, Bool.or_eq_true, bt_sel_one (b := true) hl hj bv (fun i hi => by rw [hv i hi, Bool.and_true]), Bool.and_true,
      bt_sel_one (b := true) hl hj bv (fun i hi => by rw [hv i hi, Bool.and_true]), Bool.and_true, h.q v j bv hj, h.t j v hj bv]; rfl
  unfold endThree at h0
  have nv := nb _ _ bv hv
  have nw := nb _ _ bw hw
  generalize nbs ω (ones ω L) s (oh ω β (ones ω L) W 0) = X at *
  generalize nbs ω (ones ω L) s (oh ω β (ones ω L) W β) = Y at *
  generalize oh ω β (ones ω L) W β = w1 at *
  generalize nib ω β W l 0 = v at *
  generalize nib ω β W l β = w at *
  rw [bt_land, Bool.and_eq_true, bt_ex hl (show 0 < ω by lane), bt_lt hl (show 0 < ω by lane), decide_eq_true_eq, slot_const (by lane) (small_lt ω β (by norm_num)) hl, slot_cnt _ hl,
    md (by norm_num)] at h0
  obtain ⟨⟨k, hk, h1⟩, h2⟩ := h0
  rw [bt_land, Bool.and_eq_true, hw k hk, decide_eq_true_eq] at h1
  obtain ⟨h1, rfl⟩ := h1
  have vw := (nv k hk).mp h1
  have c1 : ((range ω).filter fun j => bt ω (Nat.land X Y) l j = true).card ≤ ω := (card_filter_le _ _).trans (by rw [card_range])
  rw [md (by omega)] at h2
  obtain ⟨a, b, c, ha, hb, hc, ab, ac, bc⟩ := two_lt_card_iff.mp h2
  obtain ⟨p, hp, -⟩ := hR
  have q : ∀ j, j ∈ (range ω).filter (fun j => bt ω (Nat.land X Y) l j = true) → (S.u j ∧ T.adj (p v) (p j)) ∧ T.adj (p k) (p j) := fun j hj => by
    obtain ⟨h3, h4⟩ := mem_filter.mp hj
    rw [mem_range] at h3
    rw [bt_land, Bool.and_eq_true] at h4
    have g1 := hp.lt ((nv j h3).mp h4.1)
    have g2 := hp.lt ((nw j h3).mp h4.2)
    exact ⟨⟨g1.2.1, g1.2.2⟩, g2.2.2⟩
  obtain ⟨⟨ua, a1⟩, a2⟩ := q a ha
  obtain ⟨⟨ub, b1⟩, b2⟩ := q b hb
  obtain ⟨⟨uc, c1⟩, c2⟩ := q c hc
  rcases hF.com (p v) (p k) (p a) (p b) (p c) (hp.lt vw).2.2 a1 b1 c1 a2 b2 c2 with e | e | e
  · exact ab (hp.inj _ _ ua ub e)
  · exact ac (hp.inj _ _ ua uc e)
  · exact bc (hp.inj _ _ ub uc e)
end

section
variable {ω β : ℕ} [hw : Wd ω β] {V : Type} [Fintype V] {T : Tri V} {N δ Δ L M : ℕ} {ds : List ℕ} {z : RS} {v0 : ℕ → Bool} {fst : Bool} {r : ℕ → V}
  (h : Clean ω β L M N δ ds z (rootSt N δ) v0 fst) (hf : Flagged T N δ r) (hδ : δ = 4 ∨ δ = 5) (hF : Few Δ T) (hΔ : Δ ≤ 1024)
include hw h hf hδ hF hΔ

/-- A path that is followed to its end is one of the final paths. -/
theorem endedF {l : ℕ} (hl : l < L) (hN : δ + 1 < N) (hFo : Follows (rules ω N δ) (rootSt N δ) (Real ω T N δ r) (pathOf ω β ds l) ds.length)
    (hz : bt ω z.k l 0 = false) {W C n K : ℕ} {fs : List ℕ} (hn : n ≤ ω) (hK : ∀ d, nth fs d < 2 ^ (ω * K))
    (he : bt ω (endsF ω β (ones ω L) δ Δ (2 ^ N - 1) W C n ds fs (at' ω β (ones ω L) δ (2 ^ N - 1) ds z ds.length)) l 0 = true) :
    ∃ k, k < K ∧ Ended ω β T N δ ds.length r fs k := by
  have hrep := h.rep_at ds.length le_rfl l hl
  have hR := hFo ds.length le_rfl
  have hg : ∀ i, i < ω → slot ω (nth (lst (dgr ω (ones ω L) (at' ω β (ones ω L) δ (2 ^ N - 1) ds z ds.length).s) ω) i) l =
      ((rules ω N δ).st (rootSt N δ) (pathOf ω β ds l) ds.length).dg ω i := fun i hi => by
    rw [nth_lst, if_pos hi]; exact slot_dgr hrep hl hi
  unfold endsF at he
  rw [bt_lor, bt_lor, Bool.or_eq_true, Bool.or_eq_true] at he
  rcases he with he | he | he
  · exact ended h hf hδ hl hN hFo hz hn hK he
  · exact (big_end hrep hl h.hN hR hF hg hΔ he).elim
  · exact (three_end hrep hl h.hN hR hF he).elim
end

def PartF (ω β N δ Δ m : ℕ) (a : List ℕ) (b : Option (List ℕ)) (fs : List ℕ) (K : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (T : Tri V) (r : ℕ → V), Flagged T N δ r → Few Δ T → Reach (rules ω N δ) (rootSt N δ) (Real ω T N δ r) m (pathOf ω β a 0) →
    (∃ k, k < K ∧ Ended ω β T N δ m r fs k) ∨ ∃ b', b = some b' ∧ Reach (rules ω N δ) (rootSt N δ) (Real ω T N δ r) m (pathOf ω β b' 0)

/-- **The test of a part is sound.** -/
theorem partF_sound {ω β N δ Δ m L n off K : ℕ} [hw : Wd ω β] {first last : Bool} {q0 t0 ds : List ℕ} {W C : ℕ} {fs0 a b : List ℕ}
    (h : partAllF ω β N δ Δ L n off K first last q0 t0 ds W C fs0 a b = true) (hδ : δ = 4 ∨ δ = 5) (hN : N ≤ ω) (hN' : δ + 1 < N) (hn : n ≤ ω) (hΔ : Δ ≤ 1024)
    (hL : 0 < L) (hq : q0 = rootQ δ) (ht : t0 = rootT δ) (hm : a.length = m) :
    PartF ω β N δ Δ m a (if last then none else some b) (shift ω off fs0) K ∧
      (first = true → ∀ (V : Type) [Fintype V] (T : Tri V) (r : ℕ → V), Flagged T N δ r →
        Reach (rules ω N δ) (rootSt N δ) (Real ω T N δ r) m (pathOf ω β a 0)) := by
  unfold partAllF at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have ea := eqL_eq _ _ h1
  have hK := fits_lt _ h3
  unfold partF chunkF at h4
  dsimp only at h4
  generalize shift ω off fs0 = fs at *
  have hlen : ds.length = m := by rw [← lane_length 0 ds, ea, hm]
  generalize hL1 : (Bool.rec (Nat.add L 1) L last : ℕ) = L1 at *
  have hLL : L ≤ L1 ∧ (last = true → L1 = L) ∧ (last = false → L1 = L + 1) := by
    cases last
    · have : L + 1 = L1 := hL1
      exact ⟨by omega, fun h => Bool.noConfusion h, fun _ => this.symm⟩
    · have : L = L1 := hL1
      exact ⟨by omega, fun _ => this.symm, fun h => Bool.noConfusion h⟩
  have hs : Nat.sub (Nat.shiftLeft 1 N) 1 = 2 ^ N - 1 := by
    show 1 <<< N - 1 = _
    rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hs0 : Nat.sub (Nat.mul (Nat.sub 6 δ) N) 12 = (6 - δ) * N - 12 := rfl
  rw [hs, hs0, run_eq] at h4
  generalize hz : (⟨root ω (ones ω L1) δ ((6 - δ) * N - 12) q0 t0, (Bool.rec 0 (Nat.shiftLeft (full ω) (Nat.mul ω (Nat.sub L 1))) last : ℕ),
    (Bool.rec 0 (full ω) first : ℕ), 0, 0, 0⟩ : RS) = z at *
  have h5 := Nat.or_eq_zero_iff.mp (Nat.eq_of_beq_eq_true h4)
  have e1 : ∀ l j, bt ω (at' ω β (ones ω L1) δ (2 ^ N - 1) ds z ds.length).e1 l j = false := fun l j => by
    rw [h5.1, bt_zero]
  have e2 : ∀ l, l < L → ∀ j, j < ω → bt ω (at' ω β (ones ω L1) δ (2 ^ N - 1) ds z ds.length).e2 l j = false ∧
      bt ω (endsF ω β (ones ω L1) δ Δ (2 ^ N - 1) W C n ds fs (at' ω β (ones ω L1) δ (2 ^ N - 1) ds z ds.length)) l j = true := by
    intro l hl j hj
    have h6 : bt ω (Nat.land (Nat.mul (full ω) (ones ω L)) (Nat.lor (at' ω β (ones ω L1) δ (2 ^ N - 1) ds z ds.length).e2
        (no ω (ones ω L1) (endsF ω β (ones ω L1) δ Δ (2 ^ N - 1) W C n ds fs (at' ω β (ones ω L1) δ (2 ^ N - 1) ds z ds.length))))) l j = false := by
      rw [show Nat.land (Nat.mul (full ω) (ones ω L)) _ = 0 from h5.2, bt_zero]
    rw [bt_land, bt_con hl (full_lt ω) hj, full_test hj, Bool.true_and, bt_lor, bt_no (by omega) hj, Bool.or_eq_false_iff,
      Bool.not_eq_false'] at h6
    exact h6
  have cl : Clean ω β L1 L N δ ds z (rootSt N δ) (fun l => last && decide (l + 1 = L)) first := by
    refine ⟨hN, hLL.1, fun l hl => ?_, fun l hl j hj => ?_, fun l hl => ?_, fun l hl hv => ?_, fun l hl j hj => ?_, fun j hj => ?_,
      fun l _ j _ => e1 l j, fun l hl j hj => (e2 l hl j hj).1⟩
    · rw [← hz]; exact root_rep hδ hN hl hq ht
    · rw [← hz]
      cases last
      · exact bt_zero l j
      · show bt ω (Nat.shiftLeft (full ω) (ω * (L - 1))) l j = _
        have hl2 : l < L := by have := hLL.2.1 rfl; omega
        rw [← bt_slot hj, slot_shl]
        by_cases h6 : l + 1 = L
        · rw [if_pos (by omega), show l - (L - 1) = 0 by omega, slot_zero_of_lt ω _ (full_lt ω), full_test hj]; simp [h6]
        · rw [if_neg (by omega), Nat.zero_testBit]; simp [h6]
    · cases last
      · rfl
      · have := hLL.2.1 rfl
        simp; omega
    · cases last
      · have := hLL.2.2 rfl; omega
      · have := hLL.2.1 rfl
        simp at hv; omega
    · rw [← hz]
      cases first
      · exact bt_zero _ j
      · show bt ω (full ω) (l + 1) j = false
        rw [← bt_slot hj, slot_eq, Nat.div_eq_of_lt, Nat.zero_mod, Nat.zero_testBit]
        calc full ω < 2 ^ ω := full_lt ω
          _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right ω (Nat.succ_pos l))
    · rw [← hz]
      cases first
      · exact bt_zero _ j
      · show bt ω (full ω) 0 j = true
        rw [← bt_slot hj, slot_zero_of_lt ω _ (full_lt ω), full_test hj]
  have hk0 : ∀ l, bt ω z.k l 0 = false := fun l => by rw [← hz]; exact bt_zero l 0
  have p0 : pathOf ω β a 0 = pathOf ω β ds 0 := by rw [← ea, path_lane]
  refine ⟨fun V _ T r hf hF hR => ?_, fun hfst V _ T r hf => ?_⟩
  · rw [p0, ← hlen] at hR
    rw [← hlen]
    have done : ∀ l, l < L → Follows (rules ω N δ) (rootSt N δ) (Real ω T N δ r) (pathOf ω β ds l) ds.length →
        ∃ k, k < K ∧ Ended ω β T N δ ds.length r fs k := fun l hl hF' =>
      endedF cl hf hδ hF hΔ (by omega) hN' hF' (hk0 l) hn hK (e2 l hl 0 (by lane)).2
    have key : ∀ l, l ≤ L → l < L1 → (∃ k, k < K ∧ Ended ω β T N δ ds.length r fs k) ∨
        Reach (rules ω N δ) (rootSt N δ) (Real ω T N δ r) ds.length (pathOf ω β ds l) := by
      intro l
      induction l with
      | zero => intro _ _; exact Or.inr hR
      | succ l ih =>
        intro h6 h7
        rcases ih (by omega) (by omega) with h8 | h8
        · exact Or.inl h8
        · rcases h8.next (cl.next (l := l) (by omega) h7 fun d _ i hi => u_lt hδ ds l d i hi) (steps cl hf hδ h7) with h9 | h9
          · exact Or.inl (done l (by omega) h9)
          · exact Or.inr h9
    cases hl : last
    · have h6 := hLL.2.2 hl
      rcases key L le_rfl (by omega) with h7 | h7
      · exact Or.inl h7
      · refine Or.inr ⟨b, by simp, ?_⟩
        rw [hl] at h2
        have eb := eqL_eq _ _ (by simpa using h2)
        rw [← eb, path_lane]; exact h7
    · have h6 := hLL.2.1 hl
      rcases key (L - 1) (by omega) (by omega) with h7 | h7
      · exact Or.inl h7
      · refine Or.inl (done (L - 1) (by omega) (h7.last fun d hd ha i hi hadm => ?_))
        have hv : Clean.V ω β L1 N δ ds z (L - 1) d = true := by
          have : ∀ d, Clean.V ω β L1 N δ ds z (L - 1) d = true := by
            intro d
            induction d with
            | zero => rw [cl.V_zero (by omega), hl]; simp; omega
            | succ d ih => exact cl.V_mono (by omega) d ih
          exact this d
        exact (cl.pair (l := L - 1) (by omega) hd).high ha hv i hi (cl.adm_lt hadm (u_lt hδ ds (L - 1) d)) hadm
  · rw [p0, ← hlen]
    refine Reach.first (steps cl hf hδ (by omega)) ⟨r, root_holds hδ hf, fun i hi => ⟨hi, rfl⟩⟩ fun d hd ha i hi hadm => ?_
    exact (cl.lane (l := 0) (by omega) hd).low ha hfst i hi hadm

/-! ### All parts together -/
def StepF (ω β N δ Δ m : ℕ) (G : List (List ℕ × ℕ)) (a : List ℕ) (b : Option (List ℕ)) : Prop :=
  ∀ (V : Type) [Fintype V] (T : Tri V) (r : ℕ → V), Flagged T N δ r → Few Δ T → Reach (rules ω N δ) (rootSt N δ) (Real ω T N δ r) m (pathOf ω β a 0) →
    Listed ω β T N δ m r G ∨ ∃ b', b = some b' ∧ Reach (rules ω N δ) (rootSt N δ) (Real ω T N δ r) m (pathOf ω β b' 0)

/-- The result of a census. -/
def CompleteF (ω β N δ Δ m : ℕ) (G : List (List ℕ × ℕ)) : Prop :=
  ∀ (V : Type) [Fintype V] (T : Tri V) (r : ℕ → V), Flagged T N δ r → Few Δ T → Listed ω β T N δ m r G

theorem StepF.trans {ω β N δ Δ m : ℕ} {G : List (List ℕ × ℕ)} {a b : List ℕ} {c : Option (List ℕ)} (h : StepF ω β N δ Δ m G a (some b)) (h' : StepF ω β N δ Δ m G b c) :
    StepF ω β N δ Δ m G a c := by
  intro V _ T r hf hF hr
  rcases h V T r hf hF hr with h1 | ⟨b', e, h1⟩
  · exact Or.inl h1
  · cases e; exact h' V T r hf hF h1

theorem PartF.step {ω β N δ Δ m off K : ℕ} [Wd ω β] {G : List (List ℕ × ℕ)} {a : List ℕ} {b : Option (List ℕ)} {F : List ℕ} {n : ℕ} (hG : (F, n) ∈ G)
    (hn : off + K ≤ n) (h : PartF ω β N δ Δ m a b (shift ω off F) K) : StepF ω β N δ Δ m G a b := by
  intro V _ T r hf hF hr
  rcases h V T r hf hF hr with ⟨k, hk, h1⟩ | h1
  · exact Or.inl ⟨(F, n), hG, k + off, by show k + off < n; omega, ended_shift h1⟩
  · exact Or.inr h1

theorem StepF.complete {ω β N δ Δ m : ℕ} {G : List (List ℕ × ℕ)} {a : List ℕ} (h : StepF ω β N δ Δ m G a none)
    (h0 : ∀ (V : Type) [Fintype V] (T : Tri V) (r : ℕ → V), Flagged T N δ r → Reach (rules ω N δ) (rootSt N δ) (Real ω T N δ r) m (pathOf ω β a 0)) :
    CompleteF ω β N δ Δ m G := by
  intro V _ T r hf hF
  rcases h V T r hf hF (h0 V T r hf) with h1 | ⟨b', e, _⟩
  · exact h1
  · cases e

end CAP.Census
