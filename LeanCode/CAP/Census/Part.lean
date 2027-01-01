module

public import CAP.Census.Ends

/-!
# The census: a part of the list of the paths

`Part ω β N δ m a b fs K` is the statement of one part. If a triangulation reaches the path `a`, the first path of the part, then
it follows one of the `K` final paths `fs` of the part to its end, or it reaches the path `b`, the first path of the next
part. `part_sound` derives this from the test `part`.
-/

@[expose] public section

namespace CAP.Census

open CAP CAP.Lanes

/-- The triangulation follows the path in the lane `k` of `fs`, at whose end all labels are used and shut. -/
def Ended (ω β : ℕ) {V : Type} [Fintype V] (T : Tri V) (N δ m : ℕ) (r : ℕ → V) (fs : List ℕ) (k : ℕ) : Prop :=
  Real ω T N δ r ((rules ω N δ).st (rootSt N δ) (pathOf ω β fs k) m) ∧
    ∀ i, i < N → ((rules ω N δ).st (rootSt N δ) (pathOf ω β fs k) m).u i ∧ ((rules ω N δ).st (rootSt N δ) (pathOf ω β fs k) m).shut ω i

def Part (ω β N δ m : ℕ) (a : List ℕ) (b : Option (List ℕ)) (fs : List ℕ) (K : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (T : Tri V) (r : ℕ → V), Flagged T N δ r → Reach (rules ω N δ) (rootSt N δ) (Real ω T N δ r) m (pathOf ω β a 0) →
    (∃ k, k < K ∧ Ended ω β T N δ m r fs k) ∨ ∃ b', b = some b' ∧ Reach (rules ω N δ) (rootSt N δ) (Real ω T N δ r) m (pathOf ω β b' 0)

theorem nth_lane {ω : ℕ} (l : ℕ) (ds : List ℕ) (d : ℕ) : nth (lane ω l ds) d = slot ω (nth ds d) l := by
  induction ds generalizing d with
  | nil => exact (slot_zero ω l).symm
  | cons D ds ih =>
    cases d with
    | zero => rfl
    | succ d => exact ih d

theorem bt_slot_zero {ω X l j : ℕ} (hj : j < ω) : bt ω (slot ω X l) 0 j = bt ω X l j := by
  rw [← bt_slot hj, slot_zero_of_lt ω _ (slot_lt ω X l), bt_slot hj]

theorem path_congr {ω β : ℕ} [hw : Wd ω β] {ds es : List ℕ} {a b : ℕ} (h : ∀ d, slot ω (nth ds d) a = slot ω (nth es d) b) : pathOf ω β ds a = pathOf ω β es b := by
  have key : ∀ d j, j < ω → bt ω (nth ds d) a j = bt ω (nth es d) b j := fun d j hj => by rw [← bt_slot hj, ← bt_slot hj, h d]
  unfold pathOf
  congr 1
  · funext d; rw [key d (3 * β) (by lane)]
  · funext d
    rw [nib_congr (b := b) (Y := nth es d) fun j _ hj => key d j (by lane),
      nib_congr (k := β) (b := b) (Y := nth es d) fun j _ hj => key d j (by lane)]
  · funext d; exact nib_congr fun j _ hj => key d j (by lane)

theorem path_lane {ω β : ℕ} [hw : Wd ω β] (ds : List ℕ) (l : ℕ) : pathOf ω β (lane ω l ds) 0 = pathOf ω β ds l :=
  path_congr fun d => by rw [nth_lane]; exact slot_zero_of_lt ω _ (slot_lt ω _ l)

theorem st_idle_all {σ φ : Type} {R : Rules σ φ} {root : σ} {a : Path φ} : ∀ d, (∀ e, e < d → ¬ a.act e) → R.st root a d = root := by
  intro d
  induction d with
  | zero => intro _; rfl
  | succ d ih => intro h; rw [Rules.st_idle (h d (Nat.lt_succ_self d)), ih fun e he => h e (by omega)]

section

variable {ω β : ℕ} [hw : Wd ω β] {V : Type} [Fintype V] {T : Tri V} {N δ L M : ℕ} {ds : List ℕ} {z : RS} {v0 : ℕ → Bool} {fst : Bool} {r : ℕ → V}
  (h : Clean ω β L M N δ ds z (rootSt N δ) v0 fst) (hf : Flagged T N δ r) (hδ : δ = 4 ∨ δ = 5)

include hw h hf hδ

theorem step_real {l : ℕ} (hl : l < L) {d : ℕ} (hd : d < ds.length)
    (ha : (bt ω (nth ds d) l (3 * β) || bt ω (nth ds d) l (3 * β + 1)) = true)
    (hR : Real ω T N δ r ((rules ω N δ).st (rootSt N δ) (pathOf ω β ds l) d)) :
    ∃ i, (rules ω N δ).adm ((rules ω N δ).st (rootSt N δ) (pathOf ω β ds l) d) ((pathOf ω β ds l).foc d) i ∧
      Real ω T N δ r ((rules ω N δ).upd ((rules ω N δ).st (rootSt N δ) (pathOf ω β ds l) d) ((pathOf ω β ds l).foc d) i) := by
  obtain ⟨p, hp, h0⟩ := hR
  obtain ⟨h1, h2⟩ := (h.lane hl hd).foc ha
  obtain ⟨c, c1, p', c2, c3⟩ := hp.step hf.card hf.deg (by omega) hf.sum h.hN h1 h2
  exact ⟨c, c1, p', c3, fun i hi => ⟨Or.inl (h0 i hi).1, by rw [c2 i (h0 i hi).1, (h0 i hi).2]⟩⟩

theorem steps {l : ℕ} (hl : l < L) : Steps (rules ω N δ) (rootSt N δ) (Real ω T N δ r) ds.length (pathOf ω β ds l) := by
  intro d hd ha hR
  exact step_real h hf hδ hl hd (by rw [show bt ω (nth ds d) l (3 * β) = true from ha]; rfl) hR

theorem not_stuck {l : ℕ} (hl : l < L) (hF : Follows (rules ω N δ) (rootSt N δ) (Real ω T N δ r) (pathOf ω β ds l) ds.length) (hz : bt ω z.k l 0 = false) :
    bt ω (at' ω β (ones ω L) δ (2 ^ N - 1) ds z ds.length).k l 0 = false := by
  have key : ∀ d, d ≤ ds.length → bt ω (at' ω β (ones ω L) δ (2 ^ N - 1) ds z d).k l 0 = false := by
    intro d
    induction d with
    | zero => intro _; exact hz
    | succ d ih =>
      intro hd
      show bt ω (Nat.lor _ (sp ω (ones ω L) (3 * β + 1) (nth ds d))) l 0 = false
      rw [bt_lor, ih (by omega), Bool.false_or, bt_sp hl (by lane) (by lane)]
      by_contra hs
      rw [Bool.not_eq_false] at hs
      obtain ⟨i, h1, _⟩ := step_real h hf hδ hl hd (by rw [hs, Bool.or_true]) (hF d (by omega))
      have hi : i < ω := by
        rcases h1.1 with ⟨h2, _⟩ | ⟨_, _, h2⟩
        · obtain ⟨p, hp, _⟩ := hF d (by omega)
          exact (hp.bd i h2).trans_le h.hN
        · exact h2.trans_le h.hN
      exact (h.lane hl hd).stuck hs i hi h1
  exact key _ le_rfl

/-- A path that is followed to its end is one of the final paths. -/
theorem ended {l : ℕ} (hl : l < L) (hN : δ + 1 < N) (hF : Follows (rules ω N δ) (rootSt N δ) (Real ω T N δ r) (pathOf ω β ds l) ds.length)
    (hz : bt ω z.k l 0 = false) {W C n K : ℕ} {fs : List ℕ} (hn : n ≤ ω) (hK : ∀ d, nth fs d < 2 ^ (ω * K))
    (he : bt ω (ends ω β (ones ω L) δ (2 ^ N - 1) W C n ds fs (at' ω β (ones ω L) δ (2 ^ N - 1) ds z ds.length)) l 0 = true) :
    ∃ k, k < K ∧ Ended ω β T N δ ds.length r fs k := by
  have hrep := h.rep_at ds.length le_rfl l hl
  have hR := hF ds.length le_rfl
  have hk := not_stuck h hf hδ hl hF hz
  have hg : ∀ i, i < ω → slot ω (nth (lst (dgr ω (ones ω L) (at' ω β (ones ω L) δ (2 ^ N - 1) ds z ds.length).s) ω) i) l =
      ((rules ω N δ).st (rootSt N δ) (pathOf ω β ds l) ds.length).dg ω i := fun i hi => by
    rw [nth_lst, if_pos hi]; exact slot_dgr hrep hl hi
  unfold ends at he
  simp only [bt_lor, Bool.or_eq_true] at he
  rcases he with ((he | he) | he | he) | he | he
  · rw [hk] at he; cases he
  · exact (small_end hrep hl h.hN hf hR he).elim
  · exact (early_end hrep hl h.hN hf hR he).elim
  · obtain ⟨h1, h2⟩ := final_end hrep hl h.hN hf hR he
    have h3 := differ_zero C n hl ds fs h2
    -- the path of the lane is a path without steps, or a final path
    have idle : ∀ a : Path (ℕ × ℕ), (rules ω N δ).st (rootSt N δ) a ds.length = (rules ω N δ).st (rootSt N δ) (pathOf ω β ds l) ds.length →
        (∀ d, d < ds.length → ¬ a.act d) → False := fun a e hi => by
      have := (h1 (δ + 1) hN).1
      rw [← e, st_idle_all _ hi] at this
      exact absurd (show δ + 1 ≤ δ from this) (by omega)
    rcases slot_net C n l hl hn with ⟨k, hk⟩ | h0
    · have hst : ∀ d, d ≤ ds.length → (rules ω N δ).st (rootSt N δ) (pathOf ω β fs k) d = (rules ω N δ).st (rootSt N δ) (pathOf ω β ds l) d := by
        intro d
        induction d with
        | zero => intro _; rfl
        | succ d ih =>
          intro hd
          have e : slot ω (nth fs d) k = slot ω (nth ds d) l := by rw [h3 d hd, hk]
          have b : ∀ j, j < ω → bt ω (nth fs d) k j = bt ω (nth ds d) l j := fun j hj => by rw [← bt_slot hj, ← bt_slot hj, e]
          have e1 : (pathOf ω β fs k).act d ↔ (pathOf ω β ds l).act d := by
            show bt ω _ k (3 * β) = true ↔ bt ω _ l (3 * β) = true; rw [b (3 * β) (by lane)]
          have e2 : (pathOf ω β fs k).foc d = (pathOf ω β ds l).foc d := by
            show (_, _) = (_, _)
            rw [nib_congr (b := l) (Y := nth ds d) fun j _ hj => b j (by lane),
              nib_congr (k := β) (b := l) (Y := nth ds d) fun j _ hj => b j (by lane)]
          have e3 : (pathOf ω β fs k).cho d = (pathOf ω β ds l).cho d := nib_congr fun j _ hj => b j (by lane)
          by_cases ha : (pathOf ω β ds l).act d
          · rw [Rules.st_act ha, Rules.st_act (e1.mpr ha), ih (by omega), e2, e3]
          · rw [Rules.st_idle ha, Rules.st_idle fun h' => ha (e1.mp h'), ih (by omega)]
      have e := hst ds.length le_rfl
      by_cases hkK : k < K
      · exact ⟨k, hkK, by rw [e]; exact hR, by rw [e]; exact h1⟩
      · refine (idle _ e fun d _ ha => ?_).elim
        have h0 : slot ω (nth fs d) k = 0 := by
          rw [slot_eq, Nat.div_eq_of_lt ((hK d).trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left ω (not_lt.mp hkK)))),
            Nat.zero_mod]
        have := slot_eq_zero.mp h0 (3 * β) (by lane)
        rw [show bt ω (nth fs d) k (3 * β) = true from ha] at this; cases this
    · refine (idle _ rfl fun d hd ha => ?_).elim
      have := slot_eq_zero.mp ((h3 d hd).trans (h0 _)) (3 * β) (by lane)
      rw [show bt ω (nth ds d) l (3 * β) = true from ha] at this; cases this
  · exact (pair_end hrep hl h.hN hf hR hg hδ he).elim
  · exact (turn_end hrep hl h.hN hf hR hg hδ he).elim

end

theorem eqL_eq : ∀ (a b : List ℕ), eqL a b = true → a = b := by
  intro a
  induction a with
  | nil => intro b h; cases b with
    | nil => rfl
    | cons y b => exact Bool.noConfusion h
  | cons x a ih => intro b h; cases b with
    | nil => exact Bool.noConfusion h
    | cons y b =>
      have h' : (Nat.beq x y && eqL a b) = true := h
      rw [Bool.and_eq_true] at h'
      rw [Nat.eq_of_beq_eq_true h'.1, ih b h'.2]

theorem lane_length {ω : ℕ} (l : ℕ) (ds : List ℕ) : (lane ω l ds).length = ds.length := by
  induction ds with
  | nil => rfl
  | cons D ds ih => exact congrArg (· + 1) ih

theorem fits_lt {ω K : ℕ} : ∀ (fs : List ℕ), fits ω K fs = true → ∀ d, nth fs d < 2 ^ (ω * K) := by
  intro fs h
  have h0 : (List.rec 0 (fun F _ s => Nat.lor (Nat.shiftRight F (Nat.mul ω K)) s) fs : ℕ) = 0 := Nat.eq_of_beq_eq_true h
  clear h
  induction fs with
  | nil => intro d; exact Nat.two_pow_pos _
  | cons F fs ih =>
    have h1 := Nat.or_eq_zero_iff.mp h0
    intro d
    cases d with
    | zero => exact lt_of_shiftRight_eq_zero h1.1
    | succ d => exact ih h1.2 d

theorem u_lt {ω β N δ : ℕ} [hw : Wd ω β] (hδ : δ = 4 ∨ δ = 5) (ds : List ℕ) (l : ℕ) :
    ∀ d i, ((rules ω N δ).st (rootSt N δ) (pathOf ω β ds l) d).u i → i < ω := by
  intro d
  induction d with
  | zero => intro i (hi : i ≤ δ); lane
  | succ d ih =>
    intro i hi
    by_cases ha : (pathOf ω β ds l).act d
    · rw [Rules.st_act ha] at hi
      rcases hi with hi | hi
      · exact ih i hi
      · rw [hi]; exact nib_lt _ l (2 * β)
    · rw [Rules.st_idle ha] at hi
      exact ih i hi

/-- **The test of a part is sound.** -/
theorem part_sound {ω β N δ m L n off K : ℕ} [hw : Wd ω β] {first last : Bool} {q0 t0 ds : List ℕ} {W C : ℕ} {fs0 a b : List ℕ}
    (h : partAll ω β N δ L n off K first last q0 t0 ds W C fs0 a b = true) (hδ : δ = 4 ∨ δ = 5) (hN : N ≤ ω) (hN' : δ + 1 < N) (hn : n ≤ ω)
    (hL : 0 < L) (hq : q0 = rootQ δ) (ht : t0 = rootT δ) (hm : a.length = m) :
    Part ω β N δ m a (if last then none else some b) (shift ω off fs0) K ∧
      (first = true → ∀ (V : Type) [Fintype V] (T : Tri V) (r : ℕ → V), Flagged T N δ r →
        Reach (rules ω N δ) (rootSt N δ) (Real ω T N δ r) m (pathOf ω β a 0)) := by
  unfold partAll at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have ea := eqL_eq _ _ h1
  have hK := fits_lt _ h3
  unfold part chunk at h4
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
      bt ω (ends ω β (ones ω L1) δ (2 ^ N - 1) W C n ds fs (at' ω β (ones ω L1) δ (2 ^ N - 1) ds z ds.length)) l j = true := by
    intro l hl j hj
    have h6 : bt ω (Nat.land (Nat.mul (full ω) (ones ω L)) (Nat.lor (at' ω β (ones ω L1) δ (2 ^ N - 1) ds z ds.length).e2
        (no ω (ones ω L1) (ends ω β (ones ω L1) δ (2 ^ N - 1) W C n ds fs (at' ω β (ones ω L1) δ (2 ^ N - 1) ds z ds.length))))) l j = false := by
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
  refine ⟨fun V _ T r hf hR => ?_, fun hfst V _ T r hf => ?_⟩
  · rw [p0, ← hlen] at hR
    rw [← hlen]
    have done : ∀ l, l < L → Follows (rules ω N δ) (rootSt N δ) (Real ω T N δ r) (pathOf ω β ds l) ds.length →
        ∃ k, k < K ∧ Ended ω β T N δ ds.length r fs k := fun l hl hF =>
      ended cl hf hδ (by omega) hN' hF (hk0 l) hn hK (e2 l hl 0 (by lane)).2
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

theorem nth_shift {ω : ℕ} (off : ℕ) (fs : List ℕ) (d : ℕ) : nth (shift ω off fs) d = Nat.shiftRight (nth fs d) (ω * off) := by
  induction fs generalizing d with
  | nil => exact (Nat.zero_shiftRight _).symm
  | cons F fs ih =>
    cases d with
    | zero => rfl
    | succ d => exact ih d

/-- The final paths of a part are among those of a longer list. -/
theorem ended_shift {ω β : ℕ} [hw : Wd ω β] {V : Type} [Fintype V] {T : Tri V} {N δ m : ℕ} {r : ℕ → V} {fs : List ℕ} {off k : ℕ} (h : Ended ω β T N δ m r (shift ω off fs) k) :
    Ended ω β T N δ m r fs (k + off) := by
  have e : pathOf ω β (shift ω off fs) k = pathOf ω β fs (k + off) := path_congr fun d => by rw [nth_shift]; exact slot_shr ω _ off k
  unfold Ended at h ⊢
  rwa [e] at h

end CAP.Census
