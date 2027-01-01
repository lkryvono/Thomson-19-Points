module

public import CAP.Census.Chain

/-!
# The census: the paths of a part are consecutive

If the errors of the run are zero, then the paths in the lanes `l` and `l + 1` pass the tests `Next`, and every state of a path
with a step has a realized admissible choice.
-/

@[expose] public section

namespace CAP.Census

open CAP CAP.Lanes

variable {ω β L : ℕ} [hw : Wd ω β] {δ N : ℕ} {ds : List ℕ} {r : RS} {S0 : St} {v0 : ℕ → Bool} {fst : Bool} {M : ℕ}

/-- What a part assumes and what its test gives. -/
structure Clean (ω β L M N δ : ℕ) (ds : List ℕ) (r : RS) (S0 : St) (v0 : ℕ → Bool) (fst : Bool) : Prop where
  hN : N ≤ ω
  hM : M ≤ L
  rep : ∀ l, l < L → Rep ω L l r.s S0
  v : ∀ l, l < L → ∀ j, j < ω → bt ω r.v l j = v0 l
  vL : ∀ l, l + 1 < L → v0 l = false
  vM : ∀ l, l < M → v0 l = false → l + 1 < L
  w : ∀ l, l + 1 < L → ∀ j, j < ω → bt ω r.w (l + 1) j = false
  w0 : ∀ j, j < ω → bt ω r.w 0 j = fst
  e1 : ∀ l, l < L → ∀ j, j < ω → bt ω (at' ω β (ones ω L) δ (2 ^ N - 1) ds r ds.length).e1 l j = false
  e2 : ∀ l, l < M → ∀ j, j < ω → bt ω (at' ω β (ones ω L) δ (2 ^ N - 1) ds r ds.length).e2 l j = false

namespace Clean

variable (h : Clean ω β L M N δ ds r S0 v0 fst)

/-- The flag that the lanes `l` and `l + 1` differ before the depth `d`. -/
noncomputable def V (ω β L N δ : ℕ) (ds : List ℕ) (r : RS) (l d : ℕ) : Bool := bt ω (at' ω β (ones ω L) δ (2 ^ N - 1) ds r d).v l 0

include hw h

theorem e1_at : ∀ k d, d + k = ds.length → ∀ l, l < L → ∀ j, j < ω → bt ω (at' ω β (ones ω L) δ (2 ^ N - 1) ds r d).e1 l j = false := by
  intro k
  induction k with
  | zero => intro d hd l hl j hj; rw [show d = ds.length by omega]; exact h.e1 l hl j hj
  | succ k ih =>
    intro d hd l hl j hj
    have := ih (d + 1) (by omega) l hl j hj
    change bt ω (Nat.lor _ _) l j = false at this
    rw [bt_lor, Bool.or_eq_false_iff] at this
    exact this.1

theorem e2_at : ∀ k d, d + k = ds.length → ∀ l, l < M → ∀ j, j < ω → bt ω (at' ω β (ones ω L) δ (2 ^ N - 1) ds r d).e2 l j = false := by
  intro k
  induction k with
  | zero => intro d hd l hl j hj; rw [show d = ds.length by omega]; exact h.e2 l hl j hj
  | succ k ih =>
    intro d hd l hl j hj
    have := ih (d + 1) (by omega) l hl j hj
    change bt ω (Nat.lor _ _) l j = false at this
    rw [bt_lor, Bool.or_eq_false_iff] at this
    exact this.1

omit h in
theorem v_succ {l : ℕ} (hl : l < L) (d : ℕ) (hv : ∀ j, j < ω → bt ω (at' ω β (ones ω L) δ (2 ^ N - 1) ds r d).v l j = V ω β L N δ ds r l d)
    {j : ℕ} (hj : j < ω) : bt ω (at' ω β (ones ω L) δ (2 ^ N - 1) ds r (d + 1)).v l j =
      (V ω β L N δ ds r l d || (decide (slot ω (nth ds d) l ≠ slot ω (nth ds d) (l + 1)) && !V ω β L N δ ds r l d)) := by
  show bt ω (Nat.lor _ (Nat.land (nz ω _ (Nat.xor (nth ds d) (Nat.shiftRight (nth ds d) ω))) (no ω _ _))) l j = _
  rw [bt_lor, hv j hj, bt_now hl hv hj]

theorem uniform {l : ℕ} (hl : l < L) : ∀ d j, j < ω → bt ω (at' ω β (ones ω L) δ (2 ^ N - 1) ds r d).v l j = V ω β L N δ ds r l d := by
  intro d
  induction d with
  | zero => intro j hj; exact (h.v l hl j hj).trans (h.v l hl 0 (by lane)).symm
  | succ d ih => intro j hj; exact (Clean.v_succ hl d ih hj).trans (Clean.v_succ hl d ih (by lane)).symm

theorem V_zero {l : ℕ} (hl : l < L) : V ω β L N δ ds r l 0 = v0 l := h.v l hl 0 (by lane)

theorem V_succ {l : ℕ} (hl : l < L) (d : ℕ) : V ω β L N δ ds r l (d + 1) =
    (V ω β L N δ ds r l d || (decide (slot ω (nth ds d) l ≠ slot ω (nth ds d) (l + 1)) && !V ω β L N δ ds r l d)) :=
  Clean.v_succ hl d (h.uniform hl d) (by lane)

theorem V_mono {l : ℕ} (hl : l < L) (d : ℕ) (hv : V ω β L N δ ds r l d = true) : V ω β L N δ ds r l (d + 1) = true := by
  rw [h.V_succ hl, hv]; rfl

theorem V_false {l : ℕ} (hl : l < L) : ∀ d, V ω β L N δ ds r l d = false → v0 l = false := by
  intro d
  induction d with
  | zero => intro hv; rwa [h.V_zero hl] at hv
  | succ d ih =>
    intro hv
    refine ih (Bool.eq_false_iff.mpr fun h1 => ?_)
    rw [h.V_mono hl d h1] at hv; cases hv

theorem w_at : ∀ d, (∀ l, l + 1 < L → ∀ j, j < ω → bt ω (at' ω β (ones ω L) δ (2 ^ N - 1) ds r d).w (l + 1) j = V ω β L N δ ds r l d) ∧
    ∀ j, j < ω → bt ω (at' ω β (ones ω L) δ (2 ^ N - 1) ds r d).w 0 j = fst := by
  intro d
  induction d with
  | zero =>
    refine ⟨fun l hl j hj => ?_, h.w0⟩
    rw [h.V_zero (by omega), h.vL l hl]; exact h.w l hl j hj
  | succ d ih =>
    refine ⟨fun l hl j hj => ?_, fun j hj => ?_⟩
    · show bt ω (Nat.lor _ (Nat.shiftLeft (Nat.land (nz ω _ (Nat.xor (nth ds d) (Nat.shiftRight (nth ds d) ω))) (no ω _ _)) ω)) (l + 1) j = _
      rw [bt_lor, bt_shl_succ, bt_now (by omega) (h.uniform (by omega) d) hj, ih.1 l hl j hj, h.V_succ (by omega)]
    · show bt ω (Nat.lor _ (Nat.shiftLeft _ ω)) 0 j = _
      rw [bt_lor, bt_shl_zero _ hj, Bool.or_false, ih.2 j hj]

/-- The flag that the lane differs from the lane before it. -/
noncomputable def W (ω β L N δ : ℕ) (ds : List ℕ) (r : RS) (fst : Bool) (l d : ℕ) : Bool :=
  match l with
  | 0 => fst
  | l + 1 => V ω β L N δ ds r l d

theorem w_eq {l : ℕ} (hl : l < L) (d j : ℕ) (hj : j < ω) : bt ω (at' ω β (ones ω L) δ (2 ^ N - 1) ds r d).w l j = W ω β L N δ ds r fst l d := by
  cases l with
  | zero => exact (h.w_at d).2 j hj
  | succ l => exact (h.w_at d).1 l hl j hj

/-- The states of the lanes are the states of the paths. -/
theorem rep_at : ∀ d, d ≤ ds.length → ∀ l, l < L →
    Rep ω L l (at' ω β (ones ω L) δ (2 ^ N - 1) ds r d).s ((rules ω N δ).st S0 (pathOf ω β ds l) d) := by
  intro d
  induction d with
  | zero => intro _ l hl; exact h.rep l hl
  | succ d ih =>
    intro hd l hl
    have hr := ih (by omega) l hl
    have he : ∀ j, j < ω → bt ω (err1 ω (ones ω L) (decode ω β (ones ω L) (nth ds d)) (filt ω (ones ω L) δ (2 ^ N - 1)
        (at' ω β (ones ω L) δ (2 ^ N - 1) ds r d).s (decode ω β (ones ω L) (nth ds d))) (at' ω β (ones ω L) δ (2 ^ N - 1) ds r d).w) l j = false := by
      intro j hj
      have := h.e1_at (ds.length - (d + 1)) (d + 1) (by omega) l hl j hj
      change bt ω (Nat.lor _ _) l j = false at this
      rw [bt_lor, Bool.or_eq_false_iff] at this
      exact this.2
    have hok := lane_ok hr hl h.hN (h.w_eq hl d) he
    by_cases ha : bt ω (nth ds d) l (3 * β) = true
    · rw [Rules.st_act (a := pathOf ω β ds l) ha]
      exact step_act hr hl ha (filt_ok hr hl h.hN (by rw [ha]; rfl)) (hok.inc ha)
    · rw [Rules.st_idle (a := pathOf ω β ds l) ha]
      exact step_idle hr hl (by simpa using ha) _

theorem lane {l : ℕ} (hl : l < L) {d : ℕ} (hd : d < ds.length) :
    LaneOk ω β N δ (nth ds d) l ((rules ω N δ).st S0 (pathOf ω β ds l) d) (W ω β L N δ ds r fst l d) := by
  refine lane_ok (h.rep_at d hd.le l hl) hl h.hN (h.w_eq hl d) fun j hj => ?_
  have := h.e1_at (ds.length - (d + 1)) (d + 1) (by omega) l hl j hj
  change bt ω (Nat.lor _ _) l j = false at this
  rw [bt_lor, Bool.or_eq_false_iff] at this
  exact this.2

theorem pair {l : ℕ} (hl : l < M) {d : ℕ} (hd : d < ds.length) :
    PairOk ω β N δ (nth ds d) l ((rules ω N δ).st S0 (pathOf ω β ds l) d) (V ω β L N δ ds r l d) := by
  have hL : l < L := hl.trans_le h.hM
  refine pair_ok (h.rep_at d hd.le l hL) hL (fun hv => h.vM l hl (h.V_false hL d hv)) h.hN (h.uniform hL d) fun j hj => ?_
  have := h.e2_at (ds.length - (d + 1)) (d + 1) (by omega) l hl j hj
  change bt ω (Nat.lor _ _) l j = false at this
  rw [bt_lor, Bool.or_eq_false_iff] at this
  exact this.2

omit hw in
theorem adm_lt {S : St} {f : ℕ × ℕ} {i : ℕ} (hi : (rules ω N δ).adm S f i) (hu : ∀ i, S.u i → i < ω) : i < ω := by
  rcases hi.1 with ⟨h1, _⟩ | ⟨_, _, h1⟩
  · exact hu i h1
  · exact h1.trans_le h.hN

theorem next {l : ℕ} (hl : l < M) (hl' : l + 1 < L) (hu : ∀ d, d ≤ ds.length → ∀ i, ((rules ω N δ).st S0 (pathOf ω β ds l) d).u i → i < ω) :
    Next (rules ω N δ) S0 ds.length (pathOf ω β ds l) (pathOf ω β ds (l + 1)) (fun d => V ω β L N δ ds r l d = true) := by
  have hL : l < L := by omega
  have eqs : ∀ d, d < ds.length → V ω β L N δ ds r l d = false → (V ω β L N δ ds r l (d + 1) = false ↔
      slot ω (nth ds d) l = slot ω (nth ds d) (l + 1)) := by
    intro d _ hv
    rw [h.V_succ hL, hv]; simp
  have bits : ∀ d, slot ω (nth ds d) l = slot ω (nth ds d) (l + 1) → ∀ j, j < ω → bt ω (nth ds d) l j = bt ω (nth ds d) (l + 1) j := by
    intro d hd j hj; rw [← bt_slot hj, ← bt_slot hj, hd]
  refine ⟨?_, fun d _ => h.V_mono hL d, fun d hd hv => ?_, fun d hd hv hv' => ?_, fun d hd hv ha i hi hadm => ?_,
    fun d hd hv ha i hi hadm => ?_⟩
  · rw [h.V_zero hL, h.vL l hl']; simp
  · have h0 : V ω β L N δ ds r l d = false := Bool.eq_false_iff.mpr fun h1 => hv (h.V_mono hL d h1)
    have b := bits d ((eqs d hd h0).mp (by simpa using hv))
    refine ⟨?_, fun _ => ⟨?_, nib_congr fun j _ hj => b j (by lane)⟩⟩
    · show bt ω _ l (3 * β) = true ↔ bt ω _ (l + 1) (3 * β) = true
      rw [b (3 * β) (by lane)]
    · show (_, _) = (_, _)
      rw [nib_congr (b := l + 1) (Y := nth ds d) fun j _ hj => b j (by lane),
        nib_congr (k := β) (b := l + 1) (Y := nth ds d) fun j _ hj => b j (by lane)]
  · have h0 : V ω β L N δ ds r l d = false := by simpa using hv
    rcases (h.pair hl hd).same h0 with h1 | ⟨a1, a2, x1, x2, x3, x4⟩
    · have := (eqs d hd h0).mpr h1
      rw [this] at hv'; cases hv'
    · refine ⟨a1, a2, ?_, x3, x4⟩
      show (_, _) = (_, _)
      rw [x1, x2]
  · exact (h.pair hl hd).high ha hv i hi (h.adm_lt hadm (hu d hd.le)) hadm
  · exact (h.lane hl' hd).low ha hv i hi hadm

end Clean

end CAP.Census
