module

public import CAP.Census.MatchKernel
public import CAP.Census.Faces

/-!
# A final path and a given triangulation

`match_sound`: a triangulation whose path passes the test `matK` is the given one, with a numbering of its vertices.
-/

@[expose] public section
namespace CAP.Census
open CAP CAP.Lanes CAP.Slice

theorem slot_nib (X k : ℕ) {o : ℕ} (ho : o + 5 ≤ 32) : nib 32 5 X k o = slot 32 X k / 2 ^ o % 32 := by
  rw [nib5]
  have b : ∀ j < 5, X.testBit (32 * k + (o + j)) = (slot 32 X k / 2 ^ o % 32).testBit j := fun j hj => by
    rw [show (32 : ℕ) = 2 ^ 5 by norm_num, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and, Nat.testBit_div_two_pow]
    have := bt_slot (ω := 32) (l := k) (X := X) (j := j + o) (by omega)
    rw [show (2 : ℕ) ^ 5 = 32 by norm_num, this]
    unfold bt; congr 1; ring
  have f : ∀ x < 32, (x.testBit 0).toNat + 2 * (x.testBit 1).toNat + 4 * (x.testBit 2).toNat + 8 * (x.testBit 3).toNat + 16 * (x.testBit 4).toNat = x := by decide
  rw [show 32 * k + o = 32 * k + (o + 0) by ring, b 0 (by norm_num), b 1 (by norm_num), b 2 (by norm_num), b 3 (by norm_num), b 4 (by norm_num)]
  exact f _ (Nat.mod_lt _ (by norm_num))
/-- the triangle of a step -/
def stp (w : ℕ) : ℕ × ℕ × ℕ := (w % 32, w / 32 % 32, w / 1024 % 32)

/-- the steps of a path in one list -/
def words (δ k : ℕ) (fs : List ℕ) : List ℕ := (List.range δ).map (rw3 δ) ++ fs.map fun X => slot 32 X k
theorem rw3_stp {δ r : ℕ} (hr : r < δ) (hδ : δ < 31) : stp (rw3 δ r) = (0, r + 1, (r + 1) % δ + 1) := by
  have m := Nat.mod_lt (r + 1) (show 0 < δ by omega)
  have e : rw3 δ r = 32 * (r + 1) + (1024 * ((r + 1) % δ + 1) + 32768) := rfl
  unfold stp
  rw [e]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> omega

/-- **The triangles of a final path**, for a single path. -/
theorem Ended.list1 {V : Type} [Fintype V] {T : Tri V} {N δ : ℕ} {r : ℕ → V} {fs : List ℕ} {k : ℕ} (hN : N ≤ 32) (hc : Fintype.card V = N) (hδ : δ < 31)
    (h : Ended 32 5 T N δ fs.length r fs k) (act : ∀ X ∈ fs, slot 32 X k / 32768 % 2 = 1) : ∃ p, Listing T N p ((words δ k fs).map stp) := by
  obtain ⟨⟨p, hp, h0⟩, hs⟩ := h
  have num : ∀ d, stp (slot 32 (nth fs d) k) = (((pathOf 32 5 fs k).foc d).1, ((pathOf 32 5 fs k).foc d).2, (pathOf 32 5 fs k).cho d) := fun d => by
    show _ = (nib 32 5 (nth fs d) k 0, nib 32 5 (nth fs d) k 5, nib 32 5 (nth fs d) k (2 * 5))
    rw [slot_nib _ _ (by norm_num), slot_nib _ _ (by norm_num), slot_nib _ _ (by norm_num), pow_zero, Nat.div_one]; rfl
  have ac : ∀ d < fs.length, (pathOf 32 5 fs k).act d := fun d hd => by
    show bt 32 (nth fs d) k (3 * 5) = true
    have := act _ (nth_mem hd)
    rw [← bt_slot (ω := 32) (by norm_num), Nat.testBit_eq_decide_div_mod_eq]; exact decide_eq_true this
  have mw : ∀ w, w ∈ words δ k fs ↔ (∃ r < δ, w = rw3 δ r) ∨ ∃ d < fs.length, w = slot 32 (nth fs d) k := fun w => by
    unfold words
    rw [List.mem_append, List.mem_map, List.mem_map]
    refine or_congr ⟨fun ⟨r, h1, h2⟩ => ⟨r, List.mem_range.mp h1, h2.symm⟩, fun ⟨r, h1, h2⟩ => ⟨r, List.mem_range.mpr h1, h2.symm⟩⟩ ⟨fun ⟨X, h1, h2⟩ => ?_, fun ⟨d, h1, h2⟩ => ⟨_, nth_mem h1, h2.symm⟩⟩
    obtain ⟨d, h3, rfl⟩ := mem_nth h1
    exact ⟨d, h3, h2.symm⟩
  have use : ∀ t ∈ (words δ k fs).map stp, ((rules 32 N δ).st (rootSt N δ) (pathOf 32 5 fs k) fs.length).tr t.1 t.2.1 t.2.2 := fun t ht => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
    rw [st_tr]
    rcases (mw w).mp hw with ⟨r, h1, rfl⟩ | ⟨d, h1, rfl⟩
    · left; rw [root_tr, rw3_stp h1 hδ]; exact ⟨r + 1, by omega, by omega, .inl ⟨rfl, rfl, rfl⟩⟩
    · right; exact ⟨d, h1, ac d h1, by rw [num d]; exact .inl ⟨rfl, rfl, rfl⟩⟩
  refine ⟨p, fun i hi j hj e => hp.inj i j (hs i hi).1 (hs j hj).1 e, fun a => ?_, fun t ht => ?_, fun i hi j hj e => ?_⟩
  · obtain ⟨i, h1, h2⟩ := hp.all_used hN (fun i hu => (hs i (hp.bd i hu)).2) ⟨0, (h0 0 (Nat.zero_le _)).1⟩ a
    exact ⟨i, hp.bd i h1, h2⟩
  · obtain ⟨h1, h2, h3⟩ := hp.trk _ _ _ (use t ht)
    obtain ⟨h4, h5, h6, -⟩ := hp.edge _ _ h1
    exact ⟨⟨hp.bd _ h4, hp.bd _ h5, hp.bd _ h2⟩, h6, h3⟩
  · obtain ⟨j', u', pj, q1, -⟩ := hp.shut_nbr hN (hs i hi).1 (hs i hi).2 e
    obtain rfl := hp.inj _ _ u' (hs j hj).1 pj
    obtain ⟨-, -, -, k', -, k2, -, -⟩ := hp.edge _ _ q1
    have ap := (hp.trk _ _ _ k2).2.2
    rw [st_tr] at k2
    rcases k2 with k2 | ⟨d, d1, -, d3⟩
    · obtain ⟨r, r1, r2, r3⟩ := (root_tr _ _ _).mp k2
      obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
      exact ⟨_, List.mem_map.mpr ⟨_, (mw _).mpr (.inl ⟨s, by omega, rfl⟩), rfl⟩, k', by rw [rw3_stp (by omega) hδ]; exact r3, ap⟩
    · exact ⟨_, List.mem_map.mpr ⟨_, (mw _).mpr (.inr ⟨d, d1, rfl⟩), rfl⟩, k', by rw [num d]; exact d3, ap⟩

/-! ### Adjacencies as numbers -/
section
variable {N M : ℕ}
theorem eb_bit {x y i j : ℕ} (hy : y < N) (hj : j < N) : (eb N x y).testBit (N * i + j) = decide (x = i ∧ y = j) := by
  have e : eb N x y = 2 ^ (N * x + y) := by unfold eb; exact shl_one _
  rw [e, Nat.testBit_two_pow]
  refine decide_eq_decide.mpr ⟨fun h => blk hy hj h, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
theorem vt_lt (M i : ℕ) : vt M i < 32 := Nat.mod_lt _ (by norm_num)
/-- the triangle `t` has the directed edge from `i` to `j`, in the vertices `M` -/
def TE (M : ℕ) (t : ℕ × ℕ × ℕ) (i j : ℕ) : Prop := (vt M t.1 = i ∧ vt M t.2.1 = j) ∨ (vt M t.2.1 = i ∧ vt M t.2.2 = j) ∨ (vt M t.2.2 = i ∧ vt M t.1 = j)
/-- the vertices of a triangle are below `N` -/
def Ok3 (N M : ℕ) (t : ℕ × ℕ × ℕ) : Prop := vt M t.1 < N ∧ vt M t.2.1 < N ∧ vt M t.2.2 < N
theorem tb3_bit {w : ℕ} (hw : Ok3 N M (stp w)) (a : ℕ) {i j : ℕ} (hj : j < N) : (tb3 N M w a).testBit (N * i + j) = true ↔ a.testBit (N * i + j) = true ∨ TE M (stp w) i j := by
  have e : tb3 N M w a = Nat.lor (eb N (vt M (stp w).1) (vt M (stp w).2.1)) (Nat.lor (eb N (vt M (stp w).2.1) (vt M (stp w).2.2)) (Nat.lor (eb N (vt M (stp w).2.2) (vt M (stp w).1)) a)) := rfl
  rw [e]
  simp only [lor_bit, Bool.or_eq_true]
  rw [eb_bit hw.2.1 hj, eb_bit hw.2.2 hj, eb_bit hw.1 hj, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
  unfold TE
  constructor
  · rintro (h | h | h | h)
    exacts [.inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr h)), .inl h]
  · rintro (h | h | h | h)
    exacts [.inr (.inr (.inr h)), .inl h, .inr (.inl h), .inr (.inr (.inl h))]
theorem adR_bit (δ : ℕ) {i j : ℕ} (hj : j < N) : ∀ n, (∀ r < n, Ok3 N M (stp (rw3 δ r))) → ((adR N M δ n).testBit (N * i + j) = true ↔ ∃ r < n, TE M (stp (rw3 δ r)) i j) := by
  intro n
  induction n with
  | zero => intro _; exact ⟨fun h => by rw [show adR N M δ 0 = 0 from rfl, Nat.zero_testBit] at h; exact absurd h Bool.false_ne_true, fun ⟨r, h, _⟩ => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    intro ok
    show (tb3 N M (rw3 δ n) (adR N M δ n)).testBit _ = true ↔ _
    rw [tb3_bit (ok n (Nat.lt_succ_self n)) _ hj, ih fun r hr => ok r (by omega)]
    constructor
    · rintro (⟨r, h1, h2⟩ | h)
      · exact ⟨r, by omega, h2⟩
      · exact ⟨n, by omega, h⟩
    · rintro ⟨r, h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h | rfl
      · exact .inl ⟨r, h, h2⟩
      · exact .inr h2
theorem adP_act {k : ℕ} {f : ℕ → Bool} : ∀ {fs : List ℕ} {a : ℕ}, adP N M k fs f a = true → ∀ X ∈ fs, slot 32 X k / 32768 % 2 = 1 := by
  intro fs
  induction fs with
  | nil => intro a _ X hX; exact absurd hX List.not_mem_nil
  | cons X fs ih =>
    intro a h Y hY
    have h : frc (slot 32 X k) (fun w => (Nat.beq (w / 32768 % 2) 1 && frc (tb3 N M w a) fun a => adP N M k fs f a)) = true := h
    simp only [frc_eq, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hY with rfl | hY
    · exact Nat.eq_of_beq_eq_true h.1
    · exact ih h.2 Y hY
theorem adP_bits {k : ℕ} {f : ℕ → Bool} : ∀ {fs : List ℕ} {a : ℕ}, adP N M k fs f a = true → (∀ X ∈ fs, Ok3 N M (stp (slot 32 X k))) →
    ∃ b, f b = true ∧ ∀ i j, j < N → (b.testBit (N * i + j) = true ↔ a.testBit (N * i + j) = true ∨ ∃ X ∈ fs, TE M (stp (slot 32 X k)) i j) := by
  intro fs
  induction fs with
  | nil =>
    intro a h _
    exact ⟨a, h, fun i j _ => ⟨.inl, fun h => h.elim id fun ⟨X, hX, _⟩ => absurd hX List.not_mem_nil⟩⟩
  | cons X fs ih =>
    intro a h ok
    have h : frc (slot 32 X k) (fun w => (Nat.beq (w / 32768 % 2) 1 && frc (tb3 N M w a) fun a => adP N M k fs f a)) = true := h
    simp only [frc_eq, Bool.and_eq_true] at h
    obtain ⟨b, h2, h3⟩ := ih h.2 fun Y hY => ok Y (List.mem_cons_of_mem _ hY)
    refine ⟨b, h2, fun i j hj => ?_⟩
    rw [h3 i j hj, tb3_bit (ok X (List.mem_cons_self ..)) _ hj, or_assoc]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro (h | ⟨Y, h4, h5⟩)
      · exact ⟨X, List.mem_cons_self .., h⟩
      · exact ⟨Y, List.mem_cons_of_mem _ h4, h5⟩
    · rintro ⟨Y, h4, h5⟩
      rcases List.mem_cons.mp h4 with rfl | h4
      · exact .inl h5
      · exact .inr ⟨Y, h4, h5⟩
theorem land_z {a b i : ℕ} (h : Nat.beq (Nat.land a b) 0 = true) (hb : b.testBit i = true) : a.testBit i = false := by
  have := land_bit a b i
  rw [Nat.eq_of_beq_eq_true h, Nat.zero_testBit, hb, Bool.and_true] at this
  exact this.symm
theorem pmK_sound {n : ℕ} (h : pmK N M n = true) : (∀ i < n, vt M i < N) ∧ ∀ i < n, ∀ j < n, vt M i = vt M j → i = j := by
  have key : ∀ n s, (Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true) (fun i ih s => and (Nat.blt (vt M i) N) (and (Nat.beq (Nat.land s (Nat.shiftLeft 1 (vt M i))) 0) (ih (Nat.lor s (Nat.shiftLeft 1 (vt M i)))))) n s : Bool) = true →
      (∀ i < n, vt M i < N ∧ s.testBit (vt M i) = false) ∧ ∀ i < n, ∀ j < n, vt M i = vt M j → i = j := by
    intro n
    induction n with
    | zero => intro s _; exact ⟨fun i h => absurd h (Nat.not_lt_zero _), fun i h => absurd h (Nat.not_lt_zero _)⟩
    | succ n ih =>
      intro s h
      have h : (Nat.blt (vt M n) N && (Nat.beq (Nat.land s (Nat.shiftLeft 1 (vt M n))) 0 && (Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true) (fun i ih s => and (Nat.blt (vt M i) N)
        (and (Nat.beq (Nat.land s (Nat.shiftLeft 1 (vt M i))) 0) (ih (Nat.lor s (Nat.shiftLeft 1 (vt M i)))))) n (Nat.lor s (Nat.shiftLeft 1 (vt M n))) : Bool))) = true := h
      rw [Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3⟩ := h
      obtain ⟨i1, i2⟩ := ih _ h3
      have b : (Nat.shiftLeft 1 (vt M n)).testBit (vt M n) = true := by rw [shl_one, Nat.testBit_two_pow_self]
      have s0 := land_z h2 b
      have ne : ∀ i < n, vt M i ≠ vt M n := fun i hi e => by
        have := (i1 i hi).2
        rw [e, lor_bit, b, Bool.or_true] at this; cases this
      refine ⟨fun i hi => ?_, fun i hi j hj e => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
        · have := (i1 i h).2; rw [lor_bit, Bool.or_eq_false_iff] at this; exact ⟨(i1 i h).1, this.1⟩
        · exact ⟨Nat.le_of_ble_eq_true h1, s0⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl <;> rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h' | rfl
        · exact i2 i h j h' e
        · exact absurd e (ne i h)
        · exact absurd e.symm (ne j h')
        · rfl
  have := key n 0 h
  exact ⟨fun i hi => (this.1 i hi).1, this.2⟩
theorem adE_bit {E : List (ℕ × ℕ)} (hE : ∀ p ∈ E, p.1 < N ∧ p.2 < N) {i j : ℕ} (hj : j < N) : (adE N E).testBit (N * i + j) = true ↔ ∃ p ∈ E, (p.1 = i ∧ p.2 = j) ∨ (p.2 = i ∧ p.1 = j) := by
  induction E with
  | nil => exact ⟨fun h => by rw [show adE N [] = 0 from rfl, Nat.zero_testBit] at h; exact absurd h Bool.false_ne_true, fun ⟨p, h, _⟩ => absurd h List.not_mem_nil⟩
  | cons p E ih =>
    show (Nat.lor (eb N p.1 p.2) (Nat.lor (eb N p.2 p.1) (adE N E))).testBit _ = true ↔ _
    obtain ⟨p1, p2⟩ := hE p (List.mem_cons_self ..)
    rw [lor_bit, lor_bit, eb_bit p2 hj, eb_bit p1 hj, Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, ih fun q hq => hE q (List.mem_cons_of_mem _ hq)]
    constructor
    · rintro (h | h | ⟨q, h1, h2⟩)
      · exact ⟨p, List.mem_cons_self .., .inl h⟩
      · exact ⟨p, List.mem_cons_self .., .inr h⟩
      · exact ⟨q, List.mem_cons_of_mem _ h1, h2⟩
    · rintro ⟨q, h1, h2⟩
      rcases List.mem_cons.mp h1 with rfl | h1
      · exact h2.elim .inl fun h => .inr (.inl h)
      · exact .inr (.inr ⟨q, h1, h2⟩)
end

/-- **A path that passes the test is the triangulation with the adjacency `A`.** `v i` is the vertex of `T` for the vertex `i` of the given triangulation. -/
theorem match_sound {V : Type} [Fintype V] {T : Tri V} {N δ M A k : ℕ} {r : ℕ → V} {fs : List ℕ} (hN : N ≤ 32) (hc : Fintype.card V = N) (hδ : δ < 31) (h : matK N δ M k fs A = true)
    (hE : Ended 32 5 T N δ fs.length r fs k) : ∃ v : ℕ → V, (∀ i < N, ∀ j < N, v i = v j → i = j) ∧ ∀ i < N, ∀ j < N, (T.adj (v i) (v j) ↔ A.testBit (N * i + j) = true) := by
  unfold matK at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hp, ha⟩ := h
  obtain ⟨m1, m2⟩ := pmK_sound hp
  obtain ⟨p, S⟩ := Ended.list1 hN hc hδ hE (adP_act ha)
  -- the vertices of the labels are a permutation
  have onto : ∀ j < N, ∃ i < N, vt M i = j := fun j hj => by
    have inj : Function.Injective fun i : Fin N => (⟨vt M i, m1 i i.isLt⟩ : Fin N) := fun a b e => Fin.ext (m2 a a.isLt b b.isLt (congrArg Fin.val e))
    obtain ⟨i, hi⟩ := Finite.injective_iff_surjective.mp inj ⟨j, hj⟩
    exact ⟨i, i.isLt, congrArg Fin.val hi⟩
  choose! w w1 w2 using onto
  have wv : ∀ i < N, w (vt M i) = i := fun i hi => m2 _ (w1 _ (m1 i hi)) _ hi (w2 _ (m1 i hi))
  have ok : ∀ x ∈ words δ k fs, Ok3 N M (stp x) := fun x hx => by
    obtain ⟨⟨h1, h2, h3⟩, -⟩ := S.face _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
    exact ⟨m1 _ h1, m1 _ h2, m1 _ h3⟩
  have mr : ∀ r < δ, rw3 δ r ∈ words δ k fs := fun r hr => List.mem_append_left _ (List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩)
  have mf : ∀ X ∈ fs, slot 32 X k ∈ words δ k fs := fun X hX => List.mem_append_right _ (List.mem_map.mpr ⟨X, hX, rfl⟩)
  obtain ⟨b, h2, h3⟩ := adP_bits ha fun X hX => ok _ (mf X hX)
  have e := Nat.eq_of_beq_eq_true h2
  subst e
  refine ⟨fun i => p (w i), fun i hi j hj e => ?_, fun i hi j hj => ?_⟩
  · have := S.inj _ (w1 i hi) _ (w1 j hj) e
    rw [← w2 i hi, ← w2 j hj, this]
  · rw [h3 i j hj, adR_bit δ hj δ fun r hr => ok _ (mr r hr)]
    have key : ((∃ r < δ, TE M (stp (rw3 δ r)) i j) ∨ ∃ X ∈ fs, TE M (stp (slot 32 X k)) i j) ↔ ∃ x ∈ words δ k fs, TE M (stp x) i j := by
      constructor
      · rintro (⟨r, a, b⟩ | ⟨X, a, b⟩)
        · exact ⟨_, mr r a, b⟩
        · exact ⟨_, mf X a, b⟩
      · rintro ⟨x, a, b⟩
        rcases List.mem_append.mp a with a | a
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp a; exact .inl ⟨r, List.mem_range.mp hr, b⟩
        · obtain ⟨X, hX, rfl⟩ := List.mem_map.mp a; exact .inr ⟨X, hX, b⟩
    rw [key]
    constructor
    · intro a
      obtain ⟨t, ht, k', tn, -⟩ := S.cov _ (w1 i hi) _ (w1 j hj) a
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
      refine ⟨x, hx, ?_⟩
      unfold TE
      rcases tn with ⟨a, b, -⟩ | ⟨a, b, -⟩ | ⟨a, b, -⟩ <;> rw [← a, ← b, w2 i hi, w2 j hj]
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr (.inl ⟨rfl, rfl⟩)
      · exact .inr (.inr ⟨rfl, rfl⟩)
    · rintro ⟨x, hx, te⟩
      obtain ⟨⟨h1, h2, h3⟩, a, ap⟩ := S.face _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
      have a2 := T.ap_adj a; rw [ap] at a2
      have a3 := T.ap_adj' a; rw [ap] at a3
      rcases te with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [← e1, ← e2] <;> beta_reduce
      · rw [wv _ h1, wv _ h2]; exact a
      · rw [wv _ h2, wv _ h3]; exact a2
      · rw [wv _ h3, wv _ h1]; exact a3

/-! ### The paths that are left out -/
theorem plc_lt {m k : ℕ} (h : k < 32 * m) : plc m k < 32 * m := by
  have hm : 0 < m := by omega
  have h1 := Nat.mod_lt k hm
  have h2 : k / m < 32 := (Nat.div_lt_iff_lt_mul hm).mpr h
  show 32 * (k % m) + k / m < _; omega
theorem plc_inj {m k k' : ℕ} (h : k < 32 * m) (h' : k' < 32 * m) (e : plc m k = plc m k') : k = k' := by
  have hm : 0 < m := by omega
  have h2 : k / m < 32 := (Nat.div_lt_iff_lt_mul hm).mpr h
  have h3 : k' / m < 32 := (Nat.div_lt_iff_lt_mul hm).mpr h'
  have e : 32 * (k % m) + k / m = 32 * (k' % m) + k' / m := e
  have ab : k / m = k' / m ∧ k % m = k' % m := by
    generalize k / m = x at *
    generalize k' / m = y at *
    generalize k % m = z at *
    generalize k' % m = u at *
    omega
  rw [← Nat.div_add_mod k m, ← Nat.div_add_mod k' m, ab.1, ab.2]
theorem freeK_sound {m U : ℕ} : ∀ {n : ℕ}, freeK m U n = true → ∀ k < n, U.testBit (plc m k) = false := by
  intro n
  induction n with
  | zero => intro _ k h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro h k hk
    have h : (Nat.beq (U >>> plc m n % 2) 0 && freeK m U n) = true := h
    rw [Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · exact ih h.2 k hk
    · rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, Nat.eq_of_beq_eq_true h.1]; rfl
/-- every path with a place in `U` is in the list -/
theorem leftK_sound {α : Type} {A : α → ℕ} {N δ m n k : ℕ} {fs : List ℕ} (hn : n ≤ 32 * m) (hk : k < n) : ∀ {l : List (ℕ × ℕ × α)} {U : ℕ}, leftK A N δ m n fs l U = true → U.testBit (plc m k) = true →
    ∃ x ∈ l, x.1 = k ∧ matK N δ x.2.1 k fs (A x.2.2) = true := by
  intro l
  induction l with
  | nil =>
    intro U h b
    have h : (Nat.beq U 0 || freeK m U n) = true := h
    rcases (Bool.or_eq_true _ _).mp h with h | h
    · rw [Nat.eq_of_beq_eq_true h, Nat.zero_testBit] at b; cases b
    · rw [freeK_sound h k hk] at b; cases b
  | cons x l ih =>
    intro U h b
    have h : (Nat.blt x.1 (32 * m) && (matK N δ x.2.1 x.1 fs (A x.2.2) && frc (Nat.xor U (Nat.shiftLeft 1 (plc m x.1))) fun U => leftK A N δ m n fs l U)) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true, frc_eq] at h
    obtain ⟨h1, h2, h3⟩ := h
    by_cases e : x.1 = k
    · subst e; exact ⟨x, List.mem_cons_self .., rfl, h2⟩
    · obtain ⟨y, a, c⟩ := ih h3 (by
        rw [xor_bit, b, shl_one, Nat.testBit_two_pow, decide_eq_false fun q => e (plc_inj (Nat.le_of_ble_eq_true h1) (hk.trans_le hn) q)]; rfl)
      exact ⟨y, List.mem_cons_of_mem _ a, c⟩
end CAP.Census
