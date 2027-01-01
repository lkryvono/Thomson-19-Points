module

public import CAP.Lanes.Count
public import CAP.Census.Order
public import CAP.Census.Final
public import CAP.Census.Root

/-!
# The ends of the paths: the kernel code
-/

@[expose] public section

namespace CAP.Census

open CAP CAP.Lanes Finset

variable {ω β L l : ℕ} [inst : Wd ω β] {s : PS} {S : St} {δ N : ℕ}

include inst

omit inst in
theorem nth_lst (f : ℕ → ℕ) (n i : ℕ) : nth (lst f n) i = if i < n then f i else 0 := by
  have key : ∀ n (acc : List ℕ) i, nth (Nat.rec (motive := fun _ => List ℕ → List ℕ) (fun l => l) (fun i ih l => ih (List.cons (f i) l)) n acc) i =
      if i < n then f i else nth acc (i - n) := by
    intro n
    induction n with
    | zero => intro acc i; simp
    | succ n ih =>
      intro acc i
      show nth (Nat.rec (motive := fun _ => List ℕ → List ℕ) (fun l => l) (fun i ih l => ih (List.cons (f i) l)) n (f n :: acc)) i = _
      rw [ih]
      rcases lt_trichotomy i n with h | h | h
      · rw [if_pos h, if_pos (by omega)]
      · subst h; rw [if_neg (by omega), if_pos (by omega), Nat.sub_self]; rfl
      · rw [if_neg (by omega), if_neg (by omega), show i - n = (i - (n + 1)) + 1 by omega]; rfl
  unfold lst
  rw [key]
  split_ifs
  · rfl
  · exact nth_nil _

open Classical in
theorem slot_dgr (h : Rep ω L l s S) (hl : l < L) {i : ℕ} (hi : i < ω) : slot ω (dgr ω (ones ω L) s i) l = S.dg ω i := by
  unfold dgr
  rw [slot_cnt _ hl]
  have e2 : S.dg ω i = ((range ω).filter fun j => S.nbr i j).card := by unfold St.dg; congr!
  rw [e2]
  congr 1
  ext j
  simp only [mem_filter, mem_range]
  refine and_congr_right fun hj => ?_
  rw [bt_lor, Bool.or_eq_true, h.q i j hi hj, h.t j i hj hi]; rfl

omit inst in
open Classical in
theorem dg_le_width (S : St) (i : ℕ) : S.dg ω i ≤ ω := by
  have e2 : S.dg ω i = ((range ω).filter fun j => S.nbr i j).card := by unfold St.dg; congr!
  rw [e2]
  exact (card_filter_le _ _).trans (by rw [card_range])

theorem bt_all {X : ℕ} (hl : l < L) {j : ℕ} (hj : j < ω) : bt ω (no ω (ones ω L) (nz ω (ones ω L) X)) l j = true ↔ ∀ i, i < ω → bt ω X l i = false := by
  rw [bt_no hl hj, bt_nz hl hj, ← slot_eq_zero]; simp

theorem bt_ex {X : ℕ} (hl : l < L) {j : ℕ} (hj : j < ω) : bt ω (nz ω (ones ω L) X) l j = true ↔ ∃ i, i < ω ∧ bt ω X l i = true := by
  rw [bt_nz hl hj, decide_eq_true_eq, Ne, slot_eq_zero]
  push Not
  simp only [Bool.not_eq_false]

/-- The sum over a set of labels. -/
theorem slot_sumS {f : ℕ → ℕ} {X : ℕ} {F : ℕ → ℕ} (hl : l < L) (hf : ∀ i, i < ω → slot ω (f i) l = F i) (hF : ∀ i, i < ω → F i ≤ ω) :
    slot ω (sumS ω (ones ω L) f X) l = ∑ i ∈ (range ω).filter (fun i => bt ω X l i = true), F i := by
  have fa := Wd.facts ω β
  have hh := half_ge ω β
  have key : ∀ n, n ≤ ω → slot ω (Nat.rec 0 (fun i s => ad ω (ones ω L) s (Nat.land (f i) (sp ω (ones ω L) i X))) n) l =
      ∑ i ∈ (range n).filter (fun i => bt ω X l i = true), F i ∧ ∑ i ∈ (range n).filter (fun i => bt ω X l i = true), F i ≤ 32 * n := by
    intro n
    induction n with
    | zero => intro _; exact ⟨slot_zero ω l, by simp⟩
    | succ n ih =>
      intro hn
      obtain ⟨h1, h2⟩ := ih (by omega)
      have h3 := hF n (by omega)
      have e : ∑ i ∈ (range (n + 1)).filter (fun i => bt ω X l i = true), F i =
          ∑ i ∈ (range n).filter (fun i => bt ω X l i = true), F i + if bt ω X l n then F n else 0 := by
        rw [range_add_one, filter_insert]
        split_ifs with h
        · rw [sum_insert (by simp), Nat.add_comm]
        · rfl
      rw [e]
      refine ⟨?_, by split_ifs <;> omega⟩
      show slot ω (ad ω _ _ _) l = _
      rw [slot_ad (by omega) hl, h1, slot_sp_land hl (by omega), hf n (by omega), Nat.mod_eq_of_lt (by omega)]
      split_ifs
      · rw [Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.zero_mod]
  exact (key ω le_rfl).1

theorem slot_mul10 {X : ℕ} (hl : l < L) (h : slot ω X l < 2 ^ (ω - 5)) :
    slot ω (Nat.mul 10 (Nat.land X (Nat.mul (digits ω) (ones ω L)))) l = 10 * slot ω X l := by
  have hω : 0 < ω := by lane
  have h1 : 32 * 2 ^ (ω - 5) = 2 ^ ω := by
    rw [show (32 : ℕ) = 2 ^ 5 from rfl, ← pow_add]; congr 1; lane
  have hd : digits ω = 2 ^ (ω - 5) - 1 := by
    show 1 <<< (ω - 5) - 1 = _
    rw [Nat.shiftLeft_eq, Nat.one_mul]
  have e : ∀ i, i < L → slot ω (Nat.land X (Nat.mul (digits ω) (ones ω L))) i = slot ω X i % 2 ^ (ω - 5) := fun i hi => by
    rw [slot_land, slot_const hω (by omega) hi, hd]
    exact Nat.and_two_pow_sub_one_eq_mod _ _
  rw [slot_mul, e l hl, Nat.mod_eq_of_lt h]
  intro i hi
  have := Nat.mod_lt (slot ω X i) (Nat.two_pow_pos (ω - 5))
  rw [e i (hi.trans_lt hl)]; omega

theorem slot_wsum {dg F : ℕ → ℕ} (hl : l < L) (hδ : 1 ≤ δ) (h5 : δ ≤ 5) (hf : ∀ i, i < ω → slot ω (dg i) l = F i)
    (hF : ∀ i, i < ω → F i ≤ ω) (r : ℕ) (up : Bool) :
    slot ω (wsum ω (ones ω L) δ dg r up) l = wnum δ F r up ∧ wnum δ F r up < half ω := by
  have fa := Wd.facts ω β
  have hh := half_ge ω β
  -- `half ω` is larger than the largest sum
  have big : ω * 10 ^ 4 < 9 * half ω ∧ ω * 10 ^ 3 < 9 * 2 ^ (ω - 5) := by
    rcases inst.cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel
  unfold wsum wnum
  have idx : ∀ k, Nat.add 1 (Nat.mod (Bool.rec (Nat.sub (Nat.add r δ) (Nat.add k 1)) (Nat.add r (Nat.add k 1)) up) δ) =
      1 + (cond up (r + (k + 1)) (r + δ - (k + 1))) % δ := fun k => by cases up <;> rfl
  have key : ∀ n, n ≤ 4 → slot ω (Nat.rec 0 (fun k s => ad ω (ones ω L) (Nat.mul 10 (Nat.land s (Nat.mul (digits ω) (ones ω L))))
      (dg (Nat.add 1 (Nat.mod (Bool.rec (Nat.sub (Nat.add r δ) (Nat.add k 1)) (Nat.add r (Nat.add k 1)) up) δ)))) n) l =
      (Nat.rec 0 (fun k s => 10 * s + F (1 + (cond up (r + (k + 1)) (r + δ - (k + 1))) % δ)) n : ℕ) ∧
      9 * (Nat.rec 0 (fun k s => 10 * s + F (1 + (cond up (r + (k + 1)) (r + δ - (k + 1))) % δ)) n : ℕ) + ω ≤ ω * 10 ^ n := by
    intro n
    induction n with
    | zero => intro _; exact ⟨slot_zero ω l, by simp⟩
    | succ n ih =>
      intro hn
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hp : ω * 10 ^ n ≤ ω * 10 ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      have hp' : ω * 10 ^ (n + 1) ≤ ω * 10 ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hn)
      have hs' : ω * 10 ^ (n + 1) = 10 * (ω * 10 ^ n) := by rw [pow_succ]; ring
      have hi : 1 + (cond up (r + (n + 1)) (r + δ - (n + 1))) % δ < ω := by
        have := Nat.mod_lt (cond up (r + (n + 1)) (r + δ - (n + 1))) (show 0 < δ by omega); omega
      have h3 := hF _ hi
      have e := hf _ hi
      have hs := idx n
      refine ⟨?_, ?_⟩
      · show slot ω (ad ω _ (Nat.mul 10 _) (dg _)) l = 10 * _ + _
        rw [slot_ad (by omega) hl, slot_mul10 hl (by rw [h1]; omega), h1, hs, e, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      · show 9 * (10 * _ + _) + ω ≤ _
        rw [hs']; omega
  have := key (δ - 1) (by omega)
  have hp : ω * 10 ^ (δ - 1) ≤ ω * 10 ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  exact ⟨this.1, by omega⟩

/-- The lanes where the paths agree with a final path. -/
theorem differ_zero (C n : ℕ) (hl : l < L) : ∀ (ds fs : List ℕ), slot ω (differ ω (ones ω L) C n ds fs) l = 0 →
    ∀ d, d < ds.length → slot ω (nth ds d) l = slot ω (net ω (ones ω L) C n (nth fs d)) l := by
  intro ds
  induction ds with
  | nil => intro fs _ d hd; simp at hd
  | cons D ds ih =>
    intro fs h d hd
    cases fs with
    | nil =>
      have : slot ω (Nat.mul (full ω) (ones ω L)) l = 0 := h
      rw [slot_nat hl (full_lt ω)] at this
      have := full_test (ω := ω) (j := 0) (by lane)
      simp_all
    | cons F fs =>
      have h' : slot ω (Nat.lor (Nat.xor D (net ω (ones ω L) C n F)) (differ ω (ones ω L) C n ds fs)) l = 0 := h
      rw [slot_lor] at h'
      have h1 := Nat.or_eq_zero_iff.mp h'
      cases d with
      | zero =>
        have := h1.1
        rw [slot_xor] at this
        exact Nat.xor_eq_zero_iff.mp this
      | succ d => exact ih fs h1.2 d (by simpa using hd)

omit inst in
theorem full_bits (hl : l < L) (hN : N ≤ ω) {i : ℕ} (hi : i < ω) : bt ω (Nat.mul (2 ^ N - 1) (ones ω L)) l i = decide (i < N) := by
  have h1 : 2 ^ N ≤ 2 ^ ω := Nat.pow_le_pow_right (by decide) hN
  have h2 := Nat.two_pow_pos N
  rw [bt_con hl (by omega) hi, Nat.testBit_two_pow_sub_one]

section Settled

variable {V : Type} [Fintype V] {T : Tri V} {r : ℕ → V} (h : Rep ω L l s S) (hl : l < L) (hN : N ≤ ω) (hf : Flagged T N δ r)
  (hR : Real ω T N δ r S)

omit inst in
theorem not_iff' {b : Bool} {p : Prop} (h : b = true ↔ p) : b = false ↔ ¬ p := by rw [← h]; cases b <;> simp

include inst h hl

theorem bt_cls {i : ℕ} (hi : i < ω) : bt ω (cls ω (ones ω L) s) l i = true ↔ S.u i ∧ S.shut ω i := by
  unfold cls
  rw [bt_land, bt_no hl hi, Bool.and_eq_true, h.u i hi, not_iff_true (bt_opn h hi), not_not]

omit h in
theorem bt_out {X Y : ℕ} {j : ℕ} (hj : j < ω) : bt ω (out ω (ones ω L) X Y) l j = true ↔ ∃ i, i < ω ∧ bt ω X l i = true ∧ bt ω Y l i = false := by
  unfold out
  rw [bt_ex hl hj]
  refine exists_congr fun i => and_congr_right fun hi => ?_
  rw [bt_land, bt_no hl hi, Bool.and_eq_true, Bool.not_eq_true']

omit h in
theorem not_out {X Y : ℕ} {j : ℕ} (hj : j < ω) :
    bt ω (no ω (ones ω L) (out ω (ones ω L) X Y)) l j = true ↔ ∀ i, i < ω → bt ω X l i = true → bt ω Y l i = true := by
  rw [bt_no hl hj, not_iff_true (bt_out hl hj)]
  push Not
  refine forall_congr' fun i => forall_congr' fun _ => forall_congr' fun _ => ?_
  rw [ne_eq, Bool.not_eq_false]

omit h in
theorem out_false {X Y : ℕ} {j : ℕ} (hj : j < ω) :
    bt ω (out ω (ones ω L) X Y) l j = false ↔ ∀ i, i < ω → bt ω X l i = true → bt ω Y l i = true := by
  rw [← not_out hl hj, bt_no hl hj, Bool.not_eq_true']

omit h in
theorem bt_star (hδ : δ = 4 ∨ δ = 5) {i : ℕ} (hi : i < ω) : bt ω (star (ones ω L) δ) l i = true ↔ 1 ≤ i ∧ i ≤ δ := by
  have k : ∀ δ, δ = 4 ∨ δ = 5 → Nat.sub (Nat.shiftLeft 1 (Nat.add δ 1)) 2 < 2 ^ ω ∧
      ∀ i < ω, (Nat.testBit (Nat.sub (Nat.shiftLeft 1 (Nat.add δ 1)) 2) i = true ↔ 1 ≤ i ∧ i ≤ δ) := by
    rcases inst.cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rintro δ (rfl | rfl) <;> decide +kernel
  unfold star
  rw [bt_con hl (k δ hδ).1 hi]; exact (k δ hδ).2 i hi

include hN hf hR

theorem small_end (h0 : bt ω (endSmall ω (ones ω L) δ s) l 0 = true) : False := by
  obtain ⟨i, hi, h1, h2⟩ := (bt_out hl (by lane)).mp h0
  obtain ⟨h3, h4⟩ := (bt_cls h hl hi).mp h1
  exact small_false hf hN hR hi h3 h4 ((not_iff' (h.g δ i hi)).mp h2)

theorem early_end (h0 : bt ω (endEarly ω (ones ω L) (2 ^ N - 1) s) l 0 = true) : False := by
  unfold endEarly at h0
  rw [bt_land, Bool.and_eq_true, bt_all hl (by lane), bt_ex hl (by lane)] at h0
  obtain ⟨h1, i, hi, h2⟩ := h0
  rw [bt_xor, full_bits hl hN hi] at h2
  refine early_false hf hN hR (fun j hj hu => ?_) (i := i) fun h3 => ?_
  · have := h1 j hj
    rw [bt_land, (h.u j hj).mpr hu, Bool.true_and, not_iff' (bt_opn h hj), not_not] at this
    exact this
  · have h4 : bt ω s.u l i = decide (i < N) := by rw [Bool.eq_iff_iff, h.u i hi, h3, decide_eq_true_eq]
    rw [h4, Bool.xor_self] at h2; cases h2

theorem final_end {W C n : ℕ} {ds fs : List ℕ} (h0 : bt ω (endFinal ω (ones ω L) (2 ^ N - 1) W C n ds fs s) l 0 = true) :
    (∀ i, i < N → S.u i ∧ S.shut ω i) ∧ slot ω (differ ω (ones ω L) C n ds fs) l = 0 := by
  unfold endFinal at h0
  rw [bt_land, Bool.and_eq_true, bt_all hl (by lane)] at h0
  have h1 := fun i hi => h0.2 i hi
  simp only [bt_lor, Bool.or_eq_false_iff] at h1
  refine ⟨fun i hi => ?_, slot_eq_zero.mpr fun j hj => (h1 j hj).2⟩
  have hi' : i < ω := hi.trans_le hN
  have := (h1 i hi').1
  rw [bt_xor, full_bits hl hN hi'] at this
  refine (bt_cls h hl hi').mp ?_
  revert this
  cases bt ω (cls ω (ones ω L) s) l i <;> simp [hi]

variable {dg : ℕ → ℕ} (hg : ∀ i, i < ω → slot ω (dg i) l = S.dg ω i) (hδ : δ = 4 ∨ δ = 5)

include hg hδ

theorem pair_end {W : ℕ} (h0 : bt ω (endPair ω β (ones ω L) δ W s dg) l 0 = true) : False := by
  have hv : ∀ i, i < ω → bt ω (oh ω β (ones ω L) W 0) l i = decide (i = nib ω β W l 0) := fun i hi => bt_oh hl (by lane) hi
  have hw : ∀ i, i < ω → bt ω (oh ω β (ones ω L) W β) l i = decide (i = nib ω β W l β) := fun i hi => bt_oh hl (by lane) hi
  have bv := nib_lt (ω := ω) W l 0
  have bw := nib_lt (ω := ω) W l β
  have fa := Wd.facts ω β
  have hh := half_ge ω β
  have md : ∀ {a}, a ≤ 1024 → a % half ω = a := fun h => Nat.mod_eq_of_lt (by omega)
  unfold endPair at h0
  generalize oh ω β (ones ω L) W 0 = v1 at *
  generalize oh ω β (ones ω L) W β = w1 at *
  generalize nib ω β W l 0 = v at *
  generalize nib ω β W l β = w at *
  have hnv : ∀ j, j < ω → (bt ω (sel ω (ones ω L) s.q v1) l j = true ↔ S.q v j) := fun j hj => by
    rw [bt_sel_one (b := true) hl hj bv (fun i hi => by rw [hv i hi, Bool.and_true]), Bool.and_true]; exact h.q v j bv hj
  have dv : slot ω (sel ω (ones ω L) dg v1) l = S.dg ω v := by rw [slot_sel_one hl bv hv, hg v bv]
  have dw : slot ω (sel ω (ones ω L) dg w1) l = S.dg ω w := by rw [slot_sel_one hl bw hw, hg w bw]
  have d1 := hg 1 (by lane)
  have l1 := dg_le_width (ω := ω) S v
  have l2 := dg_le_width (ω := ω) S w
  have l3 := dg_le_width (ω := ω) S 1
  simp only [bt_land, bt_lor, Bool.and_eq_true, Bool.or_eq_true, out_false hl (show 0 < ω by lane), bt_ex hl (show 0 < ω by lane),
    bt_no hl (show 0 < ω by lane), bt_lt hl (show 0 < ω by lane), decide_eq_true_eq, dv, dw, d1, Bool.not_eq_true',
    decide_eq_false_iff_not] at h0
  obtain ⟨⟨⟨h1, k, hk, h2, h3⟩, h4⟩, h5⟩ := h0
  rw [hw k hk, decide_eq_true_eq] at h3
  subst h3
  have hq := (hnv k hk).mp h2
  have cv := (bt_cls h hl bv).mp (h1 v bv (Or.inl (by rw [hv v bv]; simp)))
  have cw := (bt_cls h hl bw).mp (h1 k bw (Or.inr (by rw [hw k bw]; simp)))
  have hdv : S.dg ω v ≤ δ := by
    have e : slot ω (Nat.mul (Nat.add δ 1) (ones ω L)) l = δ + 1 := slot_nat hl (small_lt ω β (by rcases hδ with rfl | rfl <;> decide))
    rw [e, md (by omega), md (by omega)] at h4; omega
  rw [md (show S.dg ω k ≤ 1024 by omega), md (show S.dg ω 1 ≤ 1024 by omega)] at h5
  rcases h5 with h5 | ⟨⟨h5, h6⟩, h7⟩
  · exact least_false hf hN hR cv.1 cv.2 cw.1 cw.2 hdv hq (by omega) (by omega)
  · rw [slot_sumS hl hg (fun i _ => dg_le_width S i), slot_sumS hl hg (fun i _ => dg_le_width S i)] at h7
    classical
    have e1 : ∑ i ∈ (range ω).filter (fun i => bt ω (sel ω (ones ω L) s.q v1) l i = true), S.dg ω i =
        ∑ j ∈ (range ω).filter (fun j => S.q v j), S.dg ω j := by
      refine sum_congr ?_ fun _ _ => rfl
      ext j
      simp only [mem_filter, mem_range]
      exact and_congr_right fun hj => hnv j hj
    have e2 : ∑ i ∈ (range ω).filter (fun i => bt ω (star (ones ω L) δ) l i = true), S.dg ω i = ∑ k ∈ range δ, S.dg ω (k + 1) := by
      have : (range ω).filter (fun i => bt ω (star (ones ω L) δ) l i = true) = (range δ).image (· + 1) := by
        ext i
        simp only [mem_filter, mem_range, mem_image]
        constructor
        · rintro ⟨h8, h9⟩
          have := (bt_star hl hδ h8).mp h9
          exact ⟨i - 1, by omega, by omega⟩
        · rintro ⟨k, h8, rfl⟩
          have : k + 1 < ω := by omega
          exact ⟨this, (bt_star hl hδ this).mpr ⟨by omega, by omega⟩⟩
      rw [this, sum_image (fun a _ b _ e => by simpa using e)]
    have b1 : ∀ X, ∑ i ∈ (range ω).filter (fun i => bt ω X l i = true), S.dg ω i ≤ 1024 := fun X =>
      calc _ ≤ ∑ _i ∈ (range ω).filter (fun i => bt ω X l i = true), ω := sum_le_sum fun i _ => dg_le_width S i
        _ ≤ ω * ω := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (by rw [card_range]))
        _ ≤ 32 * 32 := Nat.mul_le_mul fa.2.1 fa.2.1
    have b2 := b1 (sel ω (ones ω L) s.q v1)
    have b3 := b1 (star (ones ω L) δ)
    rw [md b2, md b3] at h7
    rw [e1] at h7 b2
    rw [e2] at h7 b3
    refine sums_false hf hN hR cv.1 cv.2 cw.1 cw.2 hdv hq (by omega) (by omega) (fun j hj hqj => ?_) (by omega)
    exact ((bt_cls h hl hj).mp (h5 j hj ((hnv j hj).mpr hqj))).2

theorem turn_end (h0 : bt ω (endTurn ω (ones ω L) δ s dg) l 0 = true) : False := by
  have h1 : 1 ≤ δ := by omega
  have h5 : δ ≤ 5 := by omega
  have hw := fun r up => slot_wsum (dg := dg) hl h1 h5 hg (fun i _ => dg_le_width S i) r up
  unfold endTurn at h0
  rw [bt_land, Bool.and_eq_true, not_out hl (by lane), bt_orN] at h0
  obtain ⟨h2, k, hk, h3⟩ := h0
  have fa := Wd.facts ω β
  have hh := half_ge ω β
  have md : ∀ {a}, a ≤ 1024 → a % half ω = a := fun h => Nat.mod_eq_of_lt (by omega)
  have hk' : 1 + k < ω := by omega
  have l2 := dg_le_width (ω := ω) S (1 + k)
  have l3 := dg_le_width (ω := ω) S 1
  have e : Nat.add 1 k = 1 + k := rfl
  simp only [bt_land, bt_lor, bt_no hl (show 0 < ω by lane), bt_lt hl (show 0 < ω by lane), Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, (hw _ _).1, e, hg _ hk', hg 1 (by lane)] at h3
  obtain ⟨h3, h4⟩ := h3
  rw [md (show S.dg ω (1 + k) ≤ 1024 by omega), md (show S.dg ω 1 ≤ 1024 by omega)] at h3
  have hs : ∀ i, 1 ≤ i → i ≤ δ → S.shut ω i := fun i h6 h7 =>
    ((bt_cls h hl (by omega)).mp (h2 i (by omega) ((bt_star hl hδ (by omega)).mpr ⟨h6, h7⟩))).2
  rw [Nat.mod_eq_of_lt (hw _ _).2, Nat.mod_eq_of_lt (hw _ _).2, Nat.mod_eq_of_lt (hw _ _).2] at h4
  rcases h4 with h4 | h4
  · exact wgt_false hf hN hR hs hk (by omega) h4
  · exact wgt_false hf hN hR hs hk (by omega) h4

end Settled

end CAP.Census
