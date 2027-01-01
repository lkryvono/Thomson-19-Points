module

public import CAP.Census.Few
public import CAP.Slice.Trans

/-!
# The triangles of a final path

A final path lists the triangles of its triangulation: those around the vertex 0 and one for every step. `Listing` is this statement for the numbers of the test in `CAP/Slice/Kernel.lean`.
-/

@[expose] public section
namespace CAP.Census
open CAP CAP.Lanes CAP.Slice

/-- `i j k` is the triangle `t` in one of its turns -/
def Turn (t : ℕ × ℕ × ℕ) (i j k : ℕ) : Prop := (i = t.1 ∧ j = t.2.1 ∧ k = t.2.2) ∨ (i = t.2.1 ∧ j = t.2.2 ∧ k = t.1) ∨ (i = t.2.2 ∧ j = t.1 ∧ k = t.2.1)

theorem st_tr {ω N δ : ℕ} {a : Path (ℕ × ℕ)} (i j k : ℕ) : ∀ m, ((rules ω N δ).st (rootSt N δ) a m).tr i j k ↔
    (rootSt N δ).tr i j k ∨ ∃ d < m, a.act d ∧ Turn ((a.foc d).1, (a.foc d).2, a.cho d) i j k := by
  intro m
  induction m with
  | zero => exact ⟨.inl, fun h => h.elim id fun ⟨d, h, _⟩ => absurd h (Nat.not_lt_zero _)⟩
  | succ m ih =>
    by_cases h : a.act m
    · rw [Rules.st_act h]
      show ((rules ω N δ).st (rootSt N δ) a m).tr i j k ∨ Turn ((a.foc m).1, (a.foc m).2, a.cho m) i j k ↔ _
      rw [ih]
      constructor
      · rintro ((h1 | ⟨d, h1, h2⟩) | h1)
        · exact .inl h1
        · exact .inr ⟨d, by omega, h2⟩
        · exact .inr ⟨m, by omega, h, h1⟩
      · rintro (h1 | ⟨d, h1, h2⟩)
        · exact .inl (.inl h1)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h3 | rfl
          · exact .inl (.inr ⟨d, h3, h2⟩)
          · exact .inr h2.2
    · rw [Rules.st_idle h, ih]
      refine or_congr_right ⟨fun ⟨d, h1, h2⟩ => ⟨d, by omega, h2⟩, fun ⟨d, h1, h2⟩ => ⟨d, ?_, h2⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h3 | rfl
      · exact h3
      · exact absurd h2.1 h
theorem root_tr {N δ : ℕ} (i j k : ℕ) : (rootSt N δ).tr i j k ↔ ∃ r, 1 ≤ r ∧ r ≤ δ ∧ Turn (0, r, r % δ + 1) i j k := by
  show (_ ∨ _ ∨ _) ↔ _
  unfold Turn
  constructor
  · rintro (⟨rfl, h1, h2, rfl⟩ | ⟨h1, h2, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩)
    · exact ⟨j, h1, h2, .inl ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨i, h1, h2, .inr (.inl ⟨rfl, rfl, rfl⟩)⟩
    · exact ⟨k, h1, h2, .inr (.inr ⟨rfl, rfl, rfl⟩)⟩
  · rintro ⟨r, h1, h2, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
    · exact .inl ⟨rfl, h1, h2, rfl⟩
    · exact .inr (.inl ⟨h1, h2, rfl, rfl⟩)
    · exact .inr (.inr ⟨h1, h2, rfl, rfl⟩)

/-- The triangles of `T`, as numbers of the points of the list `p`. -/
structure Listing {V : Type} (T : Tri V) (N : ℕ) (p : ℕ → V) (ts : List (ℕ × ℕ × ℕ)) : Prop where
  inj : ∀ i < N, ∀ j < N, p i = p j → i = j
  sur : ∀ a, ∃ i < N, p i = a
  face : ∀ t ∈ ts, (t.1 < N ∧ t.2.1 < N ∧ t.2.2 < N) ∧ T.adj (p t.1) (p t.2.1) ∧ T.ap (p t.1) (p t.2.1) = p t.2.2
  cov : ∀ i < N, ∀ j < N, T.adj (p i) (p j) → ∃ t ∈ ts, ∃ k, Turn t i j k ∧ T.ap (p i) (p j) = p k

/-- the triangles that the numbers `Ts` have for the triangulation `q` -/
def tri3 (K q T : ℕ) : ℕ × ℕ × ℕ := (fd K T 0 q, fd K T 5 q, fd K T 10 q)

theorem nib5 (X k o : ℕ) : nib 32 5 X k o = (X.testBit (32 * k + o)).toNat + 2 * (X.testBit (32 * k + (o + 1))).toNat + 4 * (X.testBit (32 * k + (o + 2))).toNat +
    8 * (X.testBit (32 * k + (o + 3))).toNat + 16 * (X.testBit (32 * k + (o + 4))).toNat := by
  show 0 + 2 ^ 0 * (bt 32 X k (o + 0)).toNat + 2 ^ 1 * (bt 32 X k (o + 1)).toNat + 2 ^ 2 * (bt 32 X k (o + 2)).toNat + 2 ^ 3 * (bt 32 X k (o + 3)).toNat + 2 ^ 4 * (bt 32 X k (o + 4)).toNat = _
  unfold bt
  rw [Nat.add_zero]; omega

section
variable {K m : ℕ} (hK : K = 32 * m)
include hK
theorem trs_fd (X : ℕ) {l g o : ℕ} (hl : l < m) (hg : g < 32) (ho : o + 5 ≤ 32) : fd K (trs K X) o (32 * l + g) = nib 32 5 X (m * g + l) o := by
  rw [nib5]
  unfold fd
  rw [trs_bit hK X (b := o) (by omega) hl hg, trs_bit hK X (b := o + 1) (by omega) hl hg, trs_bit hK X (b := o + 2) (by omega) hl hg, trs_bit hK X (b := o + 3) (by omega) hl hg,
    trs_bit hK X (b := o + 4) (by omega) hl hg]
end
theorem cst_bit (K w : ℕ) {b q : ℕ} (hb : b < 16) (hq : q < K) : (cst K w).testBit (K * b + q) = w.testBit b := by
  unfold cst
  rw [orN_blk (K := K) (A := fun b => (Bool.rec 0 (full K) (tb w b) : ℕ)) (fun b => by
    show (Bool.rec 0 (full K) (tb w b) : ℕ) < _
    cases tb w b
    · exact Nat.two_pow_pos K
    · exact full_lt K) 16 b q hq, decide_eq_true hb, Bool.true_and, tb_eq]
  cases w.testBit b
  · exact Nat.zero_testBit q
  · exact (full_bit K q).trans (decide_eq_true hq)
theorem rts_mem {K δ : ℕ} {T : ℕ} : ∀ n, T ∈ rts K δ n ↔ ∃ r, 1 ≤ r ∧ r ≤ n ∧ T = cst K (32 * r + (1024 * (r % δ + 1) + 32768)) := by
  intro n
  induction n with
  | zero => exact ⟨fun h => absurd h List.not_mem_nil, fun ⟨r, h1, h2, _⟩ => by omega⟩
  | succ n ih =>
    show T ∈ (cst K (32 * (n + 1) + (1024 * ((n + 1) % δ + 1) + 32768)) :: rts K δ n) ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨r, h1, h2, h3⟩)
      · exact ⟨n + 1, by omega, le_rfl, rfl⟩
      · exact ⟨r, h1, by omega, h3⟩
    · rintro ⟨r, h1, h2, h3⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le h2) with h | rfl
      · exact .inr ⟨r, h1, by omega, h3⟩
      · exact .inl h3
theorem tsL_mem {K T : ℕ} {rt fs : List ℕ} : T ∈ tsL K rt fs ↔ T ∈ rt ∨ ∃ X ∈ fs, T = trs K X := by
  have e : ∀ fs : List ℕ, (List.rec [] (fun X _ ih => trs K X :: ih) fs : List ℕ) = fs.map (trs K) := fun fs => by
    induction fs with
    | nil => rfl
    | cons X fs ih => exact congrArg (trs K X :: ·) ih
  have e' : tsL K rt fs = rt ++ fs.map (trs K) := by
    induction rt with
    | nil => exact e fs
    | cons X rt ih => exact congrArg (X :: ·) ih
  rw [e', List.mem_append, List.mem_map]
  exact or_congr_right ⟨fun ⟨X, h1, h2⟩ => ⟨X, h1, h2.symm⟩, fun ⟨X, h1, h2⟩ => ⟨X, h1, h2.symm⟩⟩
theorem tsL_len {K : ℕ} {rt fs : List ℕ} : (tsL K rt fs).length = rt.length + fs.length := by
  induction rt with
  | nil =>
    rw [List.length_nil, Nat.zero_add]
    show (List.rec [] (fun X _ ih => trs K X :: ih) fs : List ℕ).length = _
    induction fs with
    | nil => rfl
    | cons X fs ih => exact congrArg (· + 1) ih
  | cons X rt ih => show (tsL K rt fs).length + 1 = rt.length + 1 + fs.length; omega
theorem rts_len {K δ : ℕ} (n : ℕ) : (rts K δ n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· + 1) ih
theorem acK_sound {K U q : ℕ} (hq : q < K) (hU : U.testBit q = false) : ∀ {Ts : List ℕ}, acK K Ts U = true → ∀ T ∈ Ts, T.testBit (K * 15 + q) = true := by
  intro Ts
  induction Ts with
  | nil => intro _ T h; exact absurd h List.not_mem_nil
  | cons X Ts ih =>
    intro h T hT
    have h : (Nat.beq (Nat.land (Nat.xor (full K) (pl K X 15)) (cpl K U)) 0 && acK K Ts U) = true := h
    rw [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hT with rfl | hT
    · have e := Nat.eq_of_beq_eq_true h.1
      have : (cpl K U).testBit q = true := by unfold cpl; rw [xor_bit, land_bit, full_bit, decide_eq_true hq, hU]; rfl
      have b := land_bit (Nat.xor (full K) (pl K T 15)) (cpl K U) q
      rw [e, Nat.zero_testBit, this, Bool.and_true, xor_bit, full_bit, decide_eq_true hq, pl_bit, decide_eq_true hq, Bool.and_true] at b
      simpa using b.symm
    · exact ih h.2 T hT

theorem fd_cst (K w : ℕ) {o q : ℕ} (ho : o + 5 ≤ 16) (hq : q < K) : fd K (cst K w) o q = w / 2 ^ o % 32 := by
  unfold fd
  rw [cst_bit K w (b := o) (by omega) hq, cst_bit K w (b := o + 1) (by omega) hq, cst_bit K w (b := o + 2) (by omega) hq, cst_bit K w (b := o + 3) (by omega) hq,
    cst_bit K w (b := o + 4) (by omega) hq]
  have e : ∀ j, w.testBit (o + j) = (w / 2 ^ o % 32).testBit j ∨ 5 ≤ j := fun j => by
    by_cases h : j < 5
    · left
      rw [show (32 : ℕ) = 2 ^ 5 by norm_num, Nat.testBit_mod_two_pow, decide_eq_true h, Bool.true_and, Nat.testBit_div_two_pow, Nat.add_comm]
    · right; omega
  have f : ∀ x < 32, (x.testBit 0).toNat + 2 * (x.testBit 1).toNat + 4 * (x.testBit 2).toNat + 8 * (x.testBit 3).toNat + 16 * (x.testBit 4).toNat = x := by decide
  rw [show w.testBit o = w.testBit (o + 0) by rw [Nat.add_zero], (e 0).resolve_right (by norm_num), (e 1).resolve_right (by norm_num), (e 2).resolve_right (by norm_num),
    (e 3).resolve_right (by norm_num), (e 4).resolve_right (by norm_num)]
  exact f _ (Nat.mod_lt _ (by norm_num))
theorem tri3_cst (K : ℕ) {q r s : ℕ} (hq : q < K) (hr : r < 32) (hs : s < 32) : tri3 K q (cst K (32 * r + (1024 * s + 32768))) = (0, r, s) := by
  unfold tri3
  rw [fd_cst K _ (by norm_num) hq, fd_cst K _ (by norm_num) hq, fd_cst K _ (by norm_num) hq]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show _ % 32 = 0; omega
  · show (32 * r + (1024 * s + 32768)) / 32 % 32 = r; omega
  · show (32 * r + (1024 * s + 32768)) / 1024 % 32 = s; omega
theorem mem_nth {X : ℕ} : ∀ {fs : List ℕ}, X ∈ fs → ∃ d < fs.length, nth fs d = X := by
  intro fs
  induction fs with
  | nil => intro h; exact absurd h List.not_mem_nil
  | cons Y fs ih =>
    intro h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨0, Nat.succ_pos _, rfl⟩
    · obtain ⟨d, h1, h2⟩ := ih h; exact ⟨d + 1, Nat.succ_lt_succ h1, h2⟩
theorem nth_mem : ∀ {fs : List ℕ} {d : ℕ}, d < fs.length → nth fs d ∈ fs := by
  intro fs
  induction fs with
  | nil => intro d h; exact absurd h (Nat.not_lt_zero _)
  | cons Y fs ih =>
    intro d h
    cases d with
    | zero => exact List.mem_cons_self ..
    | succ d => exact List.mem_cons_of_mem _ (ih (Nat.lt_of_succ_lt_succ h))

/-- **The triangles of a final path**: if all steps are there, then the numbers of the test list the triangles of the triangulation. -/
theorem Ended.listing {V : Type} [Fintype V] {T : Tri V} {N δ : ℕ} {r : ℕ → V} {fs : List ℕ} {l g K m : ℕ} (hK : K = 32 * m) (hN : N ≤ 32) (hc : Fintype.card V = N) (hδ : 0 < δ) (hδ' : δ < 31)
    (hl : l < m) (hg : g < 32) (h : Ended 32 5 T N δ fs.length r fs (m * g + l)) (act : ∀ X ∈ tsL K (rts K δ δ) fs, X.testBit (K * 15 + (32 * l + g)) = true) :
    ∃ p, Listing T N p ((tsL K (rts K δ δ) fs).map (tri3 K (32 * l + g))) := by
  obtain ⟨⟨p, hp, h0⟩, hs⟩ := h
  have hq : 32 * l + g < K := by omega
  have all := hp.used_all hN hc (fun i hu => (hs i (hp.bd i hu)).2) ⟨0, (h0 0 (Nat.zero_le _)).1⟩
  -- the numbers of a step
  have num : ∀ d < fs.length, tri3 K (32 * l + g) (trs K (nth fs d)) = (((pathOf 32 5 fs (m * g + l)).foc d).1, ((pathOf 32 5 fs (m * g + l)).foc d).2, (pathOf 32 5 fs (m * g + l)).cho d) := fun d _ => by
    unfold tri3
    rw [trs_fd hK _ hl hg (by norm_num), trs_fd hK _ hl hg (by norm_num), trs_fd hK _ hl hg (by norm_num)]; rfl
  have rnum : ∀ r ≤ δ, tri3 K (32 * l + g) (cst K (32 * r + (1024 * (r % δ + 1) + 32768))) = (0, r, r % δ + 1) := fun r hr =>
    tri3_cst K hq (by omega) (by have := Nat.mod_lt r hδ; omega)
  -- a triangle of the list is a triangle of the state
  have use : ∀ t ∈ (tsL K (rts K δ δ) fs).map (tri3 K (32 * l + g)), ((rules 32 N δ).st (rootSt N δ) (pathOf 32 5 fs (m * g + l)) fs.length).tr t.1 t.2.1 t.2.2 := fun t ht => by
    obtain ⟨X, hX, rfl⟩ := List.mem_map.mp ht
    rw [st_tr]
    rcases tsL_mem.mp hX with h | ⟨Y, h, rfl⟩
    · obtain ⟨r, r1, r2, rfl⟩ := (rts_mem δ).mp h
      left; rw [root_tr, rnum r r2]; exact ⟨r, r1, r2, .inl ⟨rfl, rfl, rfl⟩⟩
    · obtain ⟨d, d1, rfl⟩ := mem_nth h
      right
      refine ⟨d, d1, ?_, ?_⟩
      · have := act _ hX
        rw [trs_bit hK _ (by norm_num) hl hg] at this
        exact this
      · rw [num d d1]; exact .inl ⟨rfl, rfl, rfl⟩
  refine ⟨p, fun i hi j hj e => hp.inj i j (hs i hi).1 (hs j hj).1 e, fun a => ?_, fun t ht => ?_, fun i hi j hj e => ?_⟩
  · obtain ⟨i, h1, h2⟩ := hp.all_used hN (fun i hu => (hs i (hp.bd i hu)).2) ⟨0, (h0 0 (Nat.zero_le _)).1⟩ a
    exact ⟨i, hp.bd i h1, h2⟩
  · obtain ⟨h1, h2, h3⟩ := hp.trk _ _ _ (use t ht)
    obtain ⟨h4, h5, h6, -⟩ := hp.edge _ _ h1
    exact ⟨⟨hp.bd _ h4, hp.bd _ h5, hp.bd _ h2⟩, h6, h3⟩
  · obtain ⟨j', u', pj, q1, -⟩ := hp.shut_nbr hN (hs i hi).1 (hs i hi).2 e
    obtain rfl := hp.inj _ _ u' (hs j hj).1 pj
    obtain ⟨-, -, -, k, -, k2, -, -⟩ := hp.edge _ _ q1
    have ap := (hp.trk _ _ _ k2).2.2
    rw [st_tr] at k2
    rcases k2 with k2 | ⟨d, d1, -, d3⟩
    · obtain ⟨r, r1, r2, r3⟩ := (root_tr _ _ _).mp k2
      exact ⟨_, List.mem_map.mpr ⟨_, tsL_mem.mpr (.inl ((rts_mem δ).mpr ⟨r, r1, r2, rfl⟩)), rfl⟩, k, by rw [rnum r r2]; exact r3, ap⟩
    · exact ⟨_, List.mem_map.mpr ⟨_, tsL_mem.mpr (.inr ⟨_, nth_mem d1, rfl⟩), rfl⟩, k, by rw [num d d1]; exact d3, ap⟩
end CAP.Census
