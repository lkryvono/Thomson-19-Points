module

public import CAP.Census.State
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The step of the census

If a state describes a part of a triangulation, and the triangle on the left of `xy` is not known while that of `yx` is,
then the third vertex of this triangle passes the filter, and the next state describes a part of the triangulation.
-/

@[expose] public section

namespace CAP.Census.St

open Finset

variable {V : Type} {T : Tri V} {m N δ : ℕ} {p : ℕ → V} {S : St}

open Classical in
theorem card_insert_if {P Q : ℕ → Prop} {a : ℕ} (ha : a < m) (h : ∀ j, Q j ↔ P j ∨ j = a) :
    ((range m).filter Q).card = ((range m).filter P).card + if P a then 0 else 1 := by
  have e : (range m).filter Q = insert a ((range m).filter P) := by
    ext j
    simp only [mem_filter, mem_range, mem_insert, h]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inl h2
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨ha, Or.inr rfl⟩
      · exact ⟨h1, Or.inl h2⟩
  rw [e]
  split_ifs with hP
  · rw [insert_eq_of_mem (by simp [ha, hP]), Nat.add_zero]
  · rw [card_insert_of_notMem (by simp [hP])]

theorem nbr_symm {i j : ℕ} : S.nbr i j ↔ S.nbr j i := Or.comm

theorem nbr_upd {x y c : ℕ} (hyx : S.q y x) (i j : ℕ) : (S.upd δ (x, y) c).nbr i j ↔
    S.nbr i j ∨ (i = x ∧ j = c) ∨ (i = y ∧ j = c) ∨ (i = c ∧ j = x) ∨ (i = c ∧ j = y) := by
  simp only [nbr, upd]
  constructor
  · rintro ((h | ⟨rfl, rfl⟩ | h | h) | (h | ⟨rfl, rfl⟩ | h | h))
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr hyx)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl hyx)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h.2, h.1⟩)))
    · exact Or.inr (Or.inl ⟨h.2, h.1⟩)
  · rintro (h | h | h | h | h)
    · exact h.imp Or.inl Or.inl
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h.2, h.1⟩)))
    · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩)))

open Classical in
/-- The numbers of known neighbours after a step. -/
theorem dg_upd {x y c : ℕ} (hyx : S.q y x) (hxy : x ≠ y) (hxc : x ≠ c) (hyc : y ≠ c) (hx : x < m) (hy : y < m) (hc : c < m)
    (i : ℕ) : (S.upd δ (x, y) c).dg m i = S.dg m i +
      ((if i = x ∧ ¬ S.nbr x c then 1 else 0) + (if i = y ∧ ¬ S.nbr y c then 1 else 0) +
        ((if i = c ∧ ¬ S.nbr x c then 1 else 0) + (if i = c ∧ ¬ S.nbr y c then 1 else 0))) := by
  unfold dg
  by_cases h1 : i = x
  · subst h1
    rw [card_insert_if (P := S.nbr i) (a := c) hc fun j => by
      rw [nbr_upd hyx]; simp [hxy, hxc]]
    by_cases hn : S.nbr i c <;> simp [hn, hxy, hxc]
  by_cases h2 : i = y
  · subst h2
    rw [card_insert_if (P := S.nbr i) (a := c) hc fun j => by
      rw [nbr_upd hyx]; simp [hxy.symm, hyc]]
    by_cases hn : S.nbr i c <;> simp [hn, hxy.symm, hyc]
  by_cases h3 : i = c
  · subst h3
    rw [card_insert_if (P := fun j => S.nbr i j ∨ j = x) (a := y) hy fun j => by
      rw [nbr_upd hyx]; simp [hxc.symm, hyc.symm, or_assoc], card_insert_if (P := S.nbr i) (a := x) hx fun j => Iff.rfl]
    rw [nbr_symm (i := x), nbr_symm (i := y)]
    by_cases hn : S.nbr i x <;> by_cases hn' : S.nbr i y <;> simp [hn, hn', hxc.symm, hyc.symm, hxy.symm]
  · have : ∀ j, (S.upd δ (x, y) c).nbr i j ↔ S.nbr i j := fun j => by
      rw [nbr_upd hyx]; simp [h1, h2, h3]
    simp [this, h1, h2, h3]

theorem ge_iff {x y c k : ℕ} (hk : k < 4) : S.ge δ x y c k ↔ k < S.inc δ x y c := by
  unfold ge inc
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  by_cases h1 : S.un1 δ x c <;> by_cases h2 : S.un1 δ y c <;> by_cases h3 : S.un3 δ x y c <;>
    by_cases h4 : S.un4 δ x y c <;> rcases h with rfl | rfl | rfl | rfl <;> simp [geq, h1, h2, h3, h4]

/-- The step for a third vertex with a label `c`, which may be new. -/
theorem Holds.extend [Fintype V] (hV : Fintype.card V = N) (hd : ∀ v, δ ≤ T.deg v) (hδ : 2 ≤ δ)
    (hs : (∑ v, T.deg v) + 12 ≤ 6 * N) (hm : N ≤ m) (h : Holds T m N δ p S) {x y c : ℕ} (hyx : S.q y x)
    (hb : T.ap (p x) (p y) = p c) (hinj : ∀ i, S.u i → p i = p c → i = c) (hcN : c < N)
    (hinit : S.u c ∨ c = 0 ∨ S.u (c - 1)) :
    (∀ k, k < 4 → S.ge δ x y c k → k < S.sl) ∧ Holds T m N δ p (S.upd δ (x, y) c) := by
  classical
  obtain ⟨uy, ux, ayx, _⟩ := h.edge y x hyx
  have axy := T.symm ayx
  have ayc : T.adj (p y) (p c) := hb ▸ T.ap_adj axy
  have acx : T.adj (p c) (p x) := hb ▸ T.ap_adj' axy
  have ryc : T.ap (p y) (p c) = p x := hb ▸ T.ap_rot axy
  have rcx : T.ap (p c) (p x) = p y := by rw [← hb]; exact T.ap_rot' axy
  have hxy : x ≠ y := fun e => T.irr axy (by rw [e])
  have hxc : x ≠ c := fun e => T.irr acx (by rw [e])
  have hyc : y ≠ c := fun e => T.irr ayc (by rw [e])
  have bx : x < m := (h.bd x ux).trans_le hm
  have by' : y < m := (h.bd y uy).trans_le hm
  have bc : c < m := hcN.trans_le hm
  have dgu := dg_upd (S := S) (δ := δ) hyx hxy hxc hyc bx by' bc
  have inj' : ∀ i j, (S.upd δ (x, y) c).u i → (S.upd δ (x, y) c).u j → p i = p j → i = j := by
    rintro i j (hi | hi) (hj | hj) e
    · exact h.inj i j hi hj e
    · subst hj; exact hinj i hi e
    · subst hi; exact (hinj j hj e.symm).symm
    · rw [hi, hj]
  have edge' : ∀ i j, (S.upd δ (x, y) c).q i j → (S.upd δ (x, y) c).u i ∧ (S.upd δ (x, y) c).u j ∧ T.adj (p i) (p j) ∧
      ∃ k, (S.upd δ (x, y) c).u k ∧ (S.upd δ (x, y) c).tr i j k ∧ (S.upd δ (x, y) c).q j k ∧ (S.upd δ (x, y) c).q k i := by
    rintro i j (hq | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · obtain ⟨h1, h2, h3, k, k1, k2, k3, k4⟩ := h.edge i j hq
      exact ⟨Or.inl h1, Or.inl h2, h3, k, Or.inl k1, Or.inl k2, Or.inl k3, Or.inl k4⟩
    · exact ⟨Or.inl ux, Or.inl uy, axy, _, Or.inr rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
        Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
    · exact ⟨Or.inl uy, Or.inr rfl, ayc, _, Or.inl ux, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)),
        Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨Or.inr rfl, Or.inl ux, acx, _, Or.inl uy, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)), Or.inr (Or.inl ⟨rfl, rfl⟩),
        Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  have trk' : ∀ i j k, (S.upd δ (x, y) c).tr i j k → (S.upd δ (x, y) c).q i j ∧ (S.upd δ (x, y) c).u k ∧
      T.ap (p i) (p j) = p k := by
    rintro i j k (hq | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · obtain ⟨h1, h2, h3⟩ := h.trk i j k hq
      exact ⟨Or.inl h1, Or.inl h2, h3⟩
    · exact ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr rfl, hb⟩
    · exact ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), Or.inl ux, ryc⟩
    · exact ⟨Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), Or.inl uy, rcx⟩
  have nbr' : ∀ i j, (S.upd δ (x, y) c).nbr i j → (S.upd δ (x, y) c).u i ∧ (S.upd δ (x, y) c).u j ∧ T.adj (p i) (p j) := by
    rintro i j (hq | hq)
    · obtain ⟨h1, h2, h3, _⟩ := edge' i j hq; exact ⟨h1, h2, h3⟩
    · obtain ⟨h1, h2, h3, _⟩ := edge' j i hq; exact ⟨h2, h1, T.symm h3⟩
  -- the counters at `x`, `y`, `c`
  have gx := h.cnt δ x le_rfl bx
  have gy := h.cnt δ y le_rfl by'
  have gc := h.cnt δ c le_rfl bc
  have gc' := h.cnt (δ - 1) c (Nat.sub_le _ _) bc
  have ex := excess hV hd hs inj' nbr' (m := m)
  -- the sum of the excesses
  have sum' : ∑ i ∈ range m, ((S.upd δ (x, y) c).dg m i - δ) = ∑ i ∈ range m, (S.dg m i - δ) + S.inc δ x y c := by
    have e : ∀ i ∈ range m, (S.upd δ (x, y) c).dg m i - δ = (S.dg m i - δ) +
        ((if i = x then (if S.un1 δ x c then 1 else 0) else 0) + (if i = y then (if S.un1 δ y c then 1 else 0) else 0) +
          (if i = c then ((if S.un3 δ x y c then 1 else 0) + if S.un4 δ x y c then 1 else 0) else 0)) := by
      intro i _
      rw [dgu i]
      by_cases h1 : i = x
      · subst h1
        by_cases hn : S.nbr i c <;> by_cases hg : δ ≤ S.dg m i <;> simp [hn, hxy, hxc, un1, gx, hg] <;> omega
      by_cases h2 : i = y
      · subst h2
        by_cases hn : S.nbr i c <;> by_cases hg : δ ≤ S.dg m i <;> simp [hn, hxy.symm, hyc, un1, gy, hg] <;> omega
      by_cases h3 : i = c
      · subst h3
        by_cases hn : S.nbr x i <;> by_cases hn' : S.nbr y i <;> by_cases hg : δ ≤ S.dg m i <;>
          by_cases hg' : δ - 1 ≤ S.dg m i <;> simp [hn, hn', hxc.symm, hyc.symm, un3, un4, gc, gc', hg, hg'] <;> omega
      · simp [h1, h2, h3]
    rw [sum_congr rfl e, sum_add_distrib]
    congr 1
    rw [sum_add_distrib, sum_add_distrib, sum_ite_eq' (range m) x, sum_ite_eq' (range m) y, sum_ite_eq' (range m) c]
    simp only [mem_range, bx, by', bc, if_true, inc]
    omega
  have s2 := h.slack
  have hinc : S.inc δ x y c ≤ S.sl := by rw [sum'] at ex; omega
  refine ⟨fun k hk hg => ((ge_iff hk).mp hg).trans_le hinc, inj', edge', trk', ?_, ?_, ?_, ?_, ?_⟩
  · rintro i (hi | rfl)
    · obtain ⟨j, hj⟩ := h.tri i hi; exact ⟨j, Or.inl hj⟩
    · exact ⟨x, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  · rintro i (hi | rfl)
    · exact h.bd i hi
    · exact hcN
  · rintro i (hi | hi)
    · exact Or.inl (h.init i hi)
    · subst hi
      rcases hinit with h1 | h1 | h1
      · exact Or.inl (h.init i h1)
      · omega
      · exact Or.inl h1
  · intro k i hk hi
    rw [dgu i]
    have g0 := h.cnt k i hk hi
    have g1 := h.cnt (k - 1) i ((Nat.sub_le _ _).trans hk) hi
    have g2 := h.cnt (k - 2) i ((Nat.sub_le _ _).trans hk) hi
    show (S.g k i ∨ ((i = x ∧ ¬ S.nbr x c) ∨ (i = y ∧ ¬ S.nbr y c) ∨ (i = c ∧ (¬ S.nbr x c ∨ ¬ S.nbr y c))) ∧
      S.g (k - 1) i ∨ (i = c ∧ ¬ S.nbr x c ∧ ¬ S.nbr y c) ∧ S.g (k - 2) i) ↔ _
    rw [g0, g1, g2]
    by_cases h1 : i = x
    · subst h1
      by_cases hn : S.nbr i c <;> simp [hn, hxy, hxc]; omega
    by_cases h2 : i = y
    · subst h2
      by_cases hn : S.nbr i c <;> simp [hn, hxy.symm, hyc]; omega
    by_cases h3 : i = c
    · subst h3
      by_cases hn : S.nbr x i <;> by_cases hn' : S.nbr y i <;> simp [hn, hn', hxc.symm, hyc.symm] <;> omega
    · simp [h1, h2, h3]
  · rw [sum']
    show S.sl - S.inc δ x y c + _ + _ + _ = _
    omega

/-- **The step.** The third vertex of the triangle on the left of `xy` passes the filter. -/
theorem Holds.step [Fintype V] (hV : Fintype.card V = N) (hd : ∀ v, δ ≤ T.deg v) (hδ : 2 ≤ δ)
    (hs : (∑ v, T.deg v) + 12 ≤ 6 * N) (hm : N ≤ m) (h : Holds T m N δ p S) {x y : ℕ} (hyx : S.q y x) (hxy : ¬ S.q x y) :
    ∃ c, S.adm m N δ (x, y) c ∧ ∃ p', (∀ i, S.u i → p' i = p i) ∧ Holds T m N δ p' (S.upd δ (x, y) c) := by
  classical
  obtain ⟨uy, ux, ayx, _⟩ := h.edge y x hyx
  have axy := T.symm ayx
  by_cases hc : ∃ c, S.u c ∧ p c = T.ap (p x) (p y)
  · obtain ⟨c, uc, ec⟩ := hc
    have ayc : T.adj (p y) (p c) := ec ▸ T.ap_adj axy
    have acx : T.adj (p c) (p x) := ec ▸ T.ap_adj' axy
    obtain ⟨h1, h2⟩ := h.extend hV hd hδ hs hm hyx ec.symm (fun i hi e => h.inj i c hi uc e) (h.bd c uc) (Or.inl uc)
    refine ⟨c, ⟨Or.inl ⟨uc, fun e => T.irr acx (by rw [show c = x from e]), fun e => T.irr ayc (by rw [show c = y from e]),
      fun hq => ?_, fun hq => ?_, ?_⟩, h1⟩, p, fun _ _ => rfl, h2⟩
    · obtain ⟨_, _, _, k, k1, k2, k3, k4⟩ := h.edge y c hq
      have : k = x := h.inj k x k1 ux (by rw [← (h.trk _ _ _ k2).2.2, ec, T.ap_rot axy])
      subst this; exact hxy k4
    · obtain ⟨_, _, _, k, k1, k2, k3, k4⟩ := h.edge c x hq
      have : k = y := h.inj k y k1 uy (by rw [← (h.trk _ _ _ k2).2.2, ec, T.ap_rot' axy])
      subst this; exact hxy k3
    · by_contra hn
      push Not at hn
      obtain ⟨j, j1, j2, j3, j4⟩ := h.shut_nbr hm uc hn acx
      have : j = x := h.inj j x j1 ux j2
      subst this
      obtain ⟨_, _, _, k, k1, k2, k3, k4⟩ := h.edge c j j3
      have : k = y := h.inj k y k1 uy (by rw [← (h.trk _ _ _ k2).2.2, ec, T.ap_rot' axy])
      subst this; exact hxy k3
  · push Not at hc
    -- the first label that is not used
    have hex : ∃ c, ¬ S.u c := ⟨N, fun hu => absurd (h.bd N hu) (lt_irrefl _)⟩
    obtain ⟨c, c1, c2⟩ : ∃ c, ¬ S.u c ∧ ∀ i, i < c → S.u i := ⟨Nat.find hex, Nat.find_spec hex, fun i hi =>
      not_not.mp (Nat.find_min hex hi)⟩
    have hcN : c < N := by
      have hle : ((range c).image p).card = c := by
        rw [card_image_of_injOn, card_range]
        intro i hi j hj e
        exact h.inj i j (c2 i (by simpa using hi)) (c2 j (by simpa using hj)) e
      have hlt : ((range c).image p).card < (univ : Finset V).card := by
        refine card_lt_card (ssubset_univ_iff.mpr fun e => ?_)
        have : T.ap (p x) (p y) ∈ (range c).image p := e ▸ mem_univ _
        obtain ⟨i, hi, e⟩ := mem_image.mp this
        exact hc i (c2 i (by simpa using hi)) e
      rwa [hle, card_univ, hV] at hlt
    let p' := Function.update p c (T.ap (p x) (p y))
    have hp : ∀ i, S.u i → p' i = p i := fun i hi => Function.update_of_ne (by rintro rfl; exact c1 hi) _ _
    have hpc : p' c = T.ap (p x) (p y) := Function.update_self ..
    have h' := h.congr hp
    obtain ⟨h1, h2⟩ := h'.extend hV hd hδ hs hm hyx (by rw [hp x ux, hp y uy, hpc])
      (fun i hi e => absurd (by rw [← hp i hi, e, hpc]) (hc i hi)) hcN
      (Or.inr (by by_cases h0 : c = 0; exact Or.inl h0; exact Or.inr (c2 _ (by omega))))
    exact ⟨c, ⟨Or.inr ⟨c1, (by by_cases h0 : c = 0; exact Or.inl h0; exact Or.inr (c2 _ (by omega))), hcN⟩, h1⟩, p', hp, h2⟩

end CAP.Census.St
