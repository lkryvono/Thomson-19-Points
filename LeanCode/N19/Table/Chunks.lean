import N19.Table.Path

/-! # From the tests of a table to its statement

The types of a table are tested in parts of 34 types. `lvs` lists the leaves of the decision tree with their codes, and `eqT` compares this list with the list of the types. -/
noncomputable section
namespace N19.Lab
open Finset CAP.Face CAP.Face.K CaseGeometry N19.Hull CAP.Census CAP.Slice
attribute [local irreducible] CAP.Face.pk

/-- the leaves of a tree of the depth `n` with their codes; a leaf at another depth has a code that is not allowed -/
def lvs : Mx → ℕ → ℕ → List (ℕ × ℕ)
  | .no, _, _ => []
  | .lf b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13, 0, p => [(p, bv [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13])]
  | .lf .., _ + 1, _ => [(1000000000, 0)]
  | .nd _ _, 0, _ => [(1000000000, 0)]
  | .nd l r, n + 1, p => lvs l n (2 * p) ++ lvs r n (2 * p + 1)
/-- the code of a list of bits, the highest one first -/
def cd (p : ℕ) (l : List Bool) : ℕ := l.foldl (fun p b => 2 * p + b.toNat) p
theorem lvs_nd (l r : Mx) (n p : ℕ) : lvs (.nd l r) (n + 1) p = lvs l n (2 * p) ++ lvs r n (2 * p + 1) := rfl
theorem lvs_mem (t : Mx) : ∀ (l : List Bool) (p : ℕ), (∀ x ∈ lvs t l.length p, x.1 < 1000000000) → look t l ≠ 0 → (cd p l, look t l) ∈ lvs t l.length p := by
  induction t with
  | no => intro l p _ h; exact absurd rfl h
  | lf b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 =>
    intro l p h _
    cases l with
    | nil => exact List.mem_singleton.mpr rfl
    | cons b l => exact absurd (h (1000000000, 0) (List.mem_singleton.mpr rfl)) (lt_irrefl _)
  | nd l r il ir =>
    intro bs p h h0
    cases bs with
    | nil => exact absurd rfl h0
    | cons b bs =>
      rw [List.length_cons, lvs_nd] at h ⊢
      have e : look (.nd l r) (b :: bs) = bif b then look r bs else look l bs := rfl
      have c : cd p (b :: bs) = cd (2 * p + b.toNat) bs := rfl
      rw [e] at h0 ⊢
      rw [c]
      cases b
      · exact List.mem_append_left _ (il bs _ (fun x hx => h x (List.mem_append_left _ hx)) h0)
      · exact List.mem_append_right _ (ir bs _ (fun x hx => h x (List.mem_append_right _ hx)) h0)
theorem cd_b6 : ∀ κ < 64, ∀ p, cd p (b6 κ) = 64 * p + κ := by
  have h : ∀ κ < 64, 32 * (κ.testBit 5).toNat + 16 * (κ.testBit 4).toNat + 8 * (κ.testBit 3).toNat + 4 * (κ.testBit 2).toNat + 2 * (κ.testBit 1).toNat + (κ.testBit 0).toNat = κ := by decide
  intro κ hκ p
  have := h κ hκ
  unfold cd b6
  simp only [List.foldl]; omega
theorem cd_append (p : ℕ) (a b : List Bool) : cd p (a ++ b) = cd (cd p a) b := List.foldl_append ..

/-- the first list is the beginning of the second one, with the codes of the types; `K`: the constants of the types -/
def eqT : List (ℕ × ℕ) → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: l, t :: ts => (Nat.beq a.1 (4096 * t.1 + (64 * t.2.1 + t.2.2.1)) && Nat.beq a.2 t.2.2.2) && ((Nat.blt t.1 64 && (Nat.blt t.2.1 64 && Nat.blt t.2.2.1 64)) && eqT l ts)
theorem eqT_mem : ∀ {l : List (ℕ × ℕ)} {ts : List (ℕ × ℕ × ℕ × ℕ)}, eqT l ts = true → ∀ a ∈ l, a.1 < 1000000000 ∧ ∃ t ∈ ts, (t.1 < 64 ∧ t.2.1 < 64 ∧ t.2.2.1 < 64) ∧ a.1 = 4096 * t.1 + (64 * t.2.1 + t.2.2.1) ∧ a.2 = t.2.2.2 := by
  intro l
  induction l with
  | nil => intro ts _ a h; exact absurd h List.not_mem_nil
  | cons a l ih =>
    intro ts h x hx
    cases ts with
    | nil => cases h
    | cons t ts =>
      have h : ((Nat.beq a.1 (4096 * t.1 + (64 * t.2.1 + t.2.2.1)) && Nat.beq a.2 t.2.2.2) && ((Nat.blt t.1 64 && (Nat.blt t.2.1 64 && Nat.blt t.2.2.1 64)) && eqT l ts)) = true := h
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨h1, h2⟩, ⟨h3, h4, h5⟩, h6⟩ := h
      have h1 := Nat.eq_of_beq_eq_true h1
      have h3 : t.1 < 64 := Nat.le_of_ble_eq_true h3
      have h4 : t.2.1 < 64 := Nat.le_of_ble_eq_true h4
      have h5 : t.2.2.1 < 64 := Nat.le_of_ble_eq_true h5
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨by omega, t, List.mem_cons_self .., ⟨h3, h4, h5⟩, h1, Nat.eq_of_beq_eq_true h2⟩
      · obtain ⟨b1, t', b2, b3⟩ := ih h6 x hx
        exact ⟨b1, t', List.mem_cons_of_mem _ b2, b3⟩

/-- the constants of a part of the types belong to their values -/
def okC (K0 : ℕ) (c : List (ℕ × ℕ × ℕ × ℕ) × ℕ) : Bool := Nat.beq c.1.length 34 && allN 34 fun i => Nat.ble (ln c.2 i) (K0 + 8192 * (c.1.getD i (0, 0, 0, 0)).2.2.2)
/-- a table passes its tests -/
structure Chunks (q : Cq) (t : Mx) (l : Lq) (K0 : ℕ) (cs : List (List (ℕ × ℕ × ℕ × ℕ) × ℕ)) : Prop where
  leaf : ∀ c ∈ cs, leafF q (hqOf (hdT c.1)) [] 0 (50 * ((256 ^ 51 - 1) / 255)) (lqT l 0 c.2) = true
  ok : ∀ c ∈ cs, okC K0 c = true
  tree : eqT (lvs t 18 0) (cs.map Prod.fst).flatten = true
  ne : cs ≠ []
theorem all50 : ∀ e < 51, l8 (50 * ((256 ^ 51 - 1) / 255)) e = 50 := by decide +kernel

variable {far n' : ℕ} {L : List CAP.Face.K.Nd} {R : List Row} {hats : List ℕ} {p : ℕ → ℝ} {o1 o2 oc : ℕ} {q : Cq} {t u : Mx} {l : Lq} {K0 : ℕ}
theorem tbl_of (P : CqP leg 180960000 far n' L R hats p 240 o1 o2 oc q) (p0 : p 0 ≤ -1) (p1 : conp% ≤ p n') (T : TabP 240 l) {cs : List (List (ℕ × ℕ × ℕ × ℕ) × ℕ)} (C : Chunks q t l K0 cs)
    (lbl : ∀ x < 16, look u (b4 x) = 0 ∨ 6908435304716 * ln l.d x + 137438953472 ≤ look u (b4 x) * 137438953472) : Tbl L hats oc t u l K0 where
  tab := T
  lbl x hx v hv h0 := by have := (lbl x hx).resolve_left (by rw [hv]; exact h0); rwa [hv] at this
  out x h0 h1 := by
    obtain ⟨c, cs', rfl⟩ := List.exists_cons_of_ne_nil C.ne
    have m : c ∈ c :: cs' := List.mem_cons_self ..
    have o := C.ok c m
    unfold okC at o
    rw [Bool.and_eq_true] at o
    exact part_outer P T (Nat.eq_of_beq_eq_true o.1) (C.leaf c m) x (p0.trans h0) (h1.trans p1)
  ty κ1 h1 κ2 h2 κ3 h3 v hv v0 := by
    have len : (b6 κ1 ++ (b6 κ2 ++ b6 κ3)).length = 18 := rfl
    have mem := lvs_mem t (b6 κ1 ++ (b6 κ2 ++ b6 κ3)) 0 (fun x hx => (eqT_mem C.tree x (by rw [len] at hx; exact hx)).1) (by rw [hv]; exact v0)
    rw [len, hv, cd_append, cd_append, cd_b6 κ1 h1, cd_b6 κ2 h2, cd_b6 κ3 h3] at mem
    obtain ⟨-, ⟨a1, a2, a3, a4⟩, ht, ⟨l1, l2, l3⟩, e1, e2⟩ := eqT_mem C.tree _ mem
    simp only at l1 l2 l3 e1 e2
    obtain ⟨rfl, rfl, rfl⟩ : κ1 = a1 ∧ κ2 = a2 ∧ κ3 = a3 := by omega
    subst e2
    obtain ⟨c', hc', ht'⟩ := List.mem_flatten.mp ht
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    have o := C.ok c hc
    unfold okC at o
    rw [Bool.and_eq_true] at o
    have lc := Nat.eq_of_beq_eq_true o.1
    obtain ⟨i, hi, gi⟩ := List.getElem_of_mem ht'
    have gd : c.1.getD i (0, 0, 0, 0) = (κ1, κ2, κ3, v) := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, gi]; rfl
    have k := Nat.le_of_ble_eq_true (allN_iff.mp o.2 i (by omega))
    rw [gd] at k
    simp only at k
    have pt := part_types P T lc all50 (C.leaf c hc) i (by omega) κ1 κ2 κ3 v gd
    have le : vb K0 v ≤ ((2147483648 - ln c.2 i : ℕ) : ℝ) / 2 ^ 26 := by
      unfold vb
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have k' : (ln c.2 i : ℝ) ≤ K0 + 8192 * v := by exact_mod_cast k
      have : (2147483648 : ℝ) - ln c.2 i ≤ ((2147483648 - ln c.2 i : ℕ) : ℝ) := by
        rcases le_total (ln c.2 i) 2147483648 with h | h
        · rw [Nat.cast_sub h]; norm_num
        · have : (2147483648 : ℝ) ≤ ln c.2 i := by exact_mod_cast h
          rw [Nat.sub_eq_zero_of_le h]; push_cast; linarith
      linarith
    rcases pt with h | h | h
    · exact .inl (h.mono le)
    · exact .inr (.inl (h.mono le))
    · exact .inr (.inr (h.mono le))
end N19.Lab
