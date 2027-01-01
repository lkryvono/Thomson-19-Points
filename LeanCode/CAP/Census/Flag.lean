module

public import CAP.Census.Step
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Fintype.Prod

/-!
# The first labels of the census

The census starts at a vertex `r 0` of least degree `δ` and labels its neighbours `r 1, …, r δ` in their cyclic order. Among all
vertices of degree `δ`, all their neighbours and the two orientations we choose the start such that the degree of `r 1` is
least, then the sum of the degrees around `r 0`, then a weighted sum of the degrees of `r 2, …, r δ`. `Flagged` collects
what the census uses of this choice, and `exists_flagged` proves that it is possible.
-/

@[expose] public section

namespace CAP.Census

open Finset

variable {V : Type}

/-- The triangulation with the other orientation. -/
def Tri.mirror [Finite V] (T : Tri V) : Tri V where
  adj := T.adj
  symm := T.symm
  irr := T.irr
  ap x y := T.ap y x
  ap_adj h := T.symm (T.ap_adj' (T.symm h))
  ap_rot h := T.ap_rot' (T.symm h)
  star v s hs hc := by
    classical
    have := Fintype.ofFinite V
    refine T.star v s hs fun a ha hva => ?_
    -- the rotation is injective on the finite set of the neighbours in `s`, so it is onto
    let F : Finset V := univ.filter fun a => s a ∧ T.adj v a
    have hF : ∀ a, a ∈ F ↔ s a ∧ T.adj v a := fun a => by simp [F]
    have maps : ∀ a ∈ F, T.ap v a ∈ F := fun a h => by
      rw [hF] at h ⊢
      exact ⟨hc a h.1 h.2, T.symm (T.ap_adj' h.2)⟩
    have inj : Set.InjOn (T.ap v) F := fun a h b h' e => by
      have h1 := T.ap_rot' ((hF a).mp h).2
      have h2 := T.ap_rot' ((hF b).mp h').2
      change T.ap v a = T.ap v b at e
      rw [← h1, e, h2]
    have onto := (Finset.surjOn_of_injOn_of_card_le (T.ap v) maps inj le_rfl) ((hF a).mpr ⟨ha, hva⟩)
    obtain ⟨b, hb, e⟩ := onto
    have h3 := T.ap_rot' ((hF b).mp hb).2
    change T.ap v b = a at e
    rw [e] at h3
    rw [h3]; exact ((hF b).mp hb).1
  conn := T.conn

@[simp] theorem Tri.mirror_deg [Fintype V] (T : Tri V) (v : V) : T.mirror.deg v = T.deg v := rfl

section Star

variable (T : Tri V) (v : V)

/-- The rotation of the neighbours of `v`. -/
def Tri.rot : Equiv.Perm {a : V // T.adj v a} where
  toFun a := ⟨T.ap v a, T.symm (T.ap_adj' a.2)⟩
  invFun a := ⟨T.ap a v, T.ap_adj (T.symm a.2)⟩
  left_inv a := Subtype.ext (T.ap_rot' a.2)
  right_inv a := Subtype.ext (T.ap_rot (T.symm a.2))

theorem Tri.rot_cycle [Fintype V] [DecidablePred (T.adj v)] : (T.rot v).IsCycleOn ((univ : Finset {a : V // T.adj v a}) : Set _) := by
  refine ⟨by rw [coe_univ]; exact Set.bijOn_univ.mpr (T.rot v).bijective, fun a _ b _ => ?_⟩
  have key := T.star v (fun c => ∃ h : T.adj v c, (T.rot v).SameCycle a ⟨c, h⟩) ⟨a, ⟨a.2, .refl _ _⟩, a.2⟩ ?_ b b.2
  · obtain ⟨h, h'⟩ := key; exact h'
  · rintro c ⟨h, h'⟩ _
    refine ⟨T.ap_adj (T.symm h), ?_⟩
    have : (⟨T.ap c v, T.ap_adj (T.symm h)⟩ : {a : V // T.adj v a}) = (T.rot v).symm ⟨c, h⟩ := rfl
    rw [this]
    exact Equiv.Perm.sameCycle_symm_apply_right.mpr h'

theorem Tri.card_star [Fintype V] [DecidablePred (T.adj v)] : (univ : Finset {a : V // T.adj v a}).card = T.deg v := by
  classical
  rw [card_univ, Fintype.card_subtype]
  unfold Tri.deg
  congr!

/-- The neighbours of `v` in their cyclic order, from `w` on. -/
def Tri.seq {w : V} (h : T.adj v w) (k : ℕ) : V := ((T.rot v ^ k) ⟨w, h⟩ : {a : V // T.adj v a})

variable {T v} {w : V} (h : T.adj v w)

theorem Tri.seq_adj (k : ℕ) : T.adj v (T.seq v h k) := ((T.rot v ^ k) ⟨w, h⟩).2

variable (T) in
theorem Tri.seq_zero : T.seq v h 0 = w := rfl

variable (T) in
theorem Tri.seq_succ (k : ℕ) : T.ap v (T.seq v h k) = T.seq v h (k + 1) := by
  unfold Tri.seq
  rw [pow_succ', Equiv.Perm.mul_apply]; rfl

theorem Tri.seq_eq [Fintype V] {i j : ℕ} (hij : i ≤ j) : T.seq v h i = T.seq v h j ↔ T.deg v ∣ j - i := by
  classical
  rw [← T.card_star v, ← (T.rot_cycle v).pow_apply_eq (mem_univ ⟨w, h⟩)]
  unfold Tri.seq
  rw [Subtype.coe_inj, show j = i + (j - i) by omega, pow_add, Equiv.Perm.mul_apply, Equiv.apply_eq_iff_eq,
    show i + (j - i) - i = j - i by omega, eq_comm]

theorem Tri.seq_mod [Fintype V] (k : ℕ) : T.seq v h (k % T.deg v) = T.seq v h k :=
  (T.seq_eq h (Nat.mod_le _ _)).mpr (Nat.dvd_sub_mod k)

theorem Tri.seq_add (i k : ℕ) : T.seq v (T.seq_adj h i) k = T.seq v h (i + k) := by
  unfold Tri.seq
  rw [Nat.add_comm, pow_add, Equiv.Perm.mul_apply]

/-- In the other orientation the order is reversed. -/
theorem Tri.seq_mirror [Fintype V] {i : ℕ} (h' : T.mirror.adj v (T.seq v h i)) : ∀ {k : ℕ}, k ≤ T.deg v →
    T.mirror.seq v h' k = T.seq v h (i + T.deg v - k) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine (T.mirror.seq_zero h').trans ?_
    rw [Nat.sub_zero, T.seq_eq h (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  | succ k ih =>
    intro hk
    refine (T.mirror.seq_succ h' k).symm.trans ?_
    rw [ih (by omega)]
    show T.ap (T.seq v h (i + T.deg v - k)) v = _
    have e := T.ap_rot' (T.seq_adj h (i + T.deg v - (k + 1)))
    rwa [Tri.seq_succ, show i + T.deg v - (k + 1) + 1 = i + T.deg v - k by omega] at e

end Star

open Classical in
/-- The sum of the degrees around a vertex. -/
noncomputable def Tri.around [Fintype V] (T : Tri V) (v : V) : ℕ := ∑ u ∈ univ.filter (T.adj v), T.deg u

theorem Tri.sum_seq [Fintype V] (T : Tri V) {v w : V} (h : T.adj v w) :
    ∑ k ∈ range (T.deg v), T.deg (T.seq v h k) = T.around v := by
  classical
  unfold Tri.around
  have inj : Set.InjOn (T.seq v h) (range (T.deg v)) := by
    have key : ∀ i j, i ≤ j → j < T.deg v → T.seq v h i = T.seq v h j → i = j := fun i j hij hj e => by
      have := Nat.eq_zero_of_dvd_of_lt ((T.seq_eq h hij).mp e) (by omega)
      omega
    intro i hi j hj e
    simp only [coe_range, Set.mem_Iio] at hi hj
    rcases Nat.le_total i j with hij | hij
    · exact key i j hij hj e
    · exact (key j i hij hi e.symm).symm
  have img : (range (T.deg v)).image (T.seq v h) = univ.filter (T.adj v) := by
    refine eq_of_subset_of_card_le (fun a ha => ?_) ?_
    · obtain ⟨k, _, rfl⟩ := mem_image.mp ha
      exact mem_filter.mpr ⟨mem_univ _, T.seq_adj h k⟩
    · rw [card_image_of_injOn inj, card_range]
      unfold Tri.deg
      exact le_of_eq (by congr!)
  rw [← img, sum_image inj]

/-- The weighted sum of the numbers at the labels `2, …, δ`, or after a rotation or reflection of the star. -/
def wnum (δ : ℕ) (dg : ℕ → ℕ) (r : ℕ) (up : Bool) : ℕ :=
  Nat.rec 0 (fun k s => 10 * s + dg (1 + (cond up (r + (k + 1)) (r + δ - (k + 1))) % δ)) (δ - 1)

theorem wnum_congr {δ : ℕ} {f g : ℕ → ℕ} {r r' : ℕ} {up up' : Bool}
    (h : ∀ k, k + 1 < δ → f (1 + (cond up (r + (k + 1)) (r + δ - (k + 1))) % δ) = g (1 + (cond up' (r' + (k + 1)) (r' + δ - (k + 1))) % δ)) :
    wnum δ f r up = wnum δ g r' up' := by
  unfold wnum
  have : ∀ n, n ≤ δ - 1 → (Nat.rec 0 (fun k s => 10 * s + f (1 + (cond up (r + (k + 1)) (r + δ - (k + 1))) % δ)) n : ℕ) =
      Nat.rec 0 (fun k s => 10 * s + g (1 + (cond up' (r' + (k + 1)) (r' + δ - (k + 1))) % δ)) n := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih => intro hn; show 10 * _ + _ = 10 * _ + _; rw [ih (by omega), h n (by omega)]
  exact this _ le_rfl

/-- What the census uses of the first labels. -/
structure Flagged [Fintype V] (T : Tri V) (N δ : ℕ) (r : ℕ → V) : Prop where
  card : Fintype.card V = N
  deg : ∀ v, δ ≤ T.deg v
  sum : (∑ v, T.deg v) + 12 ≤ 6 * N
  deg0 : T.deg (r 0) = δ
  inj : ∀ i j, i ≤ δ → j ≤ δ → r i = r j → i = j
  adj : ∀ k, k < δ → T.adj (r 0) (r (k + 1))
  ap : ∀ k, k < δ → T.ap (r 0) (r (k + 1)) = r ((k + 1) % δ + 1)
  least : ∀ v w, T.deg v = δ → T.adj v w → T.deg (r 1) ≤ T.deg w
  sums : ∀ v w, T.deg v = δ → T.adj v w → T.deg w ≤ T.deg (r 1) →
    ∑ k ∈ range δ, T.deg (r (k + 1)) ≤ T.around v
  wgt : ∀ s up, s < δ → T.deg (r (1 + s)) ≤ T.deg (r 1) → wnum δ (fun i => T.deg (r i)) 0 true ≤ wnum δ (fun i => T.deg (r i)) s up

open Classical in
/-- The start of the census can be chosen such that it is least in the order of the degrees, for the triangulation or for its mirror image. -/
theorem exists_flagged [Fintype V] (T : Tri V) {N δ : ℕ} (hc : Fintype.card V = N) (hd : ∀ v, δ ≤ T.deg v)
    (hs : (∑ v, T.deg v) + 12 ≤ 6 * N) (h3 : 3 ≤ δ) {v0 : V} (h0 : T.deg v0 = δ) :
    ∃ T' : Tri V, (T' = T ∨ T' = T.mirror) ∧ ∃ r, Flagged T' N δ r := by
  let To : Bool → Tri V := fun b => cond b T T.mirror
  have To_adj : ∀ b, (To b).adj = T.adj := fun b => by cases b <;> rfl
  have To_deg : ∀ b v, (To b).deg v = T.deg v := fun b v => by cases b <;> rfl
  have To_ar : ∀ b v, (To b).around v = T.around v := fun b v => by cases b <;> rfl
  have To_not : ∀ b, To (!b) = (To b).mirror := fun b => by cases b <;> rfl
  let W : Tri V → V → V → ℕ := fun U v w => if h : U.adj v w then wnum δ (fun i => U.deg (U.seq v h (i - 1))) 0 true else 0
  let F : Finset (Bool × V × V) := univ.filter fun f => T.adj f.2.1 f.2.2 ∧ T.deg f.2.1 = δ
  let Φ : Bool × V × V → ℕ ×ₗ (ℕ ×ₗ ℕ) := fun f => toLex (T.deg f.2.2, toLex (T.around f.2.1, W (To f.1) f.2.1 f.2.2))
  have hne : F.Nonempty := by
    have : 0 < T.deg v0 := by omega
    obtain ⟨w, hw⟩ := card_pos.mp this
    exact ⟨(true, v0, w), mem_filter.mpr ⟨mem_univ _, by simpa using hw, h0⟩⟩
  obtain ⟨⟨b, v, w⟩, hf, hmin⟩ := exists_min_image F Φ hne
  obtain ⟨hvw, hv⟩ := (mem_filter.mp hf).2
  change T.adj v w at hvw
  change T.deg v = δ at hv
  have h : (To b).adj v w := by rw [To_adj]; exact hvw
  have dv : (To b).deg v = δ := (To_deg b v).trans hv
  have min1 : ∀ b' v' w', T.adj v' w' → T.deg v' = δ → T.deg w < T.deg w' ∨ T.deg w = T.deg w' ∧
      (T.around v < T.around v' ∨ T.around v = T.around v' ∧ W (To b) v w ≤ W (To b') v' w') := by
    intro b' v' w' h1 h2
    have := hmin (b', v', w') (mem_filter.mpr ⟨mem_univ _, h1, h2⟩)
    simpa only [Φ, Prod.Lex.toLex_le_toLex] using this
  have hseq : ∀ i j, i < δ → j < δ → (To b).seq v h i = (To b).seq v h j → i = j := by
    have key : ∀ i j, i ≤ j → j < δ → (To b).seq v h i = (To b).seq v h j → i = j := fun i j hij hj e => by
      have := Nat.eq_zero_of_dvd_of_lt (((To b).seq_eq h hij).mp e) (by omega)
      omega
    intro i j hi hj e
    rcases Nat.le_total i j with hij | hij
    · exact key i j hij hj e
    · exact (key j i hij hi e.symm).symm
  let r : ℕ → V := fun i => if i = 0 then v else (To b).seq v h (i - 1)
  have r0 : r 0 = v := rfl
  have r1 : ∀ k, r (k + 1) = (To b).seq v h k := fun k => by simp [r]
  have rW : W (To b) v w = wnum δ (fun i => (To b).deg (r i)) 0 true := by
    simp only [W, h, dif_pos]
    refine wnum_congr fun k _ => ?_
    simp only [cond_true]
    rw [Nat.add_comm 1, r1, Nat.add_sub_cancel]
  refine ⟨To b, (by cases b <;> simp [To]), r, hc, fun u => (To_deg b u).symm ▸ hd u, ?_, dv, ?_, fun k hk => ?_, fun k hk => ?_,
    fun v' w' h1 h2 => ?_, fun v' w' h1 h2 h4 => ?_, fun s up hs' h1 => ?_⟩
  · simpa only [To_deg] using hs
  · intro i j hi hj e
    rcases Nat.eq_zero_or_pos i with hi0 | hi0 <;> rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · omega
    · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [hi0, r0, r1] at e
      exact absurd e ((To b).irr ((To b).seq_adj h j))
    · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rw [hj0, r0, r1] at e
      exact absurd e.symm ((To b).irr ((To b).seq_adj h i))
    · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [r1, r1] at e
      rw [hseq i j (by omega) (by omega) e]
  · rw [r0, r1]; exact (To b).seq_adj h k
  · rw [r0, r1, r1, (To b).seq_succ, ← (To b).seq_mod h (k + 1), dv]
  · rw [r1, Tri.seq_zero, To_deg, To_deg]
    rw [To_deg] at h1; rw [To_adj] at h2
    rcases min1 true v' w' h2 h1 with h3 | ⟨h3, _⟩ <;> omega
  · rw [r1, Tri.seq_zero, To_deg, To_deg] at h4
    rw [To_deg] at h1; rw [To_adj] at h2
    have e : ∑ k ∈ range δ, (To b).deg (r (k + 1)) = T.around v := by
      rw [← To_ar b v, ← (To b).sum_seq h, dv]
      exact sum_congr rfl fun k _ => by rw [r1]
    rw [e, To_ar]
    rcases min1 true v' w' h2 h1 with h3 | ⟨_, h3 | ⟨h3, _⟩⟩ <;> omega
  · rw [Nat.add_comm 1 s, r1, r1, Tri.seq_zero, To_deg, To_deg] at h1
    have h2 := (To b).seq_adj h s
    have h3 : T.adj v ((To b).seq v h s) := by rw [To_adj] at h2; exact h2
    rw [← rW]
    cases up with
    | true =>
      have := min1 b v _ h3 hv
      have e : W (To b) v ((To b).seq v h s) = wnum δ (fun i => (To b).deg (r i)) s true := by
        simp only [W, h2, dif_pos]
        refine wnum_congr fun k hk => ?_
        simp only [cond_true]
        rw [Nat.add_comm 1, Nat.add_sub_cancel, Nat.add_comm 1, r1, Tri.seq_add, Nat.zero_add, Nat.mod_eq_of_lt hk, ← dv,
          (To b).seq_mod]
      rw [← e]; omega
    | false =>
      have := min1 (!b) v _ h3 hv
      have h4 : (To !b).adj v ((To b).seq v h s) := by rw [To_not]; exact h2
      have e : W (To !b) v ((To b).seq v h s) = wnum δ (fun i => (To b).deg (r i)) s false := by
        rw [To_not] at h4 ⊢
        simp only [W, h4, dif_pos]
        refine wnum_congr fun k hk => ?_
        simp only [cond_true, cond_false]
        rw [Nat.add_comm 1, Nat.add_sub_cancel, Nat.add_comm 1, r1, Nat.zero_add, Nat.mod_eq_of_lt hk,
          (To b).seq_mirror h h4 (by omega), ← dv, (To b).seq_mod]
        rfl
      rw [← e]; omega

end CAP.Census
