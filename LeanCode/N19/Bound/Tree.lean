import N19.Bound.Tight
import CAP.Face.CutKernel

/-! # Trees over the ranges of the edges, in one test -/
noncomputable section
namespace N19.Hull
open Finset CAP.Face CAP.Face.K CaseGeometry
open scoped RealInnerProductSpace

variable {T : List Nd}
theorem beqE {a b : ℕ} : Nat.beq a b = true ↔ a = b := ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

/-- the automorphisms `G` of a triangulation, for a property `N` that is invariant under them -/
def AutsP (h : Hd) (N : Config → Equiv.Perm Label → Prop) (G : List (List ℕ)) : Prop :=
  ∀ g < G.length, ∃ a : Aut h, a.g = G.getD g [] ∧ ∀ Y σ, N Y (a.p.symm.trans σ) → N Y σ

theorem box_empty {h : Hd} {lo : ℕ} {Y : Config} {σ : Equiv.Perm Label} (b : InBox T h lo 0 Y σ) : False := by
  obtain ⟨i, -, q, -⟩ := b 0 (by norm_num)
  rw [show l8 0 0 = 0 from rfl] at q; omega
/-- **A tree that passes the test closes its box** if its certificates treat their boxes. -/
theorem trK_sound {h : Hd} {N : Config → Equiv.Perm Label → Prop} {G : List (List ℕ)} (hG : AutsP h N G) : ∀ {t : Tr} {env : List (ℕ × ℕ)} {lo hi : ℕ}
    {f : List (ℕ × ℕ × ℕ × ℕ) → Bool} {Bs : List (ℕ × ℕ × ℕ × ℕ)}, trK G t env lo hi f Bs = true → (∀ b ∈ env, Shut T h N b.1 b.2) → (∀ b ∈ Bs, Red T h N b.1 b.2.1 b.2.2.1 b.2.2.2) →
    Shut T h N lo hi ∧ ∃ Bs', f Bs' = true ∧ ∀ b ∈ Bs', Red T h N b.1 b.2.1 b.2.2.1 b.2.2.2 := by
  intro t
  induction t with
  | leaf =>
    intro env lo hi f Bs h1 _ h3
    cases Bs with
    | nil => exact absurd h1 Bool.false_ne_true
    | cons b Bs =>
      have h4 : (Nat.beq b.1 lo && (Nat.beq b.2.1 hi && (Nat.beq b.2.2.2 0 && f Bs))) = true := h1
      simp only [Bool.and_eq_true, beqE] at h4
      obtain ⟨e1, e2, e3, h5⟩ := h4
      have r := h3 b (by simp)
      rw [e1, e2, e3] at r
      exact ⟨r.shut fun Y hY A σ hσ b => (box_empty b).elim, Bs, h5, fun c hc => h3 c (by simp [hc])⟩
  | tig a ia =>
    intro env lo hi f Bs h1 h2 h3
    cases Bs with
    | nil => exact absurd h1 Bool.false_ne_true
    | cons b Bs =>
      have h4 : (Nat.beq b.1 lo && (Nat.beq b.2.1 hi && trK G a env b.2.2.1 b.2.2.2 f Bs)) = true := h1
      simp only [Bool.and_eq_true, beqE] at h4
      obtain ⟨e1, e2, h5⟩ := h4
      have r := h3 b (by simp)
      rw [e1, e2] at r
      obtain ⟨s, z⟩ := ia h5 h2 fun c hc => h3 c (by simp [hc])
      exact ⟨r.shut s, z⟩
  | cut e c a b ia ib =>
    intro env lo hi f Bs h1 h2 h3
    have h1 : (Nat.blt c 255 && frc (set8 hi e (c + 1)) fun hi' => frc (set8 lo e c) fun lo' => trK G a env lo hi' (fun Bs' => trK G b ((lo, hi') :: env) lo' hi f Bs') Bs) = true := h1
    simp only [Bool.and_eq_true, frc_eq] at h1
    obtain ⟨hc, h1⟩ := h1
    obtain ⟨s1, Bs', h4, h5⟩ := ia h1 h2 h3
    obtain ⟨s2, h6⟩ := ib h4 (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact s1
      · exact h2 x hx) h5
    exact ⟨s1.cut s2 (Nat.le_of_ble_eq_true hc) rfl rfl, h6⟩
  | mir g k =>
    intro env lo hi f Bs h1 h2 h3
    have h1 : ((Nat.blt g G.length && Nat.blt k env.length) && (inK 51 (G.getD g []) lo hi (env.getD k (0, 0)).1 (env.getD k (0, 0)).2 && f Bs)) = true := h1
    simp only [Bool.and_eq_true] at h1
    obtain ⟨⟨g1, k1⟩, h4, h5⟩ := h1
    have g1 : g < G.length := Nat.le_of_ble_eq_true g1
    have k1 : k < env.length := Nat.le_of_ble_eq_true k1
    obtain ⟨a, e, inv⟩ := hG g g1
    refine ⟨Shut.image a inv (h2 (env.getD k (0, 0)) (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k1]; exact List.getElem_mem k1)) (by rw [e]; exact h4), Bs, h5, h3⟩

/-! ### Automorphisms from the test -/
theorem sl_mem {m : List ℕ} {i : ℕ} (h : i < m.length) : sl m i = m[i] := by
  unfold sl; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
theorem sl_inj {m : List ℕ} (h : m.Nodup) {i j : ℕ} (hi : i < m.length) (hj : j < m.length) (e : sl m i = sl m j) : i = j := by
  rw [sl_mem hi, sl_mem hj] at e
  exact (List.Nodup.getElem_inj_iff h).mp e
theorem srt_cases (a b : ℕ) : (srt a b = (a, b) ∧ a ≤ b) ∨ (srt a b = (b, a) ∧ b < a) := by
  unfold srt
  cases h : Nat.ble a b
  · exact .inr ⟨rfl, by by_contra c; exact absurd (Nat.ble_eq_true_of_le (Nat.not_lt.mp c)) (by rw [h]; exact Bool.false_ne_true)⟩
  · exact .inl ⟨rfl, Nat.le_of_ble_eq_true h⟩

/-- the permutation of the points -/
def permOf (m : List ℕ) (h1 : ∀ i < 19, sl m i < 19) (h2 : m.Nodup) (h3 : m.length = 19) : Equiv.Perm Label :=
  Equiv.ofBijective (fun i => ⟨sl m i.val, h1 _ i.isLt⟩) (Finite.injective_iff_bijective.mp fun i j e => Fin.ext (sl_inj h2 (by omega) (by omega) (congrArg Fin.val e)))

theorem autK_sound {h : Hd} (H : HdP h) {m g : List ℕ} (t : autK h.E m g = true) : ∃ a : Aut h, a.g = g ∧ ∀ i : Label, (a.p i).val = sl m i.val := by
  unfold autK at t
  simp only [band_iff, beqE] at t
  obtain ⟨⟨t1, t2, t3⟩, ⟨t4, t5⟩, t6⟩ := t
  have m1 : ∀ i < 19, sl m i < 19 := fun i hi => Nat.le_of_ble_eq_true (allN_iff.mp t1 i hi)
  have m2 := (nodK_sound t2).1
  have g2 := (nodK_sound t4).1
  let p := permOf m m1 m2 t3
  have pv : ∀ i : Label, (p i).val = sl m i.val := fun i => rfl
  have q : ∀ e < 51, sl g e < 51 ∧ h.E.getD (sl g e) (0, 0) = srt (sl m (h.E.getD e (0, 0)).1) (sl m (h.E.getD e (0, 0)).2) := fun e he => by
    have := allN_iff.mp t6 e he
    rw [band_iff] at this
    obtain ⟨a, b⟩ := this
    unfold bpr at b
    rw [band_iff, beqE, beqE] at b
    exact ⟨Nat.le_of_ble_eq_true a, (Prod.ext b.1 b.2).symm⟩
  have mE : ∀ e < 51, h.E.getD e (0, 0) ∈ h.E := fun e he => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [H.lE]; exact he)]; exact List.getElem_mem _
  have onto : ∀ q < 51, ∃ e < 51, sl g e = q := by
    have inj : Function.Injective fun e : Fin 51 => (⟨sl g e.val, (q e.val e.isLt).1⟩ : Fin 51) := fun i j e =>
      Fin.ext (sl_inj g2 (by omega) (by omega) (congrArg Fin.val e))
    intro x hx
    obtain ⟨e, he⟩ := (Finite.injective_iff_surjective.mp inj) ⟨x, hx⟩
    exact ⟨e.val, e.isLt, congrArg Fin.val he⟩
  have edge : ∀ e < 51, Jn (h.E.getD (sl g e) (0, 0)).1 (h.E.getD (sl g e) (0, 0)).2 (p (Fin.ofNat 19 (h.E.getD e (0, 0)).1)).val (p (Fin.ofNat 19 (h.E.getD e (0, 0)).2)).val := fun e he => by
    obtain ⟨-, b⟩ := q e he
    have o := H.E _ (mE e he)
    rw [pv, pv, ofNat_val (by omega), ofNat_val (by omega), b]
    rcases srt_cases (sl m (h.E.getD e (0, 0)).1) (sl m (h.E.getD e (0, 0)).2) with ⟨c, -⟩ | ⟨c, -⟩ <;> rw [c]
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
  have fwd : ∀ i j, adjL h i j = true → adjL h (p i) (p j) = true := fun i j a => by
    obtain ⟨x, hx, jn⟩ := adjL_iff.mp a
    obtain ⟨e, he, rfl⟩ := List.getElem_of_mem hx
    rw [H.lE] at he
    have ge : h.E.getD e (0, 0) = h.E[e] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [H.lE]; exact he)]; rfl
    refine adjL_iff.mpr ⟨_, mE _ (q e he).1, ?_⟩
    have := edge e he
    rw [ge] at this
    rcases jn with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · rw [a1, a2] at this
      rwa [show Fin.ofNat 19 i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt), show Fin.ofNat 19 j.val = j from Fin.ext (Nat.mod_eq_of_lt j.isLt)] at this
    · rw [a1, a2] at this
      rw [show Fin.ofNat 19 i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt), show Fin.ofNat 19 j.val = j from Fin.ext (Nat.mod_eq_of_lt j.isLt)] at this
      exact jn_symm.mp this
  refine ⟨⟨p, g, fun i j => ?_, fun e he => (q e he).1, edge, onto⟩, rfl, pv⟩
  -- an edge of the image comes from an edge
  cases c : adjL h i j
  · by_contra k
    have k : adjL h (p i) (p j) = true := by rwa [Bool.not_eq_false] at k
    obtain ⟨x, hx, jn⟩ := adjL_iff.mp k
    obtain ⟨e', he', rfl⟩ := List.getElem_of_mem hx
    rw [H.lE] at he'
    obtain ⟨e, he, ee⟩ := onto e' he'
    have ge : h.E.getD e' (0, 0) = h.E[e'] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [H.lE]; exact he')]; rfl
    have ed := edge e he
    rw [ee, ge] at ed
    have o := H.E _ (mE e he)
    have key : adjL h i j = true := by
      refine adjL_iff.mpr ⟨_, mE e he, ?_⟩
      have inj : ∀ a b : Label, (p a).val = (p b).val → a = b := fun a b h => p.injective (Fin.ext h)
      have v1 : (Fin.ofNat 19 (h.E.getD e (0, 0)).1 : Label).val = (h.E.getD e (0, 0)).1 := ofNat_val (by omega)
      have v2 : (Fin.ofNat 19 (h.E.getD e (0, 0)).2 : Label).val = (h.E.getD e (0, 0)).2 := ofNat_val (by omega)
      rcases jn with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases ed with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;> rw [a1] at b1 <;> rw [a2] at b2
      · exact .inl ⟨by rw [← v1, ← inj _ _ b1], by rw [← v2, ← inj _ _ b2]⟩
      · exact .inr ⟨by rw [← v1, ← inj _ _ b2], by rw [← v2, ← inj _ _ b1]⟩
      · exact .inr ⟨by rw [← v1, ← inj _ _ b1], by rw [← v2, ← inj _ _ b2]⟩
      · exact .inl ⟨by rw [← v1, ← inj _ _ b2], by rw [← v2, ← inj _ _ b1]⟩
    rw [c] at key; exact Bool.false_ne_true key
  · exact fwd i j c

/-! ### The whole range -/
/-- a product between the first and the last node lies in a cell -/
theorem inR_all {L : List Nd} (hn : 1 < L.length) {x : ℝ} (h0 : pt L 0 ≤ x) (h1 : x ≤ pt L (L.length - 1)) : InR L 0 L.length x := by
  obtain ⟨i, hi, hx⟩ := grid_cell (p := pt L) (n := L.length - 1) (by omega) h0 h1
  exact ⟨i, Nat.zero_le _, by omega, hx⟩
/-- the products of the edges of a minimizer -/
theorem edge_range (K : Known) {Y : Config} (hY : minimizes Y) (A : Faceted Y) {i j : Label} (h : adjacent A.mask i j = true) :
    2 * cap% ^ 2 - 1 ≤ product Y i j ∧ product Y i j ≤ (2 - sep% ^ 2) / 2 := by
  have un := hY.1.2
  have ne : i ≠ j := fun e => by subst e; rw [A.mask_loop] at h; exact Bool.false_ne_true h
  have q : chord Y i j ^ 2 = 2 - 2 * product Y i j := chord_sq un i j
  have lo := (K.h07 Y hY).2 i j ne
  have cap := K.h19 Y hY
  refine ⟨(edge_inner A hY.1 cap (K.h15 Y hY A) (by norm_num) cap h).le, ?_⟩
  nlinarith

/-- **A tree with the root `[0, 50)` treats all minimizers with this hull.** -/
theorem closed_of (K : Known) {L : List Nd} (len : L.length = 50) (x0 : pt L 0 ≤ 2 * cap% ^ 2 - 1) (x1 : (2 - sep% ^ 2) / 2 ≤ pt L 49) {h : Hd} (H : HdP h)
    {N : Config → Equiv.Perm Label → Prop} {hi : ℕ} (hhi : allN 51 (fun e => Nat.beq (l8 hi e) 50) = true) (s : Shut L h N 0 hi) :
    ∀ Y, minimizes Y → ∀ (A : Faceted Y) (σ : Equiv.Perm Label), HasHull A h σ → N Y σ := by
  intro Y hY A σ hσ
  refine s Y hY A σ hσ fun e he => ?_
  have mE : h.E.getD e (0, 0) ∈ h.E := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [H.lE]; exact he)]; exact List.getElem_mem _
  have o := H.E _ mE
  have ad : adjacent A.mask (lb σ (h.E.getD e (0, 0)).1) (lb σ (h.E.getD e (0, 0)).2) = true := by
    unfold lb
    rw [hσ]
    exact adjL_iff.mpr ⟨_, mE, .inl ⟨(ofNat_val (by omega)).symm, (ofNat_val (by omega)).symm⟩⟩
  obtain ⟨r0, r1⟩ := edge_range K hY A ad
  have := inR_all (L := L) (by omega) (x0.trans r0) (by rw [len]; exact r1.trans x1)
  rw [beqE.mp (allN_iff.mp hhi e he), show l8 0 e = 0 by unfold l8; simp]
  rwa [len] at this
end N19.Hull
