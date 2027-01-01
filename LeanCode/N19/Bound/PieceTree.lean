import N19.Bound.PieceMain
import CAP.Face.TreeKernel

/-! # Triangulations, leaves and trees

`Shut h lo hi`: no minimizer has the hull `h` and edges with products in the ranges `lo, hi`. A leaf certificate proves such a statement, two
statements join along an edge, and a statement holds for the images under the automorphisms of the triangulation. -/
noncomputable section
namespace N19.Hull
open Finset CAP.Face CAP.Face.K CaseGeometry

/-! ### Lists of different numbers -/
theorem nodK_sound : ∀ {l : List ℕ} {S : ℕ}, nodK l S = true → l.Nodup ∧ ∀ x ∈ l, S.testBit x = false := by
  intro l
  induction l with
  | nil => intro S _; exact ⟨List.nodup_nil, fun x hx => by simp at hx⟩
  | cons a l ih =>
    intro S h
    have h : (Bool.and (Nat.beq (Nat.land (S >>> a) 1) 0) (frc (Nat.lor S (2 ^ a)) (nodK l))) = true := h
    rw [band_iff, frc_eq] at h
    obtain ⟨h1, h2⟩ := h
    have h1 : (S >>> a) &&& 1 = 0 := Nat.eq_of_beq_eq_true h1
    have ha : S.testBit a = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, ← Nat.and_one_is_mod, h1]; rfl
    obtain ⟨i1, i2⟩ := ih h2
    have key : ∀ x ∈ l, S.testBit x = false ∧ x ≠ a := fun x hx => by
      have := i2 x hx
      have this : (S ||| 2 ^ a).testBit x = false := this
      rw [Nat.testBit_or, Bool.or_eq_false_iff] at this
      refine ⟨this.1, fun e => ?_⟩
      rw [e, Nat.testBit_two_pow_self] at this
      exact Bool.false_ne_true this.2.symm
    refine ⟨List.nodup_cons.mpr ⟨fun h => (key a h).2 rfl, i1⟩, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact (key x hx).1

/-! ### The triangulation -/
/-- the adjacency of a triangulation -/
def adjL (h : Hd) (i j : Label) : Bool := h.E.any fun p => (Nat.beq p.1 i.val && Nat.beq p.2 j.val) || (Nat.beq p.1 j.val && Nat.beq p.2 i.val)
theorem adjL_iff {h : Hd} {i j : Label} : adjL h i j = true ↔ ∃ p ∈ h.E, Jn p.1 p.2 i.val j.val := by
  unfold adjL Jn
  simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff']
where beq_iff' {a b : ℕ} : Nat.beq a b = true ↔ a = b := ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

theorem okP_iff {p : ℕ × ℕ} : okP p = true ↔ p.1 < p.2 ∧ p.2 < 19 := by
  unfold okP; rw [band_iff]; exact and_congr ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩ ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩
theorem cd_inj {p q : ℕ × ℕ} (hp : p.1 < p.2 ∧ p.2 < 19) (hq : q.1 < q.2 ∧ q.2 < 19) (h : cdE p = cdE q) : p = q := by
  have h : 19 * p.1 + p.2 = 19 * q.1 + q.2 := h
  exact Prod.ext (by omega) (by omega)
theorem jn_same {p q : ℕ × ℕ} {y z : ℕ} (hp : p.1 < p.2 ∧ p.2 < 19) (hq : q.1 < q.2 ∧ q.2 < 19) (h : Jn p.1 p.2 y z) (h' : Jn q.1 q.2 y z) : p = q := by
  unfold Jn at h h'
  exact Prod.ext (by omega) (by omega)

/-- **The facts about a triangulation.** -/
structure HdP (h : Hd) : Prop where
  E : ∀ p ∈ h.E, p.1 < p.2 ∧ p.2 < 19
  N : ∀ p ∈ h.N, p.1 < p.2 ∧ p.2 < 19
  cd : ((h.E ++ h.N).map cdE).Nodup
  lE : h.E.length = 51
  lN : h.N.length = 120
  lF : h.F.length = 34
  F : ∀ f ∈ h.F, (f.x1 < f.x2 ∧ f.x2 < f.x3 ∧ f.x3 < 19) ∧ (f.e1 < 51 ∧ f.e2 < 51 ∧ f.e3 < 51) ∧
    h.E.getD f.e1 (0, 0) = (f.x2, f.x3) ∧ h.E.getD f.e2 (0, 0) = (f.x1, f.x3) ∧ h.E.getD f.e3 (0, 0) = (f.x1, f.x2)
  cF : (h.F.map cdF).Nodup
  ci : (h.F.flatMap inc).Nodup

theorem hullK_sound {h : Hd} (H : hullK h = true) : HdP h := by
  unfold hullK at H
  simp only [band_iff] at H
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, h7, h8, h9⟩ := H
  have q : ∀ {E : List (ℕ × ℕ)} {e a b : ℕ}, isD E e a b = true → E.getD e (0, 0) = (a, b) := fun {E e a b} h => by
    unfold isD at h
    rw [band_iff] at h
    exact Prod.ext (Nat.eq_of_beq_eq_true h.1) (Nat.eq_of_beq_eq_true h.2)
  refine ⟨fun p hp => okP_iff.mp (List.all_eq_true.mp h1 p hp), fun p hp => okP_iff.mp (List.all_eq_true.mp h2 p hp), (nodK_sound h3).1, Nat.eq_of_beq_eq_true h4,
    Nat.eq_of_beq_eq_true h5, Nat.eq_of_beq_eq_true h6, fun f hf => ?_, (nodK_sound h8).1, (nodK_sound h9).1⟩
  have := List.all_eq_true.mp h7 f hf
  unfold okF at this
  simp only [band_iff] at this
  obtain ⟨⟨a1, a2, a3⟩, ⟨a4, a5, a6⟩, a7, a8, a9⟩ := this
  exact ⟨⟨Nat.le_of_ble_eq_true a1, Nat.le_of_ble_eq_true a2, Nat.le_of_ble_eq_true a3⟩, ⟨Nat.le_of_ble_eq_true a4, Nat.le_of_ble_eq_true a5, Nat.le_of_ble_eq_true a6⟩, q a7, q a8, q a9⟩

/-- a pair of different labels is an edge or in the list of the other pairs -/
theorem HdP.cover {h : Hd} (H : HdP h) {y z : ℕ} (yz : y < z) (hz : z < 19) : (y, z) ∈ h.E ∨ (y, z) ∈ h.N := by
  classical
  let C : Finset (ℕ × ℕ) := (range 19 ×ˢ range 19).filter fun p => p.1 < p.2
  have cC : C.card = 171 := by decide +kernel
  have nd : (h.E ++ h.N).Nodup := List.Nodup.of_map _ H.cd
  have sub : (h.E ++ h.N).toFinset ⊆ C := fun p hp => by
    have := List.mem_append.mp (List.mem_toFinset.mp hp)
    have q : p.1 < p.2 ∧ p.2 < 19 := this.elim (H.E p) (H.N p)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr q.2⟩, q.1⟩
  have e := eq_of_subset_of_card_le sub (by rw [cC, List.toFinset_card_of_nodup nd, List.length_append, H.lE, H.lN])
  have m : (y, z) ∈ C := mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr hz⟩, yz⟩
  rw [← e] at m
  exact List.mem_append.mp (List.mem_toFinset.mp m)

theorem nodup_get {α β : Type*} {l : List α} {g : α → β} (h : (l.map g).Nodup) {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (e : g l[i] = g l[j]) : i = j := by
  have := (List.nodup_iff_injective_get.mp h) (a₁ := ⟨i, by simpa using hi⟩) (a₂ := ⟨j, by simpa using hj⟩) (by simpa using e)
  exact congrArg Fin.val this

/-! ### The certificate of a leaf -/
theorem edsK_len {lo hi : ℕ} : ∀ {E : List (ℕ × ℕ)} {i : ℕ} {s t : List ℕ}, (edsK lo hi E i s t).length = E.length := by
  intro E
  induction E with
  | nil => intro i s t; rfl
  | cons e E ih =>
    intro i s t
    show (edsK lo hi E (i + 1) s.tail t.tail).length + 1 = E.length + 1
    rw [ih]
theorem edsK_get {lo hi : ℕ} : ∀ {E : List (ℕ × ℕ)} {i : ℕ} {s t : List ℕ} {e : ℕ}, e < E.length → (edAt (edsK lo hi E i s t) e).y = (E.getD e (0, 0)).1 ∧
    (edAt (edsK lo hi E i s t) e).z = (E.getD e (0, 0)).2 ∧ (edAt (edsK lo hi E i s t) e).lo = l8 lo (i + e) ∧ (edAt (edsK lo hi E i s t) e).hi = l8 hi (i + e) := by
  intro E
  induction E with
  | nil => intro i s t e h; simp at h
  | cons p E ih =>
    intro i s t e h
    cases e with
    | zero => exact ⟨rfl, rfl, rfl, rfl⟩
    | succ e =>
      have := ih (i := i + 1) (s := s.tail) (t := t.tail) (e := e) (by simpa using h)
      rw [show i + 1 + e = i + (e + 1) by ring] at this
      exact this

/-- the corners and the sides of a turned face -/
theorem turn_eq (f : Fd) (t k : ℕ) : turn f t k = ⟨f.x1, f.x2, f.x3, f.e1, f.e2, f.e3, f.s1, f.s2, f.s3, k⟩ ∨ turn f t k = ⟨f.x2, f.x3, f.x1, f.e2, f.e3, f.e1, f.s2, f.s3, f.s1, k⟩ ∨
    turn f t k = ⟨f.x3, f.x1, f.x2, f.e3, f.e1, f.e2, f.s3, f.s1, f.s2, k⟩ := by
  match t with
  | 0 => exact .inl rfl
  | 1 => exact .inr (.inl rfl)
  | t + 2 => exact .inr (.inr rfl)

theorem ofNat_val {a : ℕ} (h : a < 19) : (Fin.ofNat 19 a).val = a := Nat.mod_eq_of_lt h
theorem mem_E {h : Hd} (H : HdP h) {e a b : ℕ} (he : e < 51) (q : h.E.getD e (0, 0) = (a, b)) : (a, b) ∈ h.E := by
  have : e < h.E.length := by rw [H.lE]; exact he
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this] at q
  exact q ▸ List.getElem_mem this
theorem adjG {h : Hd} {a b : ℕ} (ha : a < 19) (hb : b < 19) (m : (a, b) ∈ h.E ∨ (b, a) ∈ h.E) :
    adjacent (graphWord (adjL h)) (Fin.ofNat 19 a) (Fin.ofNat 19 b) = true := by
  rw [adjacent_graphWord, adjL_iff]
  rcases m with m | m
  · exact ⟨_, m, .inl ⟨(ofNat_val ha).symm, (ofNat_val hb).symm⟩⟩
  · exact ⟨_, m, .inr ⟨(ofNat_val hb).symm, (ofNat_val ha).symm⟩⟩

theorem zw_get {α β γ : Type} {f : α → β → γ} {l : List α} {m : List β} {i : ℕ} (h : i < (List.zipWith f l m).length) (hl : i < l.length) (hm : i < m.length) :
    (List.zipWith f l m)[i] = f l[i] m[i] := List.getElem_zipWith ..

section leaf
variable {h : Hd} (H : HdP h) {lo hi : ℕ} {c : Lf} (l1 : c.kn.length = h.N.length) (l2 : c.tu.length = h.F.length) (l3 : c.kf.length = h.F.length)
include H l1 l2 l3

theorem comb : Comb (graphWord (adjL h)) (pcOf h lo hi c).E (pcOf h lo hi c).F (pcOf h lo hi c).Ns := by
  have lE : (pcOf h lo hi c).E.length = h.E.length := edsK_len
  have gE : ∀ e < h.E.length, (edAt (pcOf h lo hi c).E e).y = (h.E.getD e (0, 0)).1 ∧ (edAt (pcOf h lo hi c).E e).z = (h.E.getD e (0, 0)).2 := fun e he =>
    ⟨(edsK_get he).1, (edsK_get he).2.1⟩
  have pE : ∀ e < h.E.length, h.E.getD e (0, 0) ∈ h.E := fun e he => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he]; exact List.getElem_mem he
  have lF : (pcOf h lo hi c).F.length = h.F.length := by
    show (List.zipWith _ _ _).length = _
    rw [List.length_zipWith, List.length_zip, l2, l3]; simp
  have lN : (pcOf h lo hi c).Ns.length = h.N.length := by
    show (List.zipWith _ _ _).length = _
    rw [List.length_zipWith, l1]; simp
  have gF : ∀ i (hi' : i < (pcOf h lo hi c).F.length), ∃ t k, (pcOf h lo hi c).F[i] = turn (h.F[i]'(by omega)) t k := fun i hi' => by
    have lz : i < (List.zip c.tu c.kf).length := by rw [List.length_zip, l2, l3]; omega
    exact ⟨(List.zip c.tu c.kf)[i].1, (List.zip c.tu c.kf)[i].2, zw_get (f := fun (f : Fd) (p : ℕ × ℕ) => turn f p.1 p.2) hi' (by omega) lz⟩
  have gN : ∀ i (hi' : i < (pcOf h lo hi c).Ns.length), ((pcOf h lo hi c).Ns[i].1, (pcOf h lo hi c).Ns[i].2.1) = h.N[i]'(by omega) := fun i hi' => by
    have : (pcOf h lo hi c).Ns[i] = ((h.N[i]'(by omega)).1, (h.N[i]'(by omega)).2, c.kn[i]'(by omega)) :=
      zw_get (f := fun (p : ℕ × ℕ) (k : ℕ) => (p.1, p.2, k)) hi' (by omega) (by omega)
    rw [this]
  have nE : (h.E.map cdE).Nodup := (List.nodup_append.mp (List.map_append (f := cdE) (l₁ := h.E) (l₂ := h.N) ▸ H.cd)).1
  have nN : (h.N.map cdE).Nodup := (List.nodup_append.mp (List.map_append (f := cdE) (l₁ := h.E) (l₂ := h.N) ▸ H.cd)).2.1
  have dj : ∀ p ∈ h.E, ∀ q ∈ h.N, p ≠ q := fun p hp q hq e =>
    (List.nodup_append.mp (List.map_append (f := cdE) (l₁ := h.E) (l₂ := h.N) ▸ H.cd)).2.2 _ (List.mem_map_of_mem hp) _ (List.mem_map_of_mem hq) (by rw [e])
  -- the faces
  have FF : ∀ i (hi' : i < (pcOf h lo hi c).F.length), let a := (pcOf h lo hi c).F[i]; let f := h.F[i]'(by omega)
      ((a.x1 < 19 ∧ a.x2 < 19 ∧ a.x3 < 19) ∧ a.x1 ≠ a.x2 ∧ a.x1 ≠ a.x3 ∧ a.x2 ≠ a.x3) ∧ (a.e1 < 51 ∧ a.e2 < 51 ∧ a.e3 < 51) ∧
      (((a.x1, a.x2) ∈ h.E ∨ (a.x2, a.x1) ∈ h.E) ∧ ((a.x1, a.x3) ∈ h.E ∨ (a.x3, a.x1) ∈ h.E) ∧ ((a.x2, a.x3) ∈ h.E ∨ (a.x3, a.x2) ∈ h.E)) ∧
      ({a.x1, a.x2, a.x3} : Finset ℕ) = {f.x1, f.x2, f.x3} ∧ ∀ q ∈ sides a, 2 * q.2.2.2.1 + cond q.2.2.2.2 1 0 ∈ inc f := by
    intro i hi' a f
    obtain ⟨t, k, e⟩ := gF i hi'
    obtain ⟨⟨a1, a2, a3⟩, ⟨a4, a5, a6⟩, a7, a8, a9⟩ := H.F f (List.getElem_mem _)
    have m1 := mem_E H a4 a7
    have m2 := mem_E H a5 a8
    have m3 := mem_E H a6 a9
    have e : a = turn f t k := e
    rcases turn_eq f t k with q | q | q <;> rw [e, q] <;> refine ⟨by simp only; omega, by simp only; omega, by simp only [m1, m2, m3, true_or, or_true, and_self], ?_, ?_⟩
    · rfl
    · intro q hq; rcases mem_sides.mp hq with rfl | rfl | rfl <;> simp [inc]
    · ext; simp; tauto
    · intro q hq; rcases mem_sides.mp hq with rfl | rfl | rfl <;> simp [inc]
    · ext; simp; tauto
    · intro q hq; rcases mem_sides.mp hq with rfl | rfl | rfl <;> simp [inc]
  refine ⟨fun e he => ?_, fun e he e' he' y z j j' => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, by rw [lF, H.lF], by rw [lN, H.lN], fun i j ij => ?_, fun a ha b hb q hq q' hq' ee es => ?_,
    fun p hp => ?_, fun y z yz ad => ?_, fun i j y z jy jz => ?_⟩
  · rw [lE] at he
    have := H.E _ (pE e he)
    rw [(gE e he).1, (gE e he).2]; omega
  · rw [lE] at he he'
    have j := isE_iff.mp j
    have j' := isE_iff.mp j'
    rw [(gE e he).1, (gE e he).2] at j
    rw [(gE e' he').1, (gE e' he').2] at j'
    have := jn_same (H.E _ (pE e he)) (H.E _ (pE e' he')) j j'
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he'] at this
    exact nodup_get nE he he' (congrArg cdE this)
  · obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem ha; exact (FF i hi').1
  · obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem ha; rw [lE, H.lE]; exact (FF i hi').2.1
  · obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem ha
    obtain ⟨⟨⟨b1, b2, b3⟩, -⟩, -, ⟨c1, c2, c3⟩, -⟩ := FF i hi'
    exact ⟨adjG b1 b2 c1, adjG b1 b3 c2, adjG b2 b3 c3⟩
  · have e1 := (FF i.1 i.2).2.2.2.1
    have e2 := (FF j.1 j.2).2.2.2.1
    have s : ({(h.F[i.1]'(by omega)).x1, (h.F[i.1]'(by omega)).x2, (h.F[i.1]'(by omega)).x3} : Finset ℕ) = {(h.F[j.1]'(by omega)).x1, (h.F[j.1]'(by omega)).x2, (h.F[j.1]'(by omega)).x3} :=
      e1.symm.trans (ij.trans e2)
    obtain ⟨⟨a1, a2, a3⟩, -⟩ := H.F _ (List.getElem_mem (by omega : i.1 < h.F.length))
    obtain ⟨⟨b1, b2, b3⟩, -⟩ := H.F _ (List.getElem_mem (by omega : j.1 < h.F.length))
    refine Fin.ext (nodup_get H.cF (by omega) (by omega) ?_)
    generalize h.F[i.1]'(by omega) = f at *
    generalize h.F[j.1]'(by omega) = g at *
    have h1 : f.x1 ∈ ({g.x1, g.x2, g.x3} : Finset ℕ) := s ▸ (by simp)
    have h2 : f.x2 ∈ ({g.x1, g.x2, g.x3} : Finset ℕ) := s ▸ (by simp)
    have h3 : f.x3 ∈ ({g.x1, g.x2, g.x3} : Finset ℕ) := s ▸ (by simp)
    simp only [mem_insert, mem_singleton] at h1 h2 h3
    have : f.x1 = g.x1 ∧ f.x2 = g.x2 ∧ f.x3 = g.x3 := by omega
    show 361 * f.x1 + (19 * f.x2 + f.x3) = 361 * g.x1 + (19 * g.x2 + g.x3)
    rw [this.1, this.2.1, this.2.2]
  · obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem ha
    obtain ⟨j, hj', rfl⟩ := List.getElem_of_mem hb
    have m1 := (FF i hi').2.2.2.2 q hq
    have m2 := (FF j hj').2.2.2.2 q' hq'
    rw [ee, es] at m1
    have pw := (List.nodup_flatMap.mp H.ci).2
    have : i = j := by
      by_contra ne
      rcases Nat.lt_or_gt_of_ne ne with l | l
      · exact (List.pairwise_iff_getElem.mp pw i j (by omega) (by omega) l) m1 m2
      · exact (List.pairwise_iff_getElem.mp pw j i (by omega) (by omega) l) m2 m1
    subst this; rfl
  · obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hp
    have g := gN i hi'
    have m : ((pcOf h lo hi c).Ns[i].1, (pcOf h lo hi c).Ns[i].2.1) ∈ h.N := g ▸ List.getElem_mem _
    have o := H.N _ m
    simp only at o
    refine ⟨by omega, by omega, ?_⟩
    rw [adjacent_graphWord]
    refine Bool.eq_false_iff.mpr fun t => ?_
    obtain ⟨p, hp, j⟩ := adjL_iff.mp t
    rw [ofNat_val (by omega), ofNat_val (by omega)] at j
    exact dj p hp _ m (jn_same (H.E p hp) o j (.inl ⟨rfl, rfl⟩))
  · rw [adjacent_graphWord] at ad
    have ne : y.val ≠ z.val := fun e => yz (Fin.ext e)
    have key : ∀ a b : Label, a.val < b.val → adjL h a b = false → ∃ p ∈ (pcOf h lo hi c).Ns, p.1 = a.val ∧ p.2.1 = b.val := fun a b ab ad => by
      rcases H.cover ab b.isLt with m | m
      · exact absurd (adjL_iff.mpr ⟨_, m, .inl ⟨rfl, rfl⟩⟩) (by rw [ad]; exact Bool.false_ne_true)
      · obtain ⟨i, hi', e⟩ := List.getElem_of_mem m
        have g := gN i (by omega)
        rw [e] at g
        exact ⟨_, List.getElem_mem (by omega : i < (pcOf h lo hi c).Ns.length), congrArg Prod.fst g, congrArg Prod.snd g⟩
    rcases Nat.lt_or_gt_of_ne ne with l | l
    · obtain ⟨p, hp, e⟩ := key y z l ad; exact ⟨p, hp, .inl e⟩
    · have ad' : adjL h z y = false := by
        refine Bool.eq_false_iff.mpr fun t => ?_
        obtain ⟨p, hp, j⟩ := adjL_iff.mp t
        rw [adjL_iff.mpr ⟨p, hp, jn_symm.mp j⟩] at ad
        exact Bool.false_ne_true ad.symm
      obtain ⟨p, hp, e⟩ := key z y l ad'; exact ⟨p, hp, .inr e⟩
  · have g1 := gN i.1 i.2
    have g2 := gN j.1 j.2
    have o1 := H.N _ (List.getElem_mem (by omega : i.1 < h.N.length))
    have o2 := H.N _ (List.getElem_mem (by omega : j.1 < h.N.length))
    rw [← g1] at o1
    rw [← g2] at o2
    have e := jn_same o1 o2 jy jz
    rw [g1, g2] at e
    exact Fin.ext (nodup_get nN (by omega) (by omega) (congrArg cdE e))
end leaf
end N19.Hull
