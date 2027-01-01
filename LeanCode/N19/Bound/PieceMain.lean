import N19.Bound.PieceHull

/-! # A certificate proves a bound for the energy -/
noncomputable section
namespace N19.Hull
open Finset CAP.Face CAP.Face.K CaseGeometry
open scoped RealInnerProductSpace
local notation "B" => (4294967296 : ℕ)
variable {σ : Equiv.Perm Label}

section faces
variable {r : ℕ} {E : List Ed} {F : List Fa} {Ns : List (ℕ × ℕ × ℕ)} (cb : Comb r E F Ns)

theorem mem_sides {a : Fa} {q : ℕ × ℕ × ℕ × ℕ × Bool} : q ∈ sides a ↔ q = (a.x1, a.x2, a.x3, a.e1, a.s1) ∨ q = (a.x2, a.x1, a.x3, a.e2, a.s2) ∨
    q = (a.x3, a.x1, a.x2, a.e3, a.s3) := by unfold sides; simp
theorem side_key {a : Fa} {q : ℕ × ℕ × ℕ × ℕ × Bool} (h : q ∈ sides a) : ({a.x1, a.x2, a.x3} : Finset ℕ) = {q.1, q.2.1, q.2.2.1} := by
  rcases mem_sides.mp h with rfl | rfl | rfl
  · rfl
  · ext; simp; tauto
  · ext; simp; tauto
theorem jn_key {a b y z : ℕ} (h : Jn a b y z) (x : ℕ) : ({x, a, b} : Finset ℕ) = {x, y, z} := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · ext; simp; tauto

include cb in
/-- the side of a face is determined by its apex and its ends -/
theorem Comb.side_unique {x y z : ℕ} {q q' : ℕ × ℕ × ℕ × ℕ × Bool} (h : (∃ a ∈ F, q ∈ sides a) ∧ q.1 = x ∧ Jn q.2.1 q.2.2.1 y z)
    (h' : (∃ a ∈ F, q' ∈ sides a) ∧ q'.1 = x ∧ Jn q'.2.1 q'.2.2.1 y z) : q = q' := by
  obtain ⟨⟨a, ha, qa⟩, e, j⟩ := h
  obtain ⟨⟨a', ha', qa'⟩, e', j'⟩ := h'
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem ha'
  have k : ({F[i].x1, F[i].x2, F[i].x3} : Finset ℕ) = {F[i'].x1, F[i'].x2, F[i'].x3} := by
    rw [side_key qa, side_key qa', e, e', jn_key j, jn_key j']
  have := cb.dF ⟨i, hi⟩ ⟨i', hi'⟩ k
  obtain rfl : i = i' := congrArg Fin.val this
  obtain ⟨-, d1, d2, d3⟩ := cb.lF _ ha
  have ee := e.trans e'.symm
  rcases mem_sides.mp qa with rfl | rfl | rfl <;> rcases mem_sides.mp qa' with rfl | rfl | rfl <;> first | rfl | (simp only at ee; omega)
end faces

open Classical in
/-- the value of `f` at an element with the property `P` -/
def pickS {α : Type} (P : α → Prop) (f : α → ℝ) : ℝ := if h : ∃ q, P q then f h.choose else 0
theorem pickS_eq {α : Type} {P : α → Prop} {f : α → ℝ} {q : α} (h : P q) (u : ∀ q', P q' → q' = q) : pickS P f = f q := by
  have e : ∃ q, P q := ⟨q, h⟩
  unfold pickS; rw [dif_pos e, u _ e.choose_spec]
/-- the transfer of the edge `y z` to the face with the apex `x` -/
def tra (Y : Config) (σ : Equiv.Perm Label) (L : List Nd) (F : List Fa) (tr : ℕ → ℕ → ℝ) (x y z : Label) : ℝ :=
  pickS (fun q : ℕ × ℕ × ℕ × ℕ × Bool => (∃ a ∈ F, q ∈ sides a) ∧ q.1 = nu σ x ∧ Jn q.2.1 q.2.2.1 (nu σ y) (nu σ z))
    fun q => plf L (st q.2.2.2.2 (tr q.2.2.2.1)) (product Y y z)

section
variable {r : ℕ} {E : List Ed} {F : List Fa} {Ns : List (ℕ × ℕ × ℕ)} (cb : Comb r E F Ns) {Y : Config} {L : List Nd} {tr : ℕ → ℕ → ℝ}
include cb
theorem tra_eq {x y z : Label} {q : ℕ × ℕ × ℕ × ℕ × Bool} {a : Fa} (ha : a ∈ F) (hq : q ∈ sides a) (e : q.1 = nu σ x) (j : Jn q.2.1 q.2.2.1 (nu σ y) (nu σ z)) :
    tra Y σ L F tr x y z = plf L (st q.2.2.2.2 (tr q.2.2.2.1)) (product Y y z) := by
  unfold tra
  exact pickS_eq (f := fun q => plf L (st q.2.2.2.2 (tr q.2.2.2.1)) (product Y y z)) ⟨⟨a, ha, hq⟩, e, j⟩ fun q' h' => cb.side_unique h' ⟨⟨a, ha, hq⟩, e, j⟩
omit cb in
theorem jn_symm {a b y z : ℕ} : Jn a b y z ↔ Jn a b z y := or_comm
omit cb in
theorem tra_symm (x y z : Label) : tra Y σ L F tr x y z = tra Y σ L F tr x z y := by
  unfold tra
  rw [prod_symm Y y z]
  refine congrArg (fun P => pickS P _) (funext fun q => ?_)
  rw [jn_symm]
end

theorem plf_neg (L : List Nd) (v : ℕ → ℝ) (u : ℝ) : plf L (fun a => -v a) u = -plf L v u := by
  unfold plf lerp
  split_ifs
  · ring
  · simp
theorem mu_nonneg (L : List Nd) (U : List ℕ) (u : ℝ) : 0 ≤ mu L U u := by
  unfold mu plf
  split_ifs with h
  · have s := (Nat.find_spec h).2
    have : pos (pt L (Nat.find h)) (pt L (Nat.find h + 1)) u ∈ Set.Icc (0 : ℝ) 1 := by
      unfold pos
      rcases s.1.trans s.2 |>.eq_or_lt with e | l
      · rw [e]; simp
      · exact ⟨div_nonneg (by linarith [s.1]) (by linarith), (div_le_one (by linarith)).mpr (by linarith [s.2])⟩
    unfold lerp
    have a := this.1; have b := this.2
    have : (0 : ℝ) ≤ 1 - pos (pt L (Nat.find h)) (pt L (Nat.find h + 1)) u := by linarith
    positivity
  · exact le_rfl

theorem prod_lt {Y : Config} (h : admissible Y) {i j : Label} (ij : i ≠ j) : product Y i j < 1 := exposed_by_label h ij
theorem prod_ge {Y : Config} (hy : ∀ i, ‖Y i‖ = 1) (i j : Label) : -1 ≤ product Y i j := by
  have h : |product Y i j| ≤ ‖Y i‖ * ‖Y j‖ := abs_real_inner_le_norm (Y i) (Y j)
  rw [hy, hy, one_mul] at h; exact (abs_le.mp h).1
theorem corner_quo {Y : Config} (un : ∀ i, ‖Y i‖ = 1) (y z w : Label) : corner Y y z w = quo (product Y y z) (product Y w y) (product Y w z) := by
  have cq : ∀ i j, chord Y i j ^ 2 = 2 - 2 * product Y i j := chord_sq un
  unfold corner quo
  rw [cq, cq, cq, prod_symm Y y w, prod_symm Y z w, ← prod_symm Y y w, ← prod_symm Y z w, ← cq, ← cq, ← mul_pow,
    Real.sqrt_sq (mul_nonneg (show 0 ≤ chord Y y w from norm_nonneg _) (show 0 ≤ chord Y z w from norm_nonneg _))]

theorem co_symm {La : List (List ℕ)} {Ad : List (List (ℕ × ℕ))} {l i j : ℕ} (h : ad Ad l i j = ad Ad l j i) : co La Ad l i j = co La Ad l j i := by
  unfold co gm; rw [h]; congr 3; funext C; ring

theorem sum_nu (g : ℕ → ℝ) : ∑ x : Label, g (nu σ x) = ∑ i ∈ range 19, g i := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact Equiv.sum_comp σ.symm fun y : Fin 19 => g y.val

theorem side_of {x1 x2 x3 e1 e2 e3 x y z : ℕ} {s1 s2 s3 : Bool} (h : ({x1, x2, x3} : Finset ℕ) = {x, y, z}) (d : x ≠ y ∧ x ≠ z ∧ y ≠ z) :
    ∃ q ∈ [(x1, x2, x3, e1, s1), (x2, x1, x3, e2, s2), (x3, x1, x2, e3, s3)], q.1 = x ∧ Jn q.2.1 q.2.2.1 y z := by
  have a : x ∈ ({x1, x2, x3} : Finset ℕ) := h ▸ (by simp)
  have b : y ∈ ({x1, x2, x3} : Finset ℕ) := h ▸ (by simp)
  have c : z ∈ ({x1, x2, x3} : Finset ℕ) := h ▸ (by simp)
  simp only [mem_insert, mem_singleton] at a b c
  unfold Jn
  rcases a with rfl | rfl | rfl <;> rcases b with rfl | rfl | rfl <;> rcases c with rfl | rfl | rfl <;> first | (exfalso; omega) | simp

/-! ### The triangulation of the certificate and the hull -/
section hull
variable {Y : Config} {A : Faceted Y} {r : ℕ} (hσ : ∀ i j, adjacent A.mask (σ i) (σ j) = adjacent r i j) {E : List Ed} {F : List Fa}
  {Ns : List (ℕ × ℕ × ℕ)} (cb : Comb r E F Ns)

/-- the corners of the face with the number `i`, the ends of an outer pair -/
def fk (σ : Equiv.Perm Label) (F : List Fa) (i : Fin F.length) : Finset Label := {lb σ F[i].x1, lb σ F[i].x2, lb σ F[i].x3}
def nk (σ : Equiv.Perm Label) (Ns : List (ℕ × ℕ × ℕ)) (i : Fin Ns.length) : Finset Label := {lb σ Ns[i].1, lb σ Ns[i].2.1}

include cb in
theorem fk_nu (i : Fin F.length) : (fk σ F i).image (nu σ) = {F[i].x1, F[i].x2, F[i].x3} := by
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := cb.lF _ (List.getElem_mem i.2)
  simp only [fk, image_insert, image_singleton]
  exact congr (congrArg _ (nu_lb a1)) (congr (congrArg _ (nu_lb a2)) (congrArg _ (nu_lb a3)))
include cb in
theorem fk_inj (i j : Fin F.length) (h : fk σ F i = fk σ F j) : i = j := cb.dF i j (by rw [← fk_nu (σ := σ) cb, ← fk_nu (σ := σ) cb, h])

include hσ cb in
theorem fk_tile (fac : faces A.mask ⊆ A.tiles) (i : Fin F.length) : fk σ F i ∈ A.tiles := by
  obtain ⟨⟨a1, a2, a3⟩, d1, d2, d3⟩ := cb.lF _ (List.getElem_mem i.2)
  obtain ⟨t1, t2, t3⟩ := cb.tri _ (List.getElem_mem i.2)
  refine fac (triangle_in_faces A.mask_sym ⟨fun h => d1 (lb_inj a1 a2 h), fun h => d3 (lb_inj a2 a3 h), fun h => d2 (lb_inj a1 a3 h.symm), ?_, ?_, ?_⟩)
  · exact (hσ _ _).trans t1
  · exact (hσ _ _).trans t3
  · exact ((A.mask_sym ..).trans (hσ _ _)).trans t2

theorem nu_ne {a b : Label} (h : a ≠ b) : nu σ a ≠ nu σ b := fun h' => h (by rw [← lb_nu (σ := σ) a, h', lb_nu])
theorem jn_trans {a b y z u v : ℕ} (h1 : Jn a b u v) (h2 : Jn u v y z) : Jn a b y z := by unfold Jn at *; omega

include cb in
theorem fk_side {i : Fin F.length} {x y z : Label} (h : fk σ F i = {y, z, x}) (yz : y ≠ z) (yx : y ≠ x) (zx : z ≠ x) :
    ∃ q ∈ sides F[i], q.1 = nu σ x ∧ Jn q.2.1 q.2.2.1 (nu σ y) (nu σ z) := by
  have k := congrArg (image (nu σ)) h
  rw [fk_nu cb, image_insert, image_insert, image_singleton] at k
  exact side_of (k.trans (by ext; simp; tauto)) ⟨(nu_ne yx).symm, (nu_ne zx).symm, nu_ne yz⟩

theorem mem_lt (cb : Comb r E F Ns) {a : Fa} (ha : a ∈ F) {q : ℕ × ℕ × ℕ × ℕ × Bool} (hq : q ∈ sides a) : q.2.2.2.1 < E.length := by
  obtain ⟨g1, g2, g3⟩ := cb.nF a ha
  rcases mem_sides.mp hq with rfl | rfl | rfl
  exacts [g1, g2, g3]

include cb in
/-- **The transfers of the two faces at an edge cancel.** -/
theorem tra_cancel (cover : ∀ S ∈ A.tiles, ∃ i, fk σ F i = S) {L : List Nd} {tr : ℕ → ℕ → ℝ} (isS : ∀ a ∈ F, ∀ q ∈ sides a, isE E q.2.2.2.1 q.2.1 q.2.2.1 = true) {x x' y z : Label} (xx : x ≠ x')
    (t1 : {y, z, x} ∈ A.tiles) (t2 : {y, z, x'} ∈ A.tiles) : tra Y σ L F tr x y z + tra Y σ L F tr x' y z = 0 := by
  obtain ⟨n1, n2, n3⟩ := tile_ne A t1
  obtain ⟨-, m2, m3⟩ := tile_ne A t2
  obtain ⟨i, hi⟩ := cover _ t1
  obtain ⟨i', hi'⟩ := cover _ t2
  obtain ⟨q, hq, q1, q2⟩ := fk_side cb hi n1 n2 n3
  obtain ⟨q', hq', q1', q2'⟩ := fk_side cb hi' n1 m2 m3
  have ma := List.getElem_mem i.2
  have ma' := List.getElem_mem i'.2
  have ee : q.2.2.2.1 = q'.2.2.2.1 := cb.uE _ (mem_lt cb ma hq) _ (mem_lt cb ma' hq') (nu σ y) (nu σ z)
    (isE_iff.mpr (jn_trans (isE_iff.mp (isS _ ma q hq)) q2)) (isE_iff.mpr (jn_trans (isE_iff.mp (isS _ ma' q' hq')) q2'))
  have sn : q.2.2.2.2 ≠ q'.2.2.2.2 := fun h => by
    have ab := cb.sg _ ma _ ma' q hq q' hq' ee h
    have k : fk σ F i = fk σ F i' := by unfold fk; rw [show F[i] = F[i'] from ab]
    rw [hi, hi'] at k
    have : x ∈ ({y, z, x'} : Finset Label) := k ▸ (by simp)
    simp only [mem_insert, mem_singleton] at this
    rcases this with h | h | h
    exacts [n2 h.symm, n3 h.symm, xx h]
  rw [tra_eq cb ma hq q1 q2, tra_eq cb ma' hq' q1' q2', ee]
  have can : ∀ s s' : Bool, s ≠ s' → plf L (st s (tr q'.2.2.2.1)) (product Y y z) + plf L (st s' (tr q'.2.2.2.1)) (product Y y z) = 0 := fun s s' h => by
    cases s <;> cases s'
    · exact absurd rfl h
    · show plf L (fun a => -tr q'.2.2.2.1 a) _ + plf L (tr q'.2.2.2.1) _ = 0; rw [plf_neg]; ring
    · show plf L (tr q'.2.2.2.1) _ + plf L (fun a => -tr q'.2.2.2.1 a) _ = 0; rw [plf_neg]; ring
    · exact absurd rfl h
  exact can _ _ sn

theorem pair_iff {a b y z : Label} : ({a, b} : Finset Label) = {y, z} ↔ (a = y ∧ b = z) ∨ (a = z ∧ b = y) := by
  constructor
  · intro h
    have h1 : a ∈ ({y, z} : Finset Label) := h ▸ (by simp)
    have h2 : b ∈ ({y, z} : Finset Label) := h ▸ (by simp)
    have h3 : y ∈ ({a, b} : Finset Label) := h ▸ (by simp)
    have h4 : z ∈ ({a, b} : Finset Label) := h ▸ (by simp)
    simp only [mem_insert, mem_singleton] at h1 h2 h3 h4
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp_all
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact pair_comm _ _

include cb in
theorem nk_inj (i j : Fin Ns.length) (h : nk σ Ns i = nk σ Ns j) : i = j := by
  obtain ⟨⟨a1, b1⟩, -⟩ := cb.lN _ (List.getElem_mem i.2)
  obtain ⟨⟨a2, b2⟩, -⟩ := cb.lN _ (List.getElem_mem j.2)
  refine cb.dN i j Ns[j].1 Ns[j].2.1 ?_ (.inl ⟨rfl, rfl⟩)
  rcases pair_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨lb_inj a1 a2 h1, lb_inj b1 b2 h2⟩
  · exact .inr ⟨lb_inj a1 b2 h1, lb_inj b1 a2 h2⟩

include hσ cb in
theorem nk_edge (i : Fin Ns.length) : lb σ Ns[i].1 ≠ lb σ Ns[i].2.1 ∧ ¬A.Edge (lb σ Ns[i].1) (lb σ Ns[i].2.1) := by
  obtain ⟨⟨a1, b1⟩, ab, ed⟩ := cb.lN _ (List.getElem_mem i.2)
  refine ⟨fun h => ab (lb_inj a1 b1 h), fun h => ?_⟩
  have h : adjacent A.mask _ _ = true := h
  exact Bool.false_ne_true (ed.symm.trans ((hσ _ _).symm.trans h))

include hσ cb in
theorem nk_cover {y z : Label} (yz : y ≠ z) (ed : ¬A.Edge y z) : ∃ i : Fin Ns.length, nk σ Ns i = {y, z} ∧ Jn Ns[i].1 Ns[i].2.1 (nu σ y) (nu σ z) := by
  have ad : adjacent r (σ.symm y) (σ.symm z) = false := by
    rw [← hσ, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact (Bool.not_eq_true _).mp ed
  obtain ⟨q, hq, j⟩ := cb.cN _ _ (σ.symm.injective.ne yz) ad
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
  have j : Jn Ns[i].1 Ns[i].2.1 (nu σ y) (nu σ z) := j
  refine ⟨⟨i, hi⟩, ?_, j⟩
  rcases j with ⟨j1, j2⟩ | ⟨j1, j2⟩
  · simp only [nk, Fin.getElem_fin, j1, j2, lb_nu]
  · simp only [nk, Fin.getElem_fin, j1, j2, lb_nu]; exact pair_comm _ _

open Classical in
include hσ cb in
/-- the sum over the pairs that are no edges -/
theorem nk_sum (v : Fin Ns.length → ℝ) : (∑ y, ∑ z, if y ≠ z ∧ ¬A.Edge y z then at_ (nk σ Ns) v {y, z} else 0) = 2 * ∑ i, v i := by
  have one : ∀ i, (∑ y, ∑ z, if y ≠ z ∧ ¬A.Edge y z then (if nk σ Ns i = {y, z} then v i else 0) else 0) = 2 * v i := fun i => by
    obtain ⟨ab, ed⟩ := nk_edge hσ cb i
    unfold nk
    generalize lb σ Ns[i].1 = a, lb σ Ns[i].2.1 = b at *
    have ed2 : ¬A.Edge b a := fun h => ed ((A.mask_sym ..).trans h)
    have e : ∀ y z, (if y ≠ z ∧ ¬A.Edge y z then (if ({a, b} : Finset Label) = {y, z} then v i else 0) else 0) =
        (if a = y then (if b = z then v i else 0) else 0) + if b = y then (if a = z then v i else 0) else 0 := fun y z => by
      by_cases h1 : a = y ∧ b = z
      · obtain ⟨rfl, rfl⟩ := h1
        rw [if_pos ⟨ab, ed⟩, if_pos rfl, if_pos rfl, if_pos rfl, if_neg ab.symm, add_zero]
      · by_cases h2 : a = z ∧ b = y
        · obtain ⟨rfl, rfl⟩ := h2
          rw [if_pos ⟨ab.symm, ed2⟩, if_pos (pair_comm _ _), if_neg ab, if_pos rfl, if_pos rfl, zero_add]
        · have n : ({a, b} : Finset Label) ≠ {y, z} := fun h => (pair_iff.mp h).elim h1 h2
          rw [if_neg n, ite_self]
          have e1 : (if a = y then (if b = z then v i else 0) else 0) = 0 := by
            split_ifs with p q
            · exact absurd ⟨p, q⟩ h1
            · rfl
            · rfl
          have e2 : (if b = y then (if a = z then v i else 0) else 0) = 0 := by
            split_ifs with p q
            · exact absurd ⟨q, p⟩ h2
            · rfl
            · rfl
          rw [e1, e2, add_zero]
    simp only [e, sum_add_distrib]
    simp only [sum_ite_irrel, sum_ite_eq, mem_univ, if_true, sum_const_zero]
    ring
  have two : 2 * ∑ i, v i = ∑ i, ∑ y, ∑ z, if y ≠ z ∧ ¬A.Edge y z then (if nk σ Ns i = {y, z} then v i else 0) else 0 := by
    rw [mul_sum]; exact (sum_congr rfl fun i _ => one i).symm
  rw [two]
  unfold at_
  symm
  refine (Finset.sum_comm (f := fun i y => ∑ z, if y ≠ z ∧ ¬A.Edge y z then (if nk σ Ns i = {y, z} then v i else 0) else 0)).trans ?_
  refine sum_congr rfl fun y _ => ?_
  refine (Finset.sum_comm (f := fun i z => if y ≠ z ∧ ¬A.Edge y z then (if nk σ Ns i = {y, z} then v i else 0) else 0)).trans ?_
  refine sum_congr rfl fun z _ => ?_
  split_ifs
  · rfl
  · simp

open Classical in
include hσ cb in
/-- the number of the directed edges -/
theorem edge_total : (∑ y, ∑ z, if A.Edge y z then (1 : ℝ) else 0) = 102 := by
  have n := nk_sum hσ cb fun _ => (1 : ℝ)
  have c : (∑ y, ∑ z, if y ≠ z ∧ ¬A.Edge y z then at_ (nk σ Ns) (fun _ => (1 : ℝ)) {y, z} else 0) = ∑ y, ∑ z, if y ≠ z ∧ ¬A.Edge y z then (1 : ℝ) else 0 :=
    sum_congr rfl fun y _ => sum_congr rfl fun z _ => by
      split_ifs with h
      · obtain ⟨i, key, -⟩ := nk_cover hσ cb h.1 h.2
        rw [← key]; exact at_eq (nk_inj cb) _ i
      · rfl
  rw [c, sum_const, card_univ, Fintype.card_fin, cb.nN, nsmul_eq_mul] at n
  have t : (∑ y : Label, ∑ z : Label, if y ≠ z then (1 : ℝ) else 0) = 342 := by
    have : ∀ y : Label, (∑ z : Label, if y ≠ z then (1 : ℝ) else 0) = 18 := fun y => by
      rw [show (∑ z : Label, if y ≠ z then (1 : ℝ) else 0) = ∑ z : Label, (1 - if y = z then (1 : ℝ) else 0) from sum_congr rfl fun z _ => by split_ifs <;> simp_all,
        sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, sum_ite_eq, if_pos (mem_univ _)]; norm_num
    simp only [this, sum_const, card_univ, Fintype.card_fin]; norm_num
  have s : (∑ y : Label, ∑ z : Label, if y ≠ z then (1 : ℝ) else 0) = (∑ y, ∑ z, if A.Edge y z then (1 : ℝ) else 0) + ∑ y, ∑ z, if y ≠ z ∧ ¬A.Edge y z then (1 : ℝ) else 0 := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    by_cases ed : A.Edge y z
    · have ne : y ≠ z := ((A.edge y z).mp ed).1
      rw [if_pos ne, if_pos ed, if_neg fun h => h.2 ed, add_zero]
    · by_cases ne : y ≠ z
      · rw [if_pos ne, if_neg ed, if_pos ⟨ne, ed⟩, zero_add]
      · rw [if_neg ne, if_neg ed, if_neg fun h => ne h.1, add_zero]
  rw [n, t] at *
  norm_num at n s ⊢
  linarith

open Classical in
include hσ cb in
/-- **All faces of the hull are listed.** -/
theorem fk_cover (hy : admissible Y) (cap : Cap Y cap%) (fac : faces A.mask ⊆ A.tiles) {S : Finset Label} (hS : S ∈ A.tiles) : ∃ i, fk σ F i = S := by
  -- every edge lies in two faces
  have two : (∑ x, ∑ y, ∑ z, if triangle A.mask x y z then (1 : ℝ) else 0) = 204 := by
    have rot : (∑ x, ∑ y, ∑ z, if triangle A.mask x y z then (1 : ℝ) else 0) = ∑ y, ∑ z, ∑ x, if triangle A.mask x y z then (1 : ℝ) else 0 := by
      rw [sum_comm]; exact sum_congr rfl fun y _ => sum_comm
    rw [rot, show (204 : ℝ) = 2 * 102 by norm_num, ← edge_total (A := A) hσ cb, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    by_cases ed : A.Edge y z
    · obtain ⟨a, b, ab, h⟩ := card_eq_two.mp (A.two_incident hy (by norm_num) cap fac y z ed)
      rw [sum_apex (T := fun x y z => triangle A.mask x y z) ab (fun x => ?_) fun _ => (1 : ℝ), if_pos ed]
      · norm_num
      · have : x ∈ (univ.filter fun k => triangle A.mask y z k) ↔ x = a ∨ x = b := by rw [h]; simp
        rw [← this, mem_filter]
        exact ⟨fun t => ⟨mem_univ _, t.2.1, t.2.2.1, t.1, t.2.2.2.2.1, t.2.2.2.2.2, t.2.2.2.1⟩, fun t => ⟨t.2.2.2.1, t.2.1, t.2.2.1, t.2.2.2.2.2.2, t.2.2.2.2.1, t.2.2.2.2.2.1⟩⟩
    · rw [sum_none (T := fun x y z => triangle A.mask x y z) (fun x h => ed h.2.2.2.2.1) fun _ => (1 : ℝ), if_neg ed, mul_zero]
  have three : ∀ t ∈ A.tiles, fv (fun _ _ _ => 1) t = 3 := fun t ht => by
    obtain ⟨x, y, z, xy, xz, yz, rfl⟩ := card_eq_three.mp (A.tile_card ht)
    rw [fv_three _ (fun _ _ _ => rfl) xy yz xz]; norm_num
  have cnt := sum_fv A fac fun _ _ _ => (1 : ℝ)
  rw [sum_congr rfl three, two, sum_const, nsmul_eq_mul] at cnt
  have card : A.tiles.card = 34 := by
    have : (A.tiles.card : ℝ) = 34 := by linarith
    exact_mod_cast this
  have im : univ.image (fk σ F) = A.tiles := by
    refine eq_of_subset_of_card_le (fun S h => ?_) ?_
    · obtain ⟨i, -, rfl⟩ := mem_image.mp h; exact fk_tile hσ cb fac i
    · rw [card, card_image_of_injective _ fun i j h => fk_inj cb i j h, card_univ, Fintype.card_fin, cb.nT]
  rw [← im] at hS
  obtain ⟨i, -, h⟩ := mem_image.mp hS
  exact ⟨i, h⟩
end hull

/-! ### The bound -/
section bound
variable {Y : Config} {A : Faceted Y} {r : ℕ} (hσ : ∀ i j, adjacent A.mask (σ i) (σ j) = adjacent r i j) {E : List Ed} {F : List Fa}
  {Ns : List (ℕ × ℕ × ℕ)} (cb : Comb r E F Ns) {L : List Nd} {U : List ℕ} {tr : ℕ → ℕ → ℝ} {He : ℕ → ℕ → List ℕ}
/-- the remaining energy of a pair, the transfers with the multiplier -/
def eY (Y : Config) (σ : Equiv.Perm Label) (He : ℕ → ℕ → List ℕ) (y z : Label) : ℝ := (√(2 - 2 * product Y y z))⁻¹ - ser leg (He (nu σ y) (nu σ z)) (product Y y z)
def tY (Y : Config) (σ : Equiv.Perm Label) (L : List Nd) (U : List ℕ) (F : List Fa) (tr : ℕ → ℕ → ℝ) (x y z : Label) : ℝ :=
  tra Y σ L F tr x y z - mu L U (product Y y z) * quo (product Y y z) (product Y x y) (product Y x z)

theorem circ_tile (un : ∀ i, ‖Y i‖ = 1) (cap : Cap Y cap%) {S : Finset Label} (hS : S ∈ A.tiles) {a b c : Label} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (ab : product Y a b < 1) (ac : product Y a c < 1) :
    Circ ((180960000 : ℕ) / 100000000) (2 - 2 * product Y b c) ((2 - 2 * product Y a c) + (2 - 2 * product Y a b)) := by
  obtain ⟨n, d, hn, hd, on, -⟩ := A.tile_plane cap hS
  have ne : Y a ≠ Y b := fun h' => by
    have : product Y a b = 1 := by
      show ⟪Y a, Y b⟫ = (1 : ℝ)
      rw [h', real_inner_self_eq_norm_sq, un]; norm_num
    linarith
  exact circ_of ac ab (PhysicalFace.support_from_plane n (Y a) (Y b) (Y c) hn (un _) (un _) (un _) ne (on a ha) (on b hb) (on c hc) (by norm_num) hd.le (by norm_num))

include cb in
/-- the bound of a face for the hull -/
theorem face_geo (hy : admissible Y) (cap : Cap Y cap%) (HS : ∀ y z t, y < 19 → z < 19 → ser leg (He y z) t = ser leg (He z y) t)
    {m d : ℕ} {o : ℝ} {a : Fa} (ma : a ∈ F) (tl : {lb σ a.x1, lb σ a.x2, lb σ a.x3} ∈ A.tiles) (isS : isE E a.e1 a.x2 a.x3 = true ∧ isE E a.e2 a.x1 a.x3 = true ∧ isE E a.e3 a.x1 a.x2 = true)
    (fp : FaceP leg L U ((180960000 : ℕ) / 100000000) m d o (fun e => He (edAt E e).y (edAt E e).z) tr E a)
    (hr : ∀ e < E.length, InR L (edAt E e).lo (edAt E e).hi (product Y (lb σ (edAt E e).y) (lb σ (edAt E e).z))) :
    (a.k : ℝ) / 2 ^ 26 - (o + o + o) ≤ G Y (eY Y σ He) (tY Y σ L U F tr) (fun v => m / 2 ^ 10 + (ln d (nu σ v) : ℕ) / 2 ^ 10) (lb σ a.x1) (lb σ a.x2) (lb σ a.x3) +
      G Y (eY Y σ He) (tY Y σ L U F tr) (fun v => m / 2 ^ 10 + (ln d (nu σ v) : ℕ) / 2 ^ 10) (lb σ a.x2) (lb σ a.x1) (lb σ a.x3) +
      G Y (eY Y σ He) (tY Y σ L U F tr) (fun v => m / 2 ^ 10 + (ln d (nu σ v) : ℕ) / 2 ^ 10) (lb σ a.x3) (lb σ a.x1) (lb σ a.x2) := by
  obtain ⟨⟨a1, a2, a3⟩, d1, d2, d3⟩ := cb.lF _ ma
  obtain ⟨m1, m2, m3⟩ := cb.nF _ ma
  obtain ⟨g1, g2, g3⟩ := isS
  have sideE : ∀ e < E.length, ∀ u v, isE E e u v = true → u < 19 → v < 19 → InR L (edAt E e).lo (edAt E e).hi (product Y (lb σ u) (lb σ v)) ∧
      ∀ t, ser leg (He (edAt E e).y (edAt E e).z) t = ser leg (He u v) t := fun e he u v i a1 b1 => by
    have r := hr e he
    rcases isE_iff.mp i with ⟨i1, i2⟩ | ⟨i1, i2⟩
    · rw [i1, i2] at r ⊢
      exact ⟨r, fun t => rfl⟩
    · rw [i1, i2] at r ⊢
      exact ⟨prod_symm Y .. ▸ r, fun t => HS _ _ t b1 a1⟩
  obtain ⟨r1, h1⟩ := sideE _ m1 _ _ g1 a2 a3
  obtain ⟨r2, h2⟩ := sideE _ m2 _ _ g2 a1 a3
  obtain ⟨r3, h3⟩ := sideE _ m3 _ _ g3 a1 a2
  have T1 := tra_eq (Y := Y) (L := L) (tr := tr) (x := lb σ a.x1) (y := lb σ a.x2) (z := lb σ a.x3) cb ma (mem_sides.mpr (.inl rfl)) (nu_lb a1).symm (.inl ⟨(nu_lb a2).symm, (nu_lb a3).symm⟩)
  have T2 := tra_eq (Y := Y) (L := L) (tr := tr) (x := lb σ a.x2) (y := lb σ a.x1) (z := lb σ a.x3) cb ma (mem_sides.mpr (.inr (.inl rfl))) (nu_lb a2).symm (.inl ⟨(nu_lb a1).symm, (nu_lb a3).symm⟩)
  have T3 := tra_eq (Y := Y) (L := L) (tr := tr) (x := lb σ a.x3) (y := lb σ a.x1) (z := lb σ a.x2) cb ma (mem_sides.mpr (.inr (.inr rfl))) (nu_lb a3).symm (.inl ⟨(nu_lb a1).symm, (nu_lb a2).symm⟩)
  have p12 := prod_lt hy (i := lb σ a.x1) (j := lb σ a.x2) fun h => d1 (lb_inj a1 a2 h)
  have p13 := prod_lt hy (i := lb σ a.x1) (j := lb σ a.x3) fun h => d2 (lb_inj a1 a3 h)
  have p23 := prod_lt hy (i := lb σ a.x2) (j := lb σ a.x3) fun h => d3 (lb_inj a2 a3 h)
  have M1 : lb σ a.x1 ∈ ({lb σ a.x1, lb σ a.x2, lb σ a.x3} : Finset Label) := by simp
  have M2 : lb σ a.x2 ∈ ({lb σ a.x1, lb σ a.x2, lb σ a.x3} : Finset Label) := by simp
  have M3 : lb σ a.x3 ∈ ({lb σ a.x1, lb σ a.x2, lb σ a.x3} : Finset Label) := by simp
  have s21 := prod_symm Y (lb σ a.x2) (lb σ a.x1)
  have s31 := prod_symm Y (lb σ a.x3) (lb σ a.x1)
  have s32 := prod_symm Y (lb σ a.x3) (lb σ a.x2)
  have c1 := circ_tile hy.2 cap tl M1 M2 M3 p12 p13
  have c2 := circ_tile hy.2 cap tl M2 M1 M3 (s21 ▸ p12) p23
  have c3 := circ_tile hy.2 cap tl M3 M1 M2 (s31 ▸ p13) (s32 ▸ p23)
  rw [s21] at c2
  rw [s31, s32] at c3
  have fin := fp _ _ _ r1 r2 r3 p23 p13 p12 c1 c2 c3
  refine fin.trans (le_of_eq ?_)
  unfold G eY tY
  rw [T1, T2, T3]
  unfold CAP.Face.side qp
  beta_reduce
  rw [h1, h2, h3, nu_lb a1, nu_lb a2, nu_lb a3, s21, s31, s32]
  clear fin c1 c2 c3 T1 T2 T3 r1 r2 r3 fp h1 h2 h3
  generalize product Y (lb σ a.x1) (lb σ a.x2) = u
  generalize product Y (lb σ a.x1) (lb σ a.x3) = v
  generalize product Y (lb σ a.x2) (lb σ a.x3) = o
  unfold ang
  rw [quo_swap o, quo_swap v, quo_swap u, CAP.Face.angle_swap o, CAP.Face.angle_swap v, CAP.Face.angle_swap u]
  ring
end bound
end N19.Hull
