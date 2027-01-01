import N19.Table.Exclusion
import CAP.Census.Faces

/-! # The test of a batch of final paths excludes their triangulations -/
noncomputable section
namespace N19.Lab
open Finset CAP.Face.K CaseGeometry N19.Hull CAP.Census CAP.Slice
attribute [local irreducible] CAP.Face.pk

/-- the label of the vertex `i` of the triangulation `P` -/
def labN (K : ℕ) (L : Lb) (P i : ℕ) : ℕ := (L.l0.testBit (K * i + P)).toNat + 2 * (L.l1.testBit (K * i + P)).toNat + 4 * (L.l2.testBit (K * i + P)).toNat + 8 * (L.l3.testBit (K * i + P)).toNat
theorem lab_bits : ∀ b0 b1 b2 b3 : Bool, b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat < 16 ∧ b4 (b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat) = [b3, b2, b1, b0] := by decide
theorem key_bits : ∀ b0 b1 b2 b3 c0 c1 c2 c3 : Bool, b6 (b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * ((c0.toNat + 2 * c1.toNat + 4 * c2.toNat + 8 * c3.toNat) % 4)) =
    [c1, c0, b3, b2, b1, b0] := by decide

section
variable {T : Tri Label} {p : ℕ → Label} {K P : ℕ} {Ts : List ℕ} (S : Listing T 19 p (Ts.map (tri3 K P)))
include S
/-- the number of a point -/
def num (a : Label) : ℕ := (S.sur a).choose
theorem num_lt (a : Label) : num S a < 19 := (S.sur a).choose_spec.1
theorem p_num (a : Label) : p (num S a) = a := (S.sur a).choose_spec.2
theorem num_p {i : ℕ} (hi : i < 19) : num S (p i) = i := S.inj _ (num_lt S _) _ hi (p_num S _)
/-- a sum over the points by their numbers -/
theorem sum_num (f : ℕ → ℕ) : ∑ a, f (num S a) = ∑ v ∈ range 19, f v := by
  let e : Label ≃ Fin 19 := ⟨fun a => ⟨num S a, num_lt S a⟩, fun i => p i, fun a => p_num S a, fun i => Fin.ext (num_p S i.isLt)⟩
  exact (Equiv.sum_comp e fun w : Fin 19 => f w).trans (Fin.sum_univ_eq_sum_range f 19)
theorem face_of {X : ℕ} (hX : X ∈ Ts) : (fd K X 0 P < 19 ∧ fd K X 5 P < 19 ∧ fd K X 10 P < 19) ∧ T.adj (p (fd K X 0 P)) (p (fd K X 5 P)) ∧ T.ap (p (fd K X 0 P)) (p (fd K X 5 P)) = p (fd K X 10 P) :=
  S.face _ (List.mem_map.mpr ⟨X, hX, rfl⟩)
/-- the colour on the left of a directed edge -/
theorem left_bit (Z : ℕ) {i j : ℕ} (hi : i < 19) (hj : j < 19) (e : T.adj (p i) (p j)) : Lf 19 K Z Ts P i j ↔ Z.testBit (K * num S (T.ap (p i) (p j)) + P) = true := by
  constructor
  · rintro ⟨X, hX, s, hs, h1, h2, -, h3, h4⟩
    obtain ⟨⟨f1, f2, f3⟩, a, ap⟩ := face_of S hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · simp only at h1 h2 h3 h4; rw [← h1, ← h2, ap, num_p S f3]; exact h4
    · simp only at h1 h2 h3 h4
      have := T.ap_rot a; rw [ap] at this
      rw [← h1, ← h2, this, num_p S f1]; exact h4
    · simp only at h1 h2 h3 h4
      have := T.ap_rot' a; rw [ap] at this
      rw [← h1, ← h2, this, num_p S f2]; exact h4
  · intro h
    obtain ⟨t, ht, k, tn, ap⟩ := S.cov i hi j hj e
    obtain ⟨X, hX, rfl⟩ := List.mem_map.mp ht
    obtain ⟨⟨f1, f2, f3⟩, -, -⟩ := face_of S hX
    rcases tn with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp only [tri3] at h1 h2 h3 <;> rw [ap, h3, num_p S (by assumption)] at h
    · exact ⟨X, hX, (0, 5, 10), by simp, h1.symm, h2.symm, hj, f3, h⟩
    · exact ⟨X, hX, (5, 10, 0), by simp, h1.symm, h2.symm, hj, f1, h⟩
    · exact ⟨X, hX, (10, 0, 5), by simp, h1.symm, h2.symm, hj, f2, h⟩
open Classical in
/-- the key that the test computes -/
theorem key_eq (L : Lb) {X o o' o'' : ℕ} (h1 : fd K X o P < 19) (h2 : fd K X o' P < 19) (h3 : fd K X o'' P < 19) (e : T.adj (p (fd K X o' P)) (p (fd K X o'' P)))
    (ap : T.ap (p (fd K X o' P)) (p (fd K X o'' P)) = p (fd K X o P)) :
    kyB 19 K L Ts P X o o' o'' = b6 (ky T (fun a => labN K L P (num S a)) (p (fd K X o P)) (p (fd K X o' P)) (p (fd K X o'' P))) := by
  unfold ky beh
  rw [if_pos ap]
  beta_reduce
  rw [num_p S h1]
  unfold labN
  rw [key_bits]
  unfold kyB
  congr 1
  · rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact left_bit S _ h3 h2 (T.symm e)
  · congr 1
    rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact left_bit S _ h3 h2 (T.symm e)
end

variable {L : List CAP.Face.K.Nd} {hats : List ℕ} {oc : ℕ} {t u : Mx} {l : Lq} {K0 : ℕ}
set_option maxHeartbeats 1000000 in
/-- **A final path that passes the test is not the hull of a minimizer.** -/
theorem batch_excl (Kn : Known) (len : L.length = 50) (x0 : CAP.Face.pt L 0 ≤ 2 * cap% ^ 2 - 1) (x1 : (2 - sep% ^ 2) / 2 ≤ CAP.Face.pt L 49) (W : Tbl L hats oc t u l K0) {cc : ℕ} (hcc : cc < 2 ^ 20) {G : ℤ}
    (hG : G = ∑ k ∈ range 6, gk l k)
    (nm : (304194437875691955 : ℤ) + 34 * K0 * 16777216 + 102 * (oc + 65535 * 240 * 8388608) + 19 * G * 16777216 + 6908435304716 * (19 * l.m) + (1048575 - cc) * 137438953472 ≤
      240 * (ln l.ks 0 * 262144) + 34 * 36028797018963968 + 19 * 137438953472)
    {fs : List ℕ} {K m δ U : ℕ} (hK : K = 32 * m) (hδ : 0 < δ) (d31 : δ < 31) (hf : δ + fs.length = 34) {La : Lb} (h : batK 19 34 K δ t u cc La fs U = true)
    {Y : Config} (hY : minimizes Y) {A : Faceted Y} {T : Tri Label} (c : Compat A T) {r : ℕ → Label} {i g : ℕ} (hi : i < m) (hg : g < 32) (hE : Ended 32 5 T 19 δ fs.length r fs (m * g + i))
    (hU : U.testBit (32 * i + g) = false) : False := by
  unfold batK at h
  rw [frL_eq, Bool.and_eq_true] at h
  obtain ⟨ha, ht⟩ := h
  have hP : 32 * i + g < K := by omega
  obtain ⟨p, S⟩ := Ended.listing hK (by norm_num) (Fintype.card_fin 19) hδ d31 hi hg hE (acK_sound hP hU ha)
  generalize hTs : tsL K (rts K δ δ) fs = Ts at *
  generalize 32 * i + g = P at *
  have lT : Ts.length = 34 := by rw [← hTs, tsL_len, rts_len, hf]
  have mem : ∀ d < 34, Ts.getD d 0 ∈ Ts := fun d hd => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
  obtain ⟨q, q1, q2, q3⟩ := tabK_sound (by norm_num) lT (by norm_num) hcc ht hP hU fun X hX => (face_of S hX).1
  let lab : Label → ℕ := fun a => labN K La P (num S a)
  have lb : ∀ v, lbB K La P v = b4 (labN K La P v) := fun v => ((lab_bits _ _ _ _).2).symm
  let F : Fin 34 → Label × Label × Label := fun d => (p (fd K (Ts.getD d 0) 0 P), p (fd K (Ts.getD d 0) 5 P), p (fd K (Ts.getD d 0) 10 P))
  refine table_excl Kn len x0 x1 W hG nm hY c (lab := lab) (fun v => (lab_bits _ _ _ _).1) (F := F) (fun d => (face_of S (mem d d.isLt)).2) (fun x y a => ?_) (q := fun d => q d) (fun d => ?_) (fun v => ?_) ?_
  · -- every triangle is in the list
    have a' : T.adj (p (num S x)) (p (num S y)) := by rw [p_num S, p_num S]; exact a
    obtain ⟨t, ht, k, tn, ap⟩ := S.cov _ (num_lt S x) _ (num_lt S y) a'
    obtain ⟨X, hX, rfl⟩ := List.mem_map.mp ht
    obtain ⟨d, hd, rfl⟩ := List.getElem_of_mem hX
    rw [p_num S, p_num S] at ap
    refine ⟨⟨d, by omega⟩, ?_⟩
    have gd : Ts.getD d 0 = Ts[d] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd]; rfl
    show ({p (fd K (Ts.getD d 0) 0 P), p (fd K (Ts.getD d 0) 5 P), p (fd K (Ts.getD d 0) 10 P)} : Finset Label) = _
    rw [gd, ap]
    rcases tn with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp only [tri3] at h1 h2 h3 <;> rw [h3, ← h1, ← h2, p_num S, p_num S]
    · exact set_rot.symm
    · exact set_rot
  · -- the values
    obtain ⟨z, k1, k2, k3, pm, ev⟩ := q1 d d.isLt
    refine ⟨z, k1, k2, k3, ?_, ev⟩
    obtain ⟨⟨f1, f2, f3⟩, a, ap⟩ := face_of S (mem d d.isLt)
    have a2 := T.ap_adj a; rw [ap] at a2
    have a3 := T.ap_adj' a; rw [ap] at a3
    have r2 := T.ap_rot a; rw [ap] at r2
    have r3 := T.ap_rot' a; rw [ap] at r3
    rw [key_eq S La f1 f2 f3 a2 r2, key_eq S La f2 f3 f1 a3 r3, key_eq S La f3 f1 f2 a ap] at pm
    exact pm
  · have := q2 _ (num_lt S v)
    rw [lb] at this; exact this
  · have s1 : ∑ d : Fin 34, q d = ∑ d ∈ range 34, q d := Fin.sum_univ_eq_sum_range q 34
    have s2 : ∑ v, look u (b4 (lab v)) = ∑ v ∈ range 19, look u (lbB K La P v) :=
      (sum_num S fun v => look u (b4 (labN K La P v))).trans (sum_congr rfl fun v _ => by rw [lb])
    rw [s1, s2]; exact q3
end N19.Lab
