module

public import CAP.Pole.Check
public import CAP.TaylorModel.EmbSound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Soundness of the checks of the pole certificate

`Bd k1 R G` is the conclusion of a check: `G < 0`, or `R G² < 1` where the kind `1` is allowed. The theorems `chkA_sound`, `chkB_sound`,
`chk1_sound`, `chk3_sound`, `chk4_sound` and `chk5_sound` give it for all real values of the variables in the ranges of the
certificate where the constraint holds.
-/

@[expose] public section

namespace CAP.Pole
open CAP.TaylorModel

/-! ## Cuts -/

theorem runGo_spec {α : Type} {f : ℕ → ℕ → α → Bool} {stop : ℕ → Bool} {u : ℝ} (h1 : ∀ e, stop e = true → u ≤ e) :
    ∀ (l : List (ℕ × α)) (lo : ℕ), runGo f stop l lo = true → (lo : ℝ) ≤ u →
      (∃ a b p, a < b ∧ f a b p = true ∧ (a : ℝ) ≤ u ∧ u ≤ b ∧ lo ≤ a) ∨ (l = [] ∧ u ≤ lo)
  | [], lo, h, _ => .inr ⟨rfl, h1 lo h⟩
  | x :: l, lo, h, h0 => by
    have h' : (Nat.blt lo x.1 && (f lo x.1 x.2 && runGo f stop l x.1)) = true := h
    simp only [Bool.and_eq_true, Nat.blt_eq] at h'
    obtain ⟨g1, g2, g3⟩ := h'
    left
    rcases le_total u x.1 with k | k
    · exact ⟨lo, x.1, x.2, g1, g2, h0, k, le_rfl⟩
    · rcases runGo_spec h1 l x.1 g3 k with ⟨a, b, p, k1, k2, k3, k4, k5⟩ | ⟨_, k'⟩
      · exact ⟨a, b, p, k1, k2, k3, k4, g1.le.trans k5⟩
      · exact ⟨lo, x.1, x.2, g1, g2, h0, k', le_rfl⟩

theorem runC_spec {α : Type} {f : ℕ → ℕ → α → Bool} {stop : ℕ → Bool} {l : List (ℕ × α)} {lo : ℕ} (h : runC f stop l lo = true)
    {u : ℝ} (h0 : (lo : ℝ) ≤ u) (h1 : ∀ e, stop e = true → u ≤ e) :
    ∃ a b p, a < b ∧ f a b p = true ∧ (a : ℝ) ≤ u ∧ u ≤ b ∧ lo ≤ a := by
  cases l with
  | nil => exact absurd h Bool.false_ne_true
  | cons x l =>
    rcases runGo_spec h1 (x :: l) lo h h0 with h | ⟨h, _⟩
    · exact h
    · exact absurd h (by simp)

/-- The affine map of a cell. -/
noncomputable def aff (den lo hi : ℕ) (s : ℝ) : ℝ := ((lo + hi : ℕ) : ℝ) / ((2 * den : ℕ) : ℝ) + ((hi - lo : ℕ) : ℝ) / ((2 * den : ℕ) : ℝ) * s

theorem aff_surj {den lo hi : ℕ} (hd : 0 < den) (h : lo < hi) {u : ℝ} (h0 : (lo : ℝ) ≤ u * den) (h1 : u * den ≤ hi) :
    ∃ s ∈ Set.Icc (-1 : ℝ) 1, aff den lo hi s = u := by
  have d0 : (0 : ℝ) < den := by exact_mod_cast hd
  have w0 : (0 : ℝ) < (hi : ℝ) - lo := by have : (lo : ℝ) < hi := by exact_mod_cast h
                                          linarith
  refine ⟨(2 * (u * den) - lo - hi) / (hi - lo), ⟨?_, ?_⟩, ?_⟩
  · rw [le_div_iff₀ w0]; linarith
  · rw [div_le_iff₀ w0]; linarith
  · rw [aff, Nat.cast_sub h.le]
    push_cast
    field_simp
    ring

/-! ## The data -/

/-- The conditions on the parameters. -/
structure PData.Good (D : PData) : Prop where
  g1 : Good2 D.N1 0 D.S D.B D.W
  g3 : Good2 D.Nx D.Ny D.S D.B D.W
  hx : 2 ≤ D.Nx
  hy : 2 ≤ D.Ny
  hz : 2 ≤ D.Nz
  nx : D.Nx ≤ D.N1
  ny : D.Ny ≤ D.N1
  hd : 0 < D.den

variable {D : PData} (hD : D.Good)

/-- The models in one variable and in three variables. -/
noncomputable def PData.Good.M1 : Sem (ℝ × ℝ) := (two D.N1 0 D.S D.B D.W hD.g1).sem
noncomputable def PData.Good.P3 : Pat ((ℝ × ℝ) × ℝ) := three D.Nx D.Ny D.Nz D.S D.B D.W hD.g3
noncomputable def PData.Good.M3 : Sem ((ℝ × ℝ) × ℝ) := hD.P3.sem

/-- `T` encloses a function of one variable. -/
def PData.Good.E1 (T : TM) (f : ℝ → ℝ) : Prop := hD.M1.Enc T (fun z => f z.1)

theorem M1_c : hD.M1.c = D.c1 := rfl
theorem M3_c : hD.M3.c = D.c3 := rfl

theorem var1 (lo hi : ℕ) : hD.E1 (varTM D.c1 1 D.den lo hi) (aff D.den lo hi) := by
  intro ok
  have h1 : 1 ≤ D.N1 := by have := hD.hx; have := hD.nx; omega
  have h := (two D.N1 0 D.S D.B D.W hD.g1).varTM_sound (sl := 1) (one_kp hD.g1 h1) (by norm_num)
    (by show 1 < (2 * D.N1 + 1) * (2 * 0 + 1); omega) D.den lo hi ok
  refine h.congr fun z _ => ?_
  show _ + _ * (z.1 ^ (1 % (2 * D.N1 + 1)) * z.2 ^ (1 / (2 * D.N1 + 1))) = _
  rw [Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega), pow_one, pow_zero, mul_one]; rfl

theorem fst {T : TM} {f : ℝ → ℝ} (h : hD.E1 T f) : hD.M3.Enc (emb D.c1 D.c3 1 D.Nx T) (fun z => f z.1.1) := emb_fst hD.g1 hD.g3 hD.nx h
theorem snd {T : TM} {f : ℝ → ℝ} (h : hD.E1 T f) : hD.M3.Enc (emb D.c1 D.c3 D.s2 D.Ny T) (fun z => f z.1.2) := emb_snd hD.g1 hD.g3 hD.ny h

/-! ## Functions of the objects -/

/-- `1 / (1 + t²)` -/
noncomputable def iq (t : ℝ) : ℝ := (1 + t * t)⁻¹
/-- The cosine and the sine of the distance of a free point from the pole. -/
noncomputable def zz (t : ℝ) : ℝ := 1 - (iq t + iq t)
noncomputable def ss (t : ℝ) : ℝ := t * iq t + t * iq t

noncomputable def powR (s : ℝ) : ℕ → ℝ → List ℝ
  | 0, _ => []
  | n + 1, w => w :: powR s n (w * s)

noncomputable def PData.bF (D : PData) (t : ℝ) : ℝ := polyZ D.be (zz t) / 2 ^ D.S
noncomputable def PData.aF (D : PData) (t : ℝ) : ℝ := D.al / (6 * 2 ^ D.S) - D.bF t
/-- The normalized variables. -/
noncomputable def PData.nC (D : PData) (t : ℝ) : ℝ := (D.cp : ℝ) / D.cd * t - D.cq / D.cd
noncomputable def PData.nN (D : PData) (t : ℝ) : ℝ := (D.np : ℝ) / D.nd * t - D.nq / D.nd

/-- The coefficients for a free point: for the power `j` and for `k` the number `σ^k H_{j,k}(z)`. -/
noncomputable def PData.rowsF (D : PData) (H : List (List (List ℤ))) (t : ℝ) : List (List ℝ) :=
  H.map fun r => (List.zip (powR (ss t) (List.length (List.headD H [])) 1) r).map fun x => x.1 * (polyZ x.2 (zz t) / 2 ^ (D.S + 21))
/-- The coefficients for a corner or a plane. -/
noncomputable def PData.rowsP (D : PData) (H : List (List (List ℤ))) (a : ℝ) : List (List ℝ) :=
  H.map fun r => r.map fun p => polyZ p a / 2 ^ (D.S + 2 * D.S)

noncomputable def PData.poly (D : PData) (l : List ℤ) (a : ℝ) : ℝ := polyZ l a / 2 ^ D.S
/-- `s/4 - e - p/2` -/
noncomputable def PData.selfR (D : PData) (s e p : List ℤ) (a : ℝ) : ℝ :=
  1 / 4 * (polyZ s a / 2 ^ (D.S + 2 * D.S)) - (D.poly e a + 1 / 2 * D.poly p a)

theorem invSq_enc {M : Sem (ℝ × ℝ)} {t : TM} {f : ℝ × ℝ → ℝ} (h : M.Enc t f) : M.Enc (invSq M.c t) (fun z => iq (f z)) := by
  rw [invSq, withTM_apply, withTM_apply]; exact (h.rmul h).oneP.rinv

theorem norC_enc {t : TM} {f : ℝ → ℝ} (h : hD.E1 t f) : hD.E1 (D.norC t) (fun s => D.nC (f s)) := by
  rw [PData.norC, withTM_apply]
  exact ((h.ratQ (Int.ofNat D.cp) D.cd).rsub (Sem.cstQ_enc (Int.ofNat D.cq) D.cd)).congr fun z _ => by simp [PData.nC]

theorem norN_enc {t : TM} {f : ℝ → ℝ} (h : hD.E1 t f) : hD.E1 (D.norN t) (fun s => D.nN (f s)) := by
  rw [PData.norN, withTM_apply]
  exact ((h.ratQ (Int.ofNat D.np) D.nd).rsub (Sem.cstQ_enc (Int.ofNat D.nq) D.nd)).congr fun z _ => by simp [PData.nN]

theorem poly_enc {t : TM} {f : ℝ → ℝ} (h : hD.E1 t f) (l : List ℤ) : hD.E1 (hornE D.c1 t l) (fun s => D.poly l (f s)) := h.hornE l

theorem self_enc {t : TM} {f : ℝ → ℝ} (h : hD.E1 t f) (s e p : List ℤ) : hD.E1 (selfT D.c1 D.S t s e p) (fun x => D.selfR s e p (f x)) := by
  simp only [selfT, withTM_apply]
  have h1 := (h.hornR (2 * D.S) s).ratQ 1 4
  have h2 := (h.hornE p).ratQ 1 2
  exact ((h1.add ((h.hornE e).add h2).neg).rf).congr fun z _ => by
    simp only [PData.selfR, PData.poly, Int.cast_one]; push_cast; exact (sub_eq_add_neg _ _).symm

/-! ## The objects -/

noncomputable def powsP (c : Ctx) (s : TM) : ℕ → TM → List TM
  | 0, _ => []
  | n + 1, w => w :: powsP c s n (rmul c w s)

theorem powsTM_eq {R : Type} (c : Ctx) (s : TM) : ∀ (n : ℕ) (w : TM) (k : List TM → R), powsTM c s n w k = k (powsP c s n w)
  | 0, _, _ => rfl
  | n + 1, w, k => by
    show withTM (rmul c w s) (fun w' => powsTM c s n w' (fun l => k (w :: l))) = _
    rw [withTM_apply, powsTM_eq c s n]; rfl

theorem pows_enc {s : TM} {σ : ℝ → ℝ} (hs : hD.E1 s σ) : ∀ (n : ℕ) {w : TM} {ω : ℝ → ℝ}, hD.E1 w ω →
    ∃ F : List (ℝ → ℝ), List.Forall₂ hD.E1 (powsP D.c1 s n w) F ∧ ∀ x, F.map (fun f => f x) = powR (σ x) n (ω x)
  | 0, _, _, _ => ⟨[], .nil, fun _ => rfl⟩
  | n + 1, w, ω, h => by
    have h' : hD.E1 (rmul D.c1 w s) (fun x => ω x * σ x) := h.rmul hs
    obtain ⟨F, h1, h2⟩ := pows_enc hs n h'
    exact ⟨ω :: F, .cons h h1, fun x => by rw [List.map_cons, h2 x]; rfl⟩

theorem zip_enc {Z : TM} {ζ : ℝ → ℝ} (hZ : hD.E1 Z ζ) {A : ℝ → ℝ} : ∀ {pw : List TM} {F : List (ℝ → ℝ)}, List.Forall₂ hD.E1 pw F → ∀ r : List (List ℤ),
    ∃ G, List.Forall₂ hD.M3.Enc ((List.zip pw r).map fun x => emb D.c1 D.c3 1 D.Nx (rmul D.c1 x.1 (hornR D.c1 21 Z x.2))) G ∧
      ∀ z, G.map (fun f => f z) = (List.zip (F.map fun f => f z.1.1) r).map fun x => x.1 * (polyZ x.2 (ζ z.1.1) / 2 ^ (D.S + 21))
  | [], _, .nil, r => ⟨[], .nil, fun _ => rfl⟩
  | _ :: _, _ :: _, .cons _ _, [] => ⟨[], .nil, fun _ => rfl⟩
  | w :: pw, f :: F, .cons h hs, p :: r => by
    obtain ⟨G, h1, h2⟩ := zip_enc (A := A) hZ hs r
    refine ⟨(fun z => f z.1.1 * (polyZ p (ζ z.1.1) / 2 ^ (D.S + 21))) :: G, .cons (fst hD (f := fun s => f s * (polyZ p (ζ s) / 2 ^ (D.S + 21))) (h.rmul (hZ.hornR 21 p))) h1, fun z => ?_⟩
    rw [List.map_cons, h2 z]; rfl

/-- **A free point on a cell.** -/
theorem freeT_spec {R : Type} (H : List (List (List ℤ))) (lo hi : ℕ) (k : TM → TM → TM → TM → List (List TM) → R) :
    ∃ t I a b L F, freeT D H lo hi k = k t I a b L ∧ hD.M3.Enc t (fun z => aff D.den lo hi z.1.1) ∧
      hD.M3.Enc I (fun z => iq (aff D.den lo hi z.1.1)) ∧ hD.M3.Enc a (fun z => D.aF (aff D.den lo hi z.1.1)) ∧
      hD.M3.Enc b (fun z => D.bF (aff D.den lo hi z.1.1)) ∧ List.Forall₂ (List.Forall₂ hD.M3.Enc) L F ∧
      ∀ z, F.map (fun l => l.map fun f => f z) = D.rowsF H (aff D.den lo hi z.1.1) := by
  have ht := var1 hD lo hi
  have hI : hD.E1 (invSq D.c1 (varTM D.c1 1 D.den lo hi)) (fun s => iq (aff D.den lo hi s)) := invSq_enc ht
  have hZ : hD.E1 (oneM D.c1 (add D.c1 (invSq D.c1 (varTM D.c1 1 D.den lo hi)) (invSq D.c1 (varTM D.c1 1 D.den lo hi))))
      (fun s => zz (aff D.den lo hi s)) := (hI.add hI).oneM
  have hs : hD.E1 (add D.c1 (rmul D.c1 (varTM D.c1 1 D.den lo hi) (invSq D.c1 (varTM D.c1 1 D.den lo hi)))
      (rmul D.c1 (varTM D.c1 1 D.den lo hi) (invSq D.c1 (varTM D.c1 1 D.den lo hi)))) (fun s => ss (aff D.den lo hi s)) :=
    (ht.rmul hI).add (ht.rmul hI)
  have hb := hZ.hornE D.be
  have ha : hD.E1 (rf D.c1 (addC D.c1 (sgn D.al) (Nat.div (Int.natAbs D.al) 6) 1 (neg D.c1 (hornE D.c1
      (oneM D.c1 (add D.c1 (invSq D.c1 (varTM D.c1 1 D.den lo hi)) (invSq D.c1 (varTM D.c1 1 D.den lo hi)))) D.be))))
      (fun s => D.aF (aff D.den lo hi s)) := by
    refine ((hb.neg.addC (sgn D.al) (Nat.div (Int.natAbs D.al) 6) 1 (D.al / (6 * 2 ^ D.S)) ?_).rf).congr fun z _ => ?_
    · have h := Sem.ratZ_err (M := hD.M1) D.al (6 * 2 ^ D.S)
      have e : ratMag hD.M1.c D.al.natAbs (6 * 2 ^ D.S) = Nat.div (Int.natAbs D.al) 6 := by
        show (D.al.natAbs * 2 ^ D.S) / (6 * 2 ^ D.S) = D.al.natAbs / 6
        exact Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)
      rw [e] at h
      push_cast at h ⊢
      exact h
    · show -(polyZ D.be (zz (aff D.den lo hi z.1)) / 2 ^ D.S) + D.al / (6 * 2 ^ D.S) = D.aF (aff D.den lo hi z.1)
      rw [PData.aF, PData.bF]; ring
  have h1 : hD.E1 (constTM D.c1 false D.c1.twoS 0) (fun _ => 1) := Sem.Enc.one
  obtain ⟨Fp, p1, p2⟩ := pows_enc hD hs (List.length (List.headD H [])) h1
  have rows : ∀ H' : List (List (List ℤ)), ∃ F, List.Forall₂ (List.Forall₂ hD.M3.Enc)
      ((H'.map fun r => List.zip (powsP D.c1 (add D.c1 (rmul D.c1 (varTM D.c1 1 D.den lo hi) (invSq D.c1 (varTM D.c1 1 D.den lo hi)))
        (rmul D.c1 (varTM D.c1 1 D.den lo hi) (invSq D.c1 (varTM D.c1 1 D.den lo hi)))) (List.length (List.headD H []))
        (constTM D.c1 false D.c1.twoS 0)) r).map fun r => r.map fun x => emb D.c1 D.c3 1 D.Nx (rmul D.c1 x.1 (hornR D.c1 21
          (oneM D.c1 (add D.c1 (invSq D.c1 (varTM D.c1 1 D.den lo hi)) (invSq D.c1 (varTM D.c1 1 D.den lo hi)))) x.2))) F ∧
      ∀ z, F.map (fun l => l.map fun f => f z) = H'.map fun r => (List.zip (powR (ss (aff D.den lo hi z.1.1)) (List.length (List.headD H [])) 1) r).map
        fun x => x.1 * (polyZ x.2 (zz (aff D.den lo hi z.1.1)) / 2 ^ (D.S + 21)) := by
    intro H'
    induction H' with
    | nil => exact ⟨[], .nil, fun _ => rfl⟩
    | cons r H' ih =>
      obtain ⟨F, i1, i2⟩ := ih
      obtain ⟨G, j1, j2⟩ := zip_enc hD (A := aff D.den lo hi) hZ p1 r
      exact ⟨G :: F, .cons j1 i1, fun z => by rw [List.map_cons, List.map_cons, i2 z, j2 z, p2 z.1.1]⟩
  obtain ⟨F, f1, f2⟩ := rows H
  refine ⟨_, _, _, _, _, F, ?_, fst hD ht, fst hD hI, fst hD ha, fst hD (f := fun s => D.bF (aff D.den lo hi s)) hb, f1, f2⟩
  simp only [freeT, withTM_apply, powsTM_eq, mapTMM_eq]
  rfl

/-- **The polynomials of a corner or of a plane.** -/
theorem polysT_spec {R : Type} {t : TM} {f : ℝ → ℝ} (ht : hD.E1 t f) (k : List (List TM) → R) : ∀ H : List (List (List ℤ)),
    ∃ L F, polysT D t H k = k L ∧ List.Forall₂ (List.Forall₂ hD.M3.Enc) L F ∧ ∀ z, F.map (fun l => l.map fun f => f z) = D.rowsP H (f z.1.1) := by
  intro H
  have row : ∀ r : List (List ℤ), ∃ G, List.Forall₂ hD.M3.Enc (r.map fun p => emb D.c1 D.c3 1 D.Nx (hornR D.c1 (2 * D.S) t p)) G ∧
      ∀ z, G.map (fun f => f z) = r.map fun p => polyZ p (f z.1.1) / 2 ^ (D.S + 2 * D.S) := by
    intro r
    induction r with
    | nil => exact ⟨[], .nil, fun _ => rfl⟩
    | cons p r ih =>
      obtain ⟨G, h1, h2⟩ := ih
      exact ⟨_ :: G, .cons (fst hD (f := fun s => polyZ p (f s) / 2 ^ (D.S + 2 * D.S)) (ht.hornR (2 * D.S) p)) h1, fun z => by rw [List.map_cons, h2 z]; rfl⟩
  have all : ∃ F, List.Forall₂ (List.Forall₂ hD.M3.Enc) (H.map fun r => r.map fun p => emb D.c1 D.c3 1 D.Nx (hornR D.c1 (2 * D.S) t p)) F ∧
      ∀ z, F.map (fun l => l.map fun f => f z) = D.rowsP H (f z.1.1) := by
    induction H with
    | nil => exact ⟨[], .nil, fun _ => rfl⟩
    | cons r H ih =>
      obtain ⟨F, i1, i2⟩ := ih
      obtain ⟨G, j1, j2⟩ := row r
      exact ⟨G :: F, .cons j1 i1, fun z => by rw [List.map_cons, i2 z, j2 z]; rfl⟩
  obtain ⟨F, f1, f2⟩ := all
  refine ⟨_, F, ?_, f1, f2⟩
  unfold polysT
  rw [mapTMM_eq]
  simp only [withTM_apply]; rfl

/-- **The variable of an object** in the slot `sl`, for the coordinate `u`. -/
theorem objT_spec {R : Type} {nor : TM → TM} {ν : ℝ → ℝ} (hn : ∀ {t f}, hD.E1 t f → hD.E1 (nor t) (fun s => ν (f s))) {sl n : ℕ}
    {u : (ℝ × ℝ) × ℝ → ℝ} (he : ∀ {T f}, hD.E1 T f → hD.M3.Enc (emb D.c1 D.c3 sl n T) (fun z => f (u z))) (lo hi : ℕ) {f : TM → TM → TM} {φ : ℝ → ℝ}
    (hf : ∀ {t a g}, hD.E1 t g → hD.E1 a (fun s => ν (g s)) → hD.E1 (f t a) (fun s => φ (g s))) (k : TM → TM → TM → TM → R) :
    ∃ a t' a' b', objT D nor sl n lo hi f k = k a t' a' b' ∧ hD.E1 a (fun s => ν (aff D.den lo hi s)) ∧
      hD.M3.Enc t' (fun z => aff D.den lo hi (u z)) ∧ hD.M3.Enc a' (fun z => ν (aff D.den lo hi (u z))) ∧
      hD.M3.Enc b' (fun z => φ (aff D.den lo hi (u z))) := by
  have ht := var1 hD lo hi
  have ha := hn ht
  refine ⟨_, _, _, _, ?_, ha, he ht, he ha, he (hf ht ha)⟩
  simp only [objT, withTM_apply]

/-! ## The leaves -/

/-- The conclusion of a check. -/
def Bd (k1 : Bool) (R G : ℝ) : Prop := G < 0 ∨ (k1 = true ∧ R * (G * G) < 1)

theorem leaf_sound {k1 : Bool} {P : Pair} {X G : TM} {kind mu : ℕ} {xF GF AF BF g0 g1 g2 : (ℝ × ℝ) × ℝ → ℝ} (hX : hD.M3.Enc X xF) (hG : hD.M3.Enc G GF)
    (hA : hD.M3.Enc P.A AF) (hB : hD.M3.Enc P.B BF) (h0 : hD.M3.Enc P.g0 g0) (h1 : hD.M3.Enc P.g1 g1) (h2 : hD.M3.Enc P.g2 g2)
    (h : leafOK D.c3 D.s2 D.s3 k1 P X G kind mu = true) {z : (ℝ × ℝ) × ℝ} (hz : z ∈ hD.P3.D) (g : 0 ≤ g0 z + xF z * (g1 z + xF z * g2 z)) :
    Bd k1 (AF z - xF z * BF z) (GF z) := by
  simp only [leafOK, withTM_apply, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at h
  obtain ⟨hk, h⟩ := h
  have pos : ∀ {T : TM} {f : (ℝ × ℝ) × ℝ → ℝ}, hD.M3.Enc T f → pos3 D.c3 D.s2 D.s3 T = true → 0 < f z := by
    intro T f hT ok
    have ok1 : T.ok = true := by
      simp only [pos3, Bool.and_eq_true] at ok; exact ok.1
    exact pos3_sound hD.g3 hD.hx hD.hy hD.hz (hT ok1) ok z hz
  -- the function of the kind
  obtain ⟨f, F, hf, hF, hcon⟩ : ∃ f F, f = cond (Nat.beq kind 0) (neg D.c3 G) (oneM D.c3 (mul D.c3 (rsub D.c3 P.A (mul D.c3 X P.B)) (rmul D.c3 G G))) ∧
      hD.M3.Enc f F ∧ (0 < F z → Bd k1 (AF z - xF z * BF z) (GF z)) := by
    by_cases k0 : kind = 0
    · subst k0
      exact ⟨_, fun z => -GF z, rfl, hG.neg, fun h => .inl (by linarith)⟩
    · refine ⟨_, fun z => 1 - (AF z - xF z * BF z) * (GF z * GF z), rfl, ?_, fun h => .inr ⟨hk.resolve_left k0, by linarith⟩⟩
      rw [show Nat.beq kind 0 = false from Bool.eq_false_iff.mpr fun h => k0 (Nat.eq_of_beq_eq_true h), cond_false]
      exact ((hA.rsub (hX.mul hB)).mul (hG.rmul hG)).oneM
  rw [← hf] at h
  apply hcon
  by_cases m0 : mu = 0
  · subst m0
    exact pos hF h
  · rw [show Nat.beq mu 0 = false from Bool.eq_false_iff.mpr fun h => m0 (Nat.eq_of_beq_eq_true h), cond_false] at h
    have hg := h0.radd (hX.rmul (h1.radd (hX.mul h2)))
    have hm : hD.M3.Enc (smul D.c3 false mu 0 (radd D.c3 P.g0 (rmul D.c3 X (radd D.c3 P.g1 (mul D.c3 X P.g2)))))
        (fun z => (mu : ℝ) / 2 ^ D.S * (g0 z + xF z * (g1 z + xF z * g2 z))) := by
      refine hg.smul false mu 0 _ ?_
      rw [if_neg Bool.false_ne_true]
      show |(mu : ℝ) / 2 ^ D.S - mu / 2 ^ D.S| ≤ _
      rw [sub_self, abs_zero]; positivity
    have := pos (hF.rsub hm) h
    have : 0 ≤ (mu : ℝ) / 2 ^ D.S * (g0 z + xF z * (g1 z + xF z * g2 z)) := mul_nonneg (by positivity) g
    linarith

theorem xvar_enc (lo hi : ℕ) : hD.M3.Enc (xvar D.c3 D.s3 D.den lo hi) (fun z => aff D.den lo hi z.2 - 1) := by
  refine Sem.Enc.subOne (M := hD.M3) fun ok => ?_
  have e : D.s3 = slot3 D.Nx D.Ny 0 0 1 := by show (2 * D.Nx + 1) * (2 * D.Ny + 1) = _; simp [slot3]
  have h1 : 1 ≤ D.Nz := by have := hD.hz; omega
  have hk := three_kp (Nz := D.Nz) hD.g3 (i := 0) (j := 0) (l := 1) (by omega) (by omega) h1
  have hl := three_lt (Nz := D.Nz) hD.g3 (i := 0) (j := 0) (l := 1) (by omega) (by omega) h1
  rw [e] at ok ⊢
  have h := hD.P3.varTM_sound (sl := slot3 D.Nx D.Ny 0 0 1) hk (by rw [← e]; show (2 * D.Nx + 1) * (2 * D.Ny + 1) ≠ 0; positivity) hl D.den lo hi ok
  refine h.congr fun z _ => ?_
  have m : hD.P3.mon z (slot3 D.Nx D.Ny 0 0 1) = z.2 := by
    have := three_mon (Nz := D.Nz) hD.g3 (i := 0) (j := 0) (l := 1) (by omega) (by omega) z
    rw [show hD.P3 = three D.Nx D.Ny D.Nz D.S D.B D.W hD.g3 from rfl, this]; simp
  rw [m]; rfl

/-- **The cuts of `x`** at the point `(s, t)` of a pair of cells. -/
theorem runX_sound {k1 : Bool} {xe : ℕ} {P : Pair} {S : List TM} {l : List (ℕ × ℕ × ℕ)} (h : runX D k1 xe P S l = true) {F : List ((ℝ × ℝ) × ℝ → ℝ)}
    {G0 AF BF g0 g1 g2 : ℝ × ℝ → ℝ} (hS : List.Forall₂ hD.M3.Enc S F) (hG : hD.M3.Enc P.G0 fun z => G0 z.1) (hA : hD.M3.Enc P.A fun z => AF z.1)
    (hB : hD.M3.Enc P.B fun z => BF z.1) (h0 : hD.M3.Enc P.g0 fun z => g0 z.1) (h1 : hD.M3.Enc P.g1 fun z => g1 z.1)
    (h2 : hD.M3.Enc P.g2 fun z => g2 z.1) {V : ℝ × ℝ → List ℝ} (hV : ∀ z, F.map (fun f => f z) = V z.1) {p : ℝ × ℝ}
    (hp : p.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2 ∈ Set.Icc (-1 : ℝ) 1) {x : ℝ} (x0 : -1 ≤ x) (x1 : (x + 1) * D.den ≤ xe)
    (g : 0 ≤ g0 p + x * (g1 p + x * g2 p)) : Bd k1 (AF p - x * BF p) (clenR x (V p) + G0 p) := by
  have d0 : (0 : ℝ) < D.den := by exact_mod_cast hD.hd
  obtain ⟨lo, hi, t, lt, ok, u0, u1, -⟩ := runC_spec h (u := (x + 1) * D.den) (by push_cast; exact mul_nonneg (by linarith) d0.le)
    (fun e he => x1.trans (by exact_mod_cast (Nat.ble_eq.mp he)))
  obtain ⟨s, hs, e⟩ := aff_surj hD.hd lt u0 u1
  simp only [withTM_apply] at ok
  have hX := xvar_enc hD lo hi
  have hc := (Sem.clen_enc hX hS).radd hG
  have key := leaf_sound hD hX hc hA hB h0 h1 h2 ok (z := (p, s)) ⟨hp, hs⟩
  simp only [e, add_sub_cancel_right, hV] at key
  exact key g

/-! ## The families -/

include hD

theorem invSq_E1 {t : TM} {g : ℝ → ℝ} (h : hD.E1 t g) : hD.E1 (invSq D.c1 t) (fun s => iq (g s)) := invSq_enc h

theorem fourM_enc {I J : TM} {f g : (ℝ × ℝ) × ℝ → ℝ} (hI : hD.M3.Enc I f) (hJ : hD.M3.Enc J g) :
    hD.M3.Enc (fourM D.c3 I J) (fun z => 4 * (f z * g z)) := by
  rw [fourM, withTM_apply]; exact (hI.rmul hJ).natM 4

/-- The coefficients of the kernel for the second object with the normalized variable `v`. -/
theorem vec_enc {L : List (List TM)} {F : List (List ((ℝ × ℝ) × ℝ → ℝ))} (hL : List.Forall₂ (List.Forall₂ hD.M3.Enc) L F) {v : TM} {ν : (ℝ × ℝ) × ℝ → ℝ}
    (hv : hD.M3.Enc v ν) {Q : ℝ × ℝ → List (List ℝ)} {w : ℝ × ℝ → ℝ} (hQ : ∀ z, F.map (fun l => l.map fun f => f z) = Q z.1) (hw : ∀ z, ν z = w z.1) :
    ∃ H, List.Forall₂ hD.M3.Enc (vecP D.c3 v L) H ∧ ∀ z, H.map (fun f => f z) = vecR (w z.1) (Q z.1) := by
  obtain ⟨H, h1, h2⟩ := Sem.vecP_enc hv hL
  exact ⟨H, h1, fun z => by rw [h2 z, hQ z, hw z]⟩

/-- `R` of a free point and a corner. -/
noncomputable def rA (t T x : ℝ) : ℝ := 4 * (iq t * iq T) * (1 + t * T * (t * T)) - x * (4 * (iq t * iq T) * (t * T + t * T))

/-- **A free point and a corner.** -/
theorem chkA_sound {l : Cuts} (h : chkA D l = true) {t T x : ℝ} (t0 : 0 ≤ t) (t1 : t * D.den ≤ D.tE) (T0 : (D.cA : ℝ) ≤ T * D.den)
    (T1 : T * D.den ≤ D.cE) (x0 : -1 ≤ x) (x1 : x ≤ 1) (g : (D.sepN : ℝ) / D.sepD ≤ rA t T x) :
    Bd true (rA t T x) (clenR x (vecR (D.nC T) (D.rowsF D.HC t)) + D.aF t) := by
  have d0 : (0 : ℝ) < D.den := by exact_mod_cast hD.hd
  obtain ⟨lo, hi, l2, lt, ok, u0, u1, -⟩ := runC_spec h (u := t * D.den) (by push_cast; positivity) (fun e he => t1.trans (by exact_mod_cast (Nat.ble_eq.mp he)))
  obtain ⟨s, hs, e⟩ := aff_surj hD.hd lt u0 u1
  obtain ⟨tT, I, a, b, L, F, eq, h1, h2, h3, -, h5, h6⟩ := freeT_spec hD D.HC lo hi _
  rw [eq] at ok
  obtain ⟨lo', hi', lx, lt', ok, v0, v1, -⟩ := runC_spec ok (u := T * D.den) T0 (fun e he => T1.trans (by exact_mod_cast (Nat.ble_eq.mp he)))
  obtain ⟨s', hs', e'⟩ := aff_surj hD.hd lt' v0 v1
  obtain ⟨_d0, u, v, J, eq, -, k1, k2, k3⟩ := objT_spec hD (norC_enc hD) (snd hD) lo' hi' (φ := iq) (fun ht _ => invSq_E1 hD ht) _
  rw [eq] at ok
  simp only [vecH_eq, withTM_apply] at ok
  obtain ⟨H, m1, m2⟩ := vec_enc hD h5 k2 (Q := fun p => D.rowsF D.HC (aff D.den lo hi p.1)) (w := fun p => D.nC (aff D.den lo' hi' p.2)) h6 (fun _ => rfl)
  have d := fourM_enc hD h2 k3
  have p := h1.rmul k1
  have A := d.rmul (p.rmul p).oneP
  have B := d.rmul (p.add p)
  have key := runX_sound hD ok (p := (s, s')) (x := x) (V := fun p => vecR (D.nC (aff D.den lo' hi' p.2)) (D.rowsF D.HC (aff D.den lo hi p.1))) m1 (G0 := fun p => D.aF (aff D.den lo hi p.1)) h3
    (AF := fun p => 4 * (iq (aff D.den lo hi p.1) * iq (aff D.den lo' hi' p.2)) * (1 + aff D.den lo hi p.1 * aff D.den lo' hi' p.2 * (aff D.den lo hi p.1 * aff D.den lo' hi' p.2))) A
    (BF := fun p => 4 * (iq (aff D.den lo hi p.1) * iq (aff D.den lo' hi' p.2)) * (aff D.den lo hi p.1 * aff D.den lo' hi' p.2 + aff D.den lo hi p.1 * aff D.den lo' hi' p.2)) B
    (g0 := fun p => 4 * (iq (aff D.den lo hi p.1) * iq (aff D.den lo' hi' p.2)) * (1 + aff D.den lo hi p.1 * aff D.den lo' hi' p.2 * (aff D.den lo hi p.1 * aff D.den lo' hi' p.2)) - (((D.sepN : ℕ) : ℤ) : ℝ) / D.sepD)
    (A.rsub (Sem.cstQ_enc _ _))
    (g1 := fun p => -(4 * (iq (aff D.den lo hi p.1) * iq (aff D.den lo' hi' p.2)) * (aff D.den lo hi p.1 * aff D.den lo' hi' p.2 + aff D.den lo hi p.1 * aff D.den lo' hi' p.2))) B.neg
    (g2 := fun _ => 0) Sem.Enc.zero m2 ⟨hs, hs'⟩ x0 (by show (x + 1) * (D.den : ℝ) ≤ ((2 * D.den : ℕ) : ℝ); push_cast; nlinarith) (by
      simp only [e, e', Int.cast_natCast]
      rw [rA] at g; linarith)
  simp only [e, e'] at key
  exact key

/-- **A free point below a plane.** -/
theorem chkB_sound {l : Cuts} (h : chkB D l = true) {t κ x : ℝ} (t0 : 0 ≤ t) (t1 : t * D.den ≤ D.tE) (κ0 : (D.nA : ℝ) ≤ κ * D.den)
    (κ1 : κ * D.den ≤ D.nE) (x0 : -1 ≤ x) (x1 : x ≤ 1) (g : t * x ≤ κ) :
    Bd true (36 * iq t) (clenR x (vecR (D.nN κ) (D.rowsF D.HN t)) + D.bF t) := by
  have d0 : (0 : ℝ) < D.den := by exact_mod_cast hD.hd
  obtain ⟨lo, hi, l2, lt, ok, u0, u1, -⟩ := runC_spec h (u := t * D.den) (by push_cast; positivity) (fun e he => t1.trans (by exact_mod_cast (Nat.ble_eq.mp he)))
  obtain ⟨s, hs, e⟩ := aff_surj hD.hd lt u0 u1
  obtain ⟨tT, I, a, b, L, F, eq, h1, h2, -, h4, h5, h6⟩ := freeT_spec hD D.HN lo hi _
  rw [eq, withTM_apply] at ok
  obtain ⟨lo', hi', lx, lt', ok, v0, v1, -⟩ := runC_spec ok (u := κ * D.den) κ0 (fun e he => κ1.trans (by exact_mod_cast (Nat.ble_eq.mp he)))
  obtain ⟨s', hs', e'⟩ := aff_surj hD.hd lt' v0 v1
  obtain ⟨_d0, u, v, J, eq, -, k1, k2, -⟩ := objT_spec hD (norN_enc hD) (snd hD) lo' hi' (φ := fun t => t) (fun ht _ => ht) _
  rw [eq] at ok
  simp only [vecH_eq] at ok
  obtain ⟨H, m1, m2⟩ := vec_enc hD h5 k2 (Q := fun p => D.rowsF D.HN (aff D.den lo hi p.1)) (w := fun p => D.nN (aff D.den lo' hi' p.2)) h6 (fun _ => rfl)
  have key := runX_sound hD ok (p := (s, s')) (x := x) (V := fun p => vecR (D.nN (aff D.den lo' hi' p.2)) (D.rowsF D.HN (aff D.den lo hi p.1))) m1 (G0 := fun p => D.bF (aff D.den lo hi p.1)) h4
    (AF := fun p => ((36 : ℕ) : ℝ) * iq (aff D.den lo hi p.1)) (h2.natM 36) (BF := fun _ => 0) Sem.Enc.zero
    (g0 := fun p => aff D.den lo' hi' p.2) k1 (g1 := fun p => -aff D.den lo hi p.1) h1.neg
    (g2 := fun _ => 0) Sem.Enc.zero m2 ⟨hs, hs'⟩ x0 (by show (x + 1) * (D.den : ℝ) ≤ ((2 * D.den : ℕ) : ℝ); push_cast; nlinarith) (by simp only [e, e']; linarith)
  simp only [e, e', mul_zero, sub_zero] at key
  exact_mod_cast key

/-- **A corner opposite to a plane.** -/
theorem chk1_sound {l : Cuts} (h : chk1 D l = true) {T κ x : ℝ} (T0 : (D.cA : ℝ) ≤ T * D.den) (T1 : T * D.den ≤ D.cE) (κ0 : (D.nA : ℝ) ≤ κ * D.den)
    (κ1 : κ * D.den ≤ D.nE) (x0 : -1 ≤ x) (x1 : (x + 1) * D.den ≤ D.x1E) :
    clenR x (vecR (D.nN κ) (D.rowsP D.CN (D.nC T))) + (D.poly D.psi (D.nC T) + D.poly D.psn (D.nN κ)) < 0 := by
  obtain ⟨lo, hi, l2, lt, ok, u0, u1, -⟩ := runC_spec h (u := T * D.den) T0 (fun e he => T1.trans (by exact_mod_cast (Nat.ble_eq.mp he)))
  obtain ⟨s, hs, e⟩ := aff_surj hD.hd lt u0 u1
  obtain ⟨a, _d1, _d2, p, eq, h1, -, -, h4⟩ := objT_spec hD (norC_enc hD) (fst hD) lo hi (φ := fun t => D.poly D.psi (D.nC t)) (fun _ ha => poly_enc hD ha D.psi) _
  rw [eq] at ok
  obtain ⟨L, F, eq, h5, h6⟩ := polysT_spec hD h1 _ D.CN
  rw [eq] at ok
  obtain ⟨lo', hi', lx, lt', ok, v0, v1, -⟩ := runC_spec ok (u := κ * D.den) κ0 (fun e he => κ1.trans (by exact_mod_cast (Nat.ble_eq.mp he)))
  obtain ⟨s', hs', e'⟩ := aff_surj hD.hd lt' v0 v1
  obtain ⟨_d0, _d1, v, q, eq, -, -, k2, k3⟩ := objT_spec hD (norN_enc hD) (snd hD) lo' hi' (φ := fun t => D.poly D.psn (D.nN t)) (fun _ ha => poly_enc hD ha D.psn) _
  rw [eq] at ok
  simp only [vecH_eq, withTM_apply] at ok
  obtain ⟨H, m1, m2⟩ := vec_enc hD h5 k2 (Q := fun p => D.rowsP D.CN (D.nC (aff D.den lo hi p.1))) (w := fun p => D.nN (aff D.den lo' hi' p.2)) h6 (fun _ => rfl)
  have key := runX_sound hD ok (p := (s, s')) (x := x) (V := fun p => vecR (D.nN (aff D.den lo' hi' p.2)) (D.rowsP D.CN (D.nC (aff D.den lo hi p.1)))) m1 (G0 := fun p => D.poly D.psi (D.nC (aff D.den lo hi p.1)) + D.poly D.psn (D.nN (aff D.den lo' hi' p.2))) (h4.radd k3)
    (AF := fun _ => 0) Sem.Enc.zero (BF := fun _ => 0) Sem.Enc.zero (g0 := fun _ => 0) Sem.Enc.zero (g1 := fun _ => 0) Sem.Enc.zero
    (g2 := fun _ => 0) Sem.Enc.zero m2 ⟨hs, hs'⟩ x0 x1 (by simp)
  simp only [e, e'] at key
  rcases key with h | ⟨h, _⟩
  · exact h
  · exact absurd h Bool.false_ne_true

theorem gramT_spec {R : Type} {q p : TM} {f g : (ℝ × ℝ) × ℝ → ℝ} (hq : hD.M3.Enc q f) (hp : hD.M3.Enc p g) (n d : ℕ) (k : TM → TM → TM → R) :
    ∃ a b e, gramT D.c3 n d q p k = k a b e ∧ hD.M3.Enc a (fun z => 1 - (n : ℝ) / d * f z) ∧ hD.M3.Enc b (fun z => 2 * n / d * g z) ∧ hD.M3.Enc e (fun _ => -1) := by
  refine ⟨_, _, _, ?_, ((hq.ratQ (Int.ofNat n) d).oneM).congr fun z _ => ?_, (hp.ratQ (Int.ofNat (2 * n)) d).congr fun z _ => ?_, Sem.Enc.negOne⟩
  · simp only [gramT, withTM_apply]; rfl
  · simp
  · simp

/-- `R` of two corners. -/
noncomputable def r3 (t u x : ℝ) : ℝ := 4 * (iq t * iq u) * (t * t + u * u) - x * (4 * (iq t * iq u) * (t * u + t * u))

/-- **Two corners.** -/
theorem chk3_sound {l : Cuts} (h : chk3 D l = true) {t u x : ℝ} (t0 : (D.cA : ℝ) ≤ t * D.den) (tu : t ≤ u) (u1 : u * D.den ≤ D.cE) (x0 : -1 ≤ x)
    (x1 : (x + 1) * D.den ≤ D.xE) (g : 0 ≤ 1 - (D.k2N : ℝ) / D.k2D * (t * t + u * u) + x * (2 * D.k2N / D.k2D * (t * u) + x * -1)) :
    Bd true (r3 t u x) (clenR x (vecR (D.nC u) (D.rowsP D.CC (D.nC t))) + (D.poly D.eta (D.nC t) + D.poly D.eta (D.nC u))) := by
  have d0 : (0 : ℝ) < D.den := by exact_mod_cast hD.hd
  obtain ⟨lo, hi, l2, lt, ok, w0, w1, -⟩ := runC_spec h (u := t * D.den) t0 (fun e he => ((mul_le_mul_of_nonneg_right tu d0.le).trans u1).trans (by exact_mod_cast (Nat.ble_eq.mp he)))
  obtain ⟨s, hs, e⟩ := aff_surj hD.hd lt w0 w1
  obtain ⟨a, tT, _d2, I, eq, h1, h2, -, h4⟩ := objT_spec hD (norC_enc hD) (fst hD) lo hi (φ := iq) (fun ht _ => invSq_E1 hD ht) _
  rw [eq, withTM_apply, withTM_apply] at ok
  obtain ⟨L, F, eq, h5, h6⟩ := polysT_spec hD h1 _ D.CC
  rw [eq] at ok
  have he := fst hD (poly_enc hD h1 D.eta)
  obtain ⟨lo', hi', lx, lt', ok, v0, v1, -⟩ := runC_spec ok (u := u * D.den) (w0.trans (mul_le_mul_of_nonneg_right tu d0.le))
    (fun e he => u1.trans (by exact_mod_cast (Nat.ble_eq.mp he)))
  obtain ⟨s', hs', e'⟩ := aff_surj hD.hd lt' v0 v1
  obtain ⟨a', uT, v, J, eq, k0, k1, k2, k3⟩ := objT_spec hD (norC_enc hD) (snd hD) lo' hi' (φ := iq) (fun ht _ => invSq_E1 hD ht) _
  rw [eq] at ok
  simp only [vecH_eq, withTM_apply] at ok
  have hf := snd hD (poly_enc hD k0 D.eta)
  have q : hD.M3.Enc (radd D.c3 (rmul D.c3 tT tT) (rmul D.c3 uT uT)) _ := (h2.rmul h2).radd (k1.rmul k1)
  have p : hD.M3.Enc (rmul D.c3 tT uT) _ := h2.rmul k1
  obtain ⟨G0, G1, G2, eq, j0, j1, j2⟩ := gramT_spec hD q p D.k2N D.k2D _
  rw [eq] at ok
  obtain ⟨H, m1, m2⟩ := vec_enc hD h5 k2 (Q := fun p => D.rowsP D.CC (D.nC (aff D.den lo hi p.1))) (w := fun p => D.nC (aff D.den lo' hi' p.2)) h6 (fun _ => rfl)
  have d := fourM_enc hD h4 k3
  have key := runX_sound hD ok (p := (s, s')) (x := x) (V := fun p => vecR (D.nC (aff D.den lo' hi' p.2)) (D.rowsP D.CC (D.nC (aff D.den lo hi p.1)))) m1 (G0 := fun p => D.poly D.eta (D.nC (aff D.den lo hi p.1)) + D.poly D.eta (D.nC (aff D.den lo' hi' p.2))) (he.radd hf)
    (AF := fun p => 4 * (iq (aff D.den lo hi p.1) * iq (aff D.den lo' hi' p.2)) * (aff D.den lo hi p.1 * aff D.den lo hi p.1 + aff D.den lo' hi' p.2 * aff D.den lo' hi' p.2)) (d.rmul q)
    (BF := fun p => 4 * (iq (aff D.den lo hi p.1) * iq (aff D.den lo' hi' p.2)) * (aff D.den lo hi p.1 * aff D.den lo' hi' p.2 + aff D.den lo hi p.1 * aff D.den lo' hi' p.2)) (d.rmul (p.add p))
    (g0 := fun p => 1 - (D.k2N : ℝ) / D.k2D * (aff D.den lo hi p.1 * aff D.den lo hi p.1 + aff D.den lo' hi' p.2 * aff D.den lo' hi' p.2)) j0
    (g1 := fun p => 2 * D.k2N / D.k2D * (aff D.den lo hi p.1 * aff D.den lo' hi' p.2)) j1
    (g2 := fun _ => -1) j2 m2 ⟨hs, hs'⟩ x0 x1 (by simp only [e, e']; exact g)
  simp only [e, e'] at key
  exact key

/-- **Two planes.** -/
theorem chk4_sound {l : Cuts} (h : chk4 D l = true) {t u x : ℝ} (t0 : (D.nA : ℝ) ≤ t * D.den) (tu : t ≤ u) (u1 : u * D.den ≤ D.nE) (x0 : -1 ≤ x)
    (x1 : (x + 1) * D.den ≤ D.xE) (g : 0 ≤ 1 - (D.t2N : ℝ) / D.t2D * (t * t + u * u) + x * (2 * D.t2N / D.t2D * (t * u) + x * -1)) :
    clenR x (vecR (D.nN u) (D.rowsP D.NN (D.nN t))) + (D.poly D.xi (D.nN t) + D.poly D.xi (D.nN u)) < 0 := by
  have d0 : (0 : ℝ) < D.den := by exact_mod_cast hD.hd
  obtain ⟨lo, hi, l2, lt, ok, w0, w1, -⟩ := runC_spec h (u := t * D.den) t0 (fun e he => ((mul_le_mul_of_nonneg_right tu d0.le).trans u1).trans (by exact_mod_cast (Nat.ble_eq.mp he)))
  obtain ⟨s, hs, e⟩ := aff_surj hD.hd lt w0 w1
  obtain ⟨a, tT, _d2, eT, eq, h1, h2, -, h4⟩ := objT_spec hD (norN_enc hD) (fst hD) lo hi (φ := fun t => D.poly D.xi (D.nN t)) (fun _ ha => poly_enc hD ha D.xi) _
  rw [eq] at ok
  obtain ⟨L, F, eq, h5, h6⟩ := polysT_spec hD h1 _ D.NN
  rw [eq] at ok
  obtain ⟨lo', hi', lx, lt', ok, v0, v1, -⟩ := runC_spec ok (u := u * D.den) (w0.trans (mul_le_mul_of_nonneg_right tu d0.le))
    (fun e he => u1.trans (by exact_mod_cast (Nat.ble_eq.mp he)))
  obtain ⟨s', hs', e'⟩ := aff_surj hD.hd lt' v0 v1
  obtain ⟨_d0, uT, v, fT, eq, -, k1, k2, k3⟩ := objT_spec hD (norN_enc hD) (snd hD) lo' hi' (φ := fun t => D.poly D.xi (D.nN t)) (fun _ ha => poly_enc hD ha D.xi) _
  rw [eq] at ok
  simp only [vecH_eq, withTM_apply] at ok
  have q : hD.M3.Enc (radd D.c3 (rmul D.c3 tT tT) (rmul D.c3 uT uT)) _ := (h2.rmul h2).radd (k1.rmul k1)
  have p : hD.M3.Enc (rmul D.c3 tT uT) _ := h2.rmul k1
  obtain ⟨G0, G1, G2, eq, j0, j1, j2⟩ := gramT_spec hD q p D.t2N D.t2D _
  rw [eq] at ok
  obtain ⟨H, m1, m2⟩ := vec_enc hD h5 k2 (Q := fun p => D.rowsP D.NN (D.nN (aff D.den lo hi p.1))) (w := fun p => D.nN (aff D.den lo' hi' p.2)) h6 (fun _ => rfl)
  have key := runX_sound hD ok (p := (s, s')) (x := x) (V := fun p => vecR (D.nN (aff D.den lo' hi' p.2)) (D.rowsP D.NN (D.nN (aff D.den lo hi p.1)))) m1 (G0 := fun p => D.poly D.xi (D.nN (aff D.den lo hi p.1)) + D.poly D.xi (D.nN (aff D.den lo' hi' p.2))) (h4.radd k3)
    (AF := fun _ => 0) Sem.Enc.zero (BF := fun _ => 0) Sem.Enc.zero
    (g0 := fun p => 1 - (D.t2N : ℝ) / D.t2D * (aff D.den lo hi p.1 * aff D.den lo hi p.1 + aff D.den lo' hi' p.2 * aff D.den lo' hi' p.2)) j0
    (g1 := fun p => 2 * D.t2N / D.t2D * (aff D.den lo hi p.1 * aff D.den lo' hi' p.2)) j1
    (g2 := fun _ => -1) j2 m2 ⟨hs, hs'⟩ x0 x1 (by simp only [e, e']; exact g)
  simp only [e, e'] at key
  rcases key with h | ⟨h, _⟩
  · exact h
  · exact absurd h Bool.false_ne_true

/-- **A corner and a plane that contains it.** -/
theorem chk5_sound {l : Cuts} (h : chk5 D l = true) {t κ : ℝ} (t0 : (D.cA : ℝ) ≤ t * D.den) (t1 : t * D.den ≤ D.cE) (κ0 : (D.nA : ℝ) ≤ κ * D.den) (tp : 0 < t)
    (kd : 0 < D.kxD) (hk : t * κ ≤ (D.kxN : ℝ) / D.kxD) (cA : 0 < D.cA) :
    Bd true (16 * (t * t * iq t)) (clenR (t * κ) (vecR (D.nN κ) (D.rowsP D.CN (D.nC t))) + (D.selfR D.sC D.eta D.psi (D.nC t) + D.selfR D.sN D.xi D.psn (D.nN κ) + D.uN / D.uD)) := by
  have d0 : (0 : ℝ) < D.den := by exact_mod_cast hD.hd
  obtain ⟨lo, hi, l2, lt, ok, w0, w1, lo0⟩ := runC_spec h (u := t * D.den) t0 (fun e he => t1.trans (by exact_mod_cast (Nat.ble_eq.mp he)))
  obtain ⟨s, hs, e⟩ := aff_surj hD.hd lt w0 w1
  obtain ⟨a, tT, _d2, I, eq, h1, h2, -, h4⟩ := objT_spec hD (norC_enc hD) (fst hD) lo hi (φ := iq) (fun ht _ => invSq_E1 hD ht) _
  rw [eq, withTM_apply, withTM_apply] at ok
  obtain ⟨L, F, eq, h5, h6⟩ := polysT_spec hD h1 _ D.CN
  rw [eq] at ok
  have he := fst hD (self_enc hD h1 D.sC D.eta D.psi)
  simp only [withTM_apply] at ok
  obtain ⟨lo', hi', lx, lt', ok, v0, v1, -⟩ := runC_spec ok (u := κ * D.den) κ0 (fun e he => by
    have h := Nat.ble_eq.mp he
    have h' : (D.kxN : ℝ) * (D.den * D.den) ≤ D.kxD * (lo * e) := by exact_mod_cast h
    have kd' : (0 : ℝ) < D.kxD := by exact_mod_cast kd
    have lp : (0 : ℝ) < lo := by exact_mod_cast (cA.trans_le lo0)
    rw [le_div_iff₀ kd'] at hk
    have h2 : (D.kxD : ℝ) * (lo * (κ * D.den)) ≤ D.kxD * (lo * e) := by
      refine le_trans ?_ h'
      by_cases kn : 0 ≤ κ
      · have a1 := mul_le_mul_of_nonneg_right w0 (mul_nonneg kn d0.le)
        have a2 := mul_le_mul_of_nonneg_left a1 kd'.le
        have a3 := mul_le_mul_of_nonneg_right hk (mul_nonneg d0.le d0.le)
        calc (D.kxD : ℝ) * (lo * (κ * D.den)) ≤ D.kxD * (t * D.den * (κ * D.den)) := a2
          _ = t * κ * D.kxD * (D.den * D.den) := by ring
          _ ≤ _ := a3
      · have : (D.kxD : ℝ) * (lo * (κ * D.den)) ≤ 0 := by
          have : κ * D.den ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_le.mp kn).le d0.le
          exact mul_nonpos_of_nonneg_of_nonpos kd'.le (mul_nonpos_of_nonneg_of_nonpos lp.le this)
        exact this.trans (by positivity)
    exact le_of_mul_le_mul_left (le_of_mul_le_mul_left h2 kd') lp)
  obtain ⟨s', hs', e'⟩ := aff_surj hD.hd lt' v0 v1
  obtain ⟨_d0, uT, v, fT, eq, -, k1, k2, k3⟩ := objT_spec hD (norN_enc hD) (snd hD) lo' hi' (φ := fun t => D.selfR D.sN D.xi D.psn (D.nN t))
    (fun _ ha => self_enc hD ha D.sN D.xi D.psn) _
  rw [eq] at ok
  simp only [vecH_eq, withTM_apply] at ok
  cases lx with
  | nil => exact absurd ok Bool.false_ne_true
  | cons x lx =>
    obtain ⟨H, m1, m2⟩ := vec_enc hD h5 k2 (Q := fun p => D.rowsP D.CN (D.nC (aff D.den lo hi p.1))) (w := fun p => D.nN (aff D.den lo' hi' p.2)) h6 (fun _ => rfl)
    have hX := h2.rmul k1
    have hA := (((h2.rmul h2).rmul h4).natM 16)
    have hg := (Sem.cstQ_enc (M := hD.M3) (Int.ofNat D.kxN) D.kxD).rsub hX
    have hG0 := (he.radd k3).radd (Sem.cstQ_enc (M := hD.M3) D.uN D.uD)
    have key := leaf_sound hD hX ((Sem.clen_enc hX m1).radd hG0) hA Sem.Enc.zero hg Sem.Enc.zero Sem.Enc.zero ok (z := ((s, s'), 0)) ⟨⟨hs, hs'⟩, by norm_num⟩ (by
      simp only [e, e', mul_zero, add_zero]
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast]; linarith)
    simp only [e, e', m2, mul_zero, sub_zero] at key
    exact_mod_cast key

end CAP.Pole
