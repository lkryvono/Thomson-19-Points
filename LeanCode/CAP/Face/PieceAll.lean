module

public import CAP.Face.PieceSound
public import CAP.Face.PieceTop

/-! # What a certificate proves about one triangulation, before the geometry -/

@[expose] public noncomputable section
namespace CAP.Face
open Real K

local notation "W" => (18446744073709551616 : ℕ)
local notation "B" => (4294967296 : ℕ)
attribute [local irreducible] pk

/-- **All facts about the shared constants.** -/
structure CtP (φ : ℕ → ℝ → ℝ) (Kc D n' : ℕ) (L : List Nd) (R : List Row) (hats : List ℕ) (p : ℕ → ℝ) (s : ℕ) (K : Ct) : Prop where
  cube : ∃ X E S T D V A Q R', CubeP Kc 50 X E S T K.far L K.tb D V A Q R' hats
  lay : LayP K.LL K.H4
  h30 : K.H30 = pk B NL fun _ => 3221225472
  on : K.ON = pk W K.N fun _ => 1
  side : ∃ N, SideTabs φ N K.far L R K.lo K.TT K.Ks s
  rt : RtP 50 R hats K.rt K.HU
  ou : ∃ V Q iv ic l l', OuP φ n' (2 * D) p K.TO V Q iv ic l l' K.ou
  n0 : 0 < n'
  lT : K.TT.length = D
  lO : K.TO.length = D
  ho : K.off + K.cst ≤ 144115188075855872
  hc : K.cst ≤ 4503599627370496

theorem hl_congr : ∀ {T T' : List Lg} {ps qs : List ℕ}, T.length = T'.length → hl T ps qs = hl T' ps qs := by
  intro T
  induction T with
  | nil => intro T' ps qs h; cases T' with
    | nil => rfl
    | cons t T' => simp at h
  | cons t T ih =>
    intro T' ps qs h
    cases T' with
    | nil => simp at h
    | cons t' T' => cases ps <;> cases qs <;> simp only [hl]
                    rw [ih (by simpa using h)]

/-! ### The sums -/
def rtP (i : ℕ) (r : List (ℕ × ℕ)) : ℕ := (r.map fun x => lw x.1 i).sum
def rtQ (r : List (ℕ × ℕ)) : ℕ := (r.map fun x => 2 * x.2).sum
theorem rowT_sound {i : ℕ} {f : ℕ → ℕ → Bool} : ∀ {r : List (ℕ × ℕ)} {s t : ℕ}, rowT i f r s t = true → f (s + rtP i r) (t + rtQ r) = true := by
  intro r
  induction r with
  | nil => intro s t h; exact h
  | cons x r ih =>
    intro s t h
    have h : frc (s + lw x.1 i) (fun s' => frc (t + 2 * x.2) fun t' => rowT i f r s' t') = true := h
    simp only [frc_eq] at h
    have := ih h
    simp only [rtP, rtQ, List.map_cons, List.sum_cons] at this ⊢
    rwa [← add_assoc, ← add_assoc]
theorem traceK_sound {R : List (List (ℕ × ℕ))} {f : ℕ → ℕ → Bool} : ∀ {n s t : ℕ}, traceK R n f s t = true →
    f (s + ∑ i ∈ Finset.range n, rtP i (rowAt R i)) (t + ∑ i ∈ Finset.range n, rtQ (rowAt R i)) = true := by
  intro n
  induction n with
  | zero => intro s t h; exact h
  | succ n ih =>
    intro s t h
    have h : rowT n (fun s t => traceK R n f s t) (rowAt R n) s t = true := h
    have := ih (rowT_sound h)
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    rwa [add_assoc, add_assoc, add_comm (rtP n _), add_comm (rtQ _)] at this
theorem sumL_sound {d : ℕ} {f : ℕ → Bool} : ∀ {n s : ℕ}, sumL d n f s = true → f (s + ∑ i ∈ Finset.range n, ln d i) = true := by
  intro n
  induction n with
  | zero => intro s h; exact h
  | succ n ih =>
    intro s h
    have h : frc (s + ln d n) (fun s => sumL d n f s) = true := h
    rw [frc_eq] at h
    have := ih h
    rw [Finset.sum_range_succ]
    rwa [add_assoc, add_comm (ln d n)] at this

/-- offset of a side vector -/
def ofs (K : Ct) (s : ℕ) : ℝ := (K.off + K.cst : ℕ) / 2 ^ 50 + 65535 * s / 2 ^ 27

/-- **What a certificate proves**, for the triangulation given by its faces: rows `RR` of the harmonic part, transfers `tr` of the edges, the bounds of
the faces and of the outer pairs, and the final test. -/
theorem piece_all {φ : ℕ → ℝ → ℝ} {Kc D n' : ℕ} {L : List Nd} {R : List Row} {hats : List ℕ} {p : ℕ → ℝ} {s : ℕ} {K : Ct} (P : CtP φ Kc D n' L R hats p s K)
    {c : Pc} {fin : ℕ → ℕ → ℕ → ℕ → ℕ → Bool} (hLa : ∀ l ∈ c.La, ColOK K.N l) (hAd : ∀ ad ∈ c.Ad, AdOK K.N ad) (b0 : c.sh.bas < W ^ 50) (l0 : c.sh.lc < W ^ 50)
    (h : pieceK K c fin = true) :
    ∃ (RR : List (List (ℕ × ℕ))) (tr : ℕ → ℕ → ℝ), (∀ i < K.N, RowP K.N i c.La (c.Ad.getD i []) (rowAt RR i)) ∧ c.La.length = D ∧
      (∀ x ∈ c.Ns, ∀ t : ℝ, p 0 ≤ t → t ≤ p n' → (x.2.2 : ℝ) / 2 ^ 50 ≤ (√(2 - 2 * t))⁻¹ - ser φ (hp K.TT RR x.1 x.2.1) t) ∧
      (∀ a ∈ c.F, (isE c.E a.e1 a.x2 a.x3 = true ∧ isE c.E a.e2 a.x1 a.x3 = true ∧ isE c.E a.e3 a.x1 a.x2 = true) ∧
        FaceP φ L (uL 50 c.nu hats) ((Kc : ℝ) / 100000000) c.m c.d (ofs K s) (fun e => hp K.TT RR (edAt c.E e).y (edAt c.E e).z) tr c.E a) ∧
      fin (c.Ns.map fun x => x.2.2).sum (c.F.map fun a => a.k).sum (∑ i ∈ Finset.range K.N, rtP i (rowAt RR i)) (∑ i ∈ Finset.range K.N, rtQ (rowAt RR i))
        (∑ i ∈ Finset.range K.N, ln c.d i) = true := by
  obtain ⟨X, E, S, T, D', V, A, Q, R', C⟩ := P.cube
  obtain ⟨N, Sd⟩ := P.side
  obtain ⟨V', Q', iv, ic, l, l', O⟩ := P.ou
  unfold pieceK at h
  simp only [band_iff] at h
  obtain ⟨⟨h1, h2, h3, h4⟩, h⟩ := h
  have h1 := Nat.le_of_ble_eq_true h1
  have h2 := Nat.le_of_ble_eq_true h2
  have h3 := (Nat.eq_of_beq_eq_true h3).trans P.rt.len
  have h4 := Nat.eq_of_beq_eq_true h4
  obtain ⟨sl, h, sl1, sl2⟩ := bases_sound P.h30 h1 h2 (fun t ht => h3 ▸ C.ok t ht) h
  rw [band_iff] at h
  obtain ⟨g, h⟩ := h
  have Sh := shT_sound P.rt le_rfl h2 b0 l0 g
  obtain ⟨RR, h, -, rows⟩ := rowsS_sound (n := K.N) P.on hLa hAd le_rfl h
  obtain ⟨XL, h, -, ed⟩ := edges_sound Sd P.ho P.hc (by rw [Sd.len]; exact Sh) h
  obtain ⟨h, out⟩ := outers_sound O P.n0 h
  choose! tr htr using ed
  obtain ⟨h, fa⟩ := faces_sound C rfl P.lay h3 sl1 sl2 (o := ofs K s) (He := fun e => hp K.TT RR (edAt c.E e).y (edAt c.E e).z) (tr := tr) htr h
  have h := traceK_sound (f := fun s t => sumL c.d K.N (fun w => fin (0 + (c.Ns.map fun x => x.2.2).sum) (0 + (c.F.map fun a => a.k).sum) s t w) 0) h
  have h := sumL_sound h
  simp only [zero_add] at h
  refine ⟨RR, tr, rows, h4.trans P.lT, fun x hx t t0 t1 => ?_, fa, h⟩
  have := out x hx t t0 t1
  unfold hp at this ⊢
  rwa [hl_congr (T' := K.TT) (P.lO.trans P.lT.symm)] at this
end CAP.Face
