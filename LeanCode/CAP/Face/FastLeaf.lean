module

public import CAP.Face.FastFace
public import CAP.Face.TightKernel

/-! # What a leaf proves about one triangulation, before the geometry -/

@[expose] public noncomputable section
namespace CAP.Face
open Real K

local notation "W" => (18446744073709551616 : ℕ)
local notation "B" => (4294967296 : ℕ)
attribute [local irreducible] pk

/-- **All facts about the constants of the fast test.** `oc`: offset of a side, `o1`, `o2`: offsets of the coefficients, `s0`: sum of the hats of a system of knots. -/
structure CqP (φ : ℕ → ℝ → ℝ) (Kc far n' : ℕ) (L : List Nd) (R : List Row) (hats : List ℕ) (p : ℕ → ℝ) (s0 o1 o2 oc : ℕ) (q : Cq) : Prop where
  cube : ∃ X E S T D V A Q R', CubeP Kc 50 X E S T far L (q.tq.map tbOf) D V A Q R' hats
  lay : ∃ H4, LayP q.LL H4
  h30 : q.H30 = pk B NL fun _ => 3221225472
  mc : McP q.mc
  e1 : q.o1 = 9223372036854775808 + o1
  e2 : q.o2 = 9223372036854775808 + o2
  h1 : o1 < 1073741824
  h2 : o2 < 1073741824
  sc : ∃ bb hk gk e, ScP 50 far o1 o2 oc R hats q.sc bb hk gk e
  eg : EgP s0 R q.eg
  T : TabR φ 12 far L R
  len : L.length = 50
  hl : hats.length = 6
  og : ∃ V Q iv ic l l', OuR φ n' 12 p V Q iv ic l l' ∧ OgP n' o1 o2 q.og V Q iv ic l l'
  n0 : 0 < n'
  ho : oc ≤ 144115188075855872
  hX : q.hX = pk B (100 * 51) fun _ => 4026531840
  hK : q.hK = pk B 34 fun _ => 2147483648
  t67 : q.t67 = pk 256 51 fun _ => 77
  h7 : q.h7 = pk 256 51 fun _ => 128
  tc : ∀ a < 50, (q.tq.getD a tq0).c = 32 * a
  tl : q.tq.length = 50

theorem l8_dg (T i : ℕ) : l8 T i = dg 256 T i := by
  show (T >>> (8 * i)) % 256 = _
  unfold dg; rw [Nat.shiftRight_eq_div_pow, pow_mul]; norm_num
theorem ln_dg' (T i : ℕ) : ln T i = dg B T i := by rw [ln_eq]; norm_num
/-- the ends of the ranges are at most 50 -/
theorem hi_le {hi : ℕ} (h1 : noB hi (pk 256 51 fun _ => 128) = true) (h2 : noB (hi + pk 256 51 fun _ => 77) (pk 256 51 fun _ => 128) = true) : ∀ e < 51, l8 hi e ≤ 50 := by
  rw [noB_iff] at h1 h2
  have w : (2 : ℕ) ^ 8 = 256 := by norm_num
  have a1 : ∀ e < 51, dg 256 hi e < 128 := fun e he => by
    have := zero_dg (w := 8) (by norm_num) (n := 51) (x := hi) (h := fun _ => 128) (fun _ _ => by norm_num) (by rw [w]; exact h1) e he
    rw [w] at this
    exact lt_of_high (w := 8) (k := 7) (by norm_num) (dg_lt (by norm_num) _ _) this
  have a2 : ∀ e < 51, dg 256 (hi + pk 256 51 fun _ => 77) e < 128 := fun e he => by
    have := zero_dg (w := 8) (by norm_num) (n := 51) (x := hi + pk 256 51 fun _ => 77) (h := fun _ => 128) (fun _ _ => by norm_num) (by rw [w]; exact h2) e he
    rw [w] at this
    exact lt_of_high (w := 8) (k := 7) (by norm_num) (dg_lt (by norm_num) _ _) this
  intro e he
  have key : dg 256 (hi + pk 256 51 fun _ => 77) e = dg 256 hi e + 77 := by
    have d : hi + pk 256 51 (fun _ => 77) = pk 256 51 (fun e => dg 256 hi e + 77) + 256 ^ 51 * (hi / 256 ^ 51) := by
      have s : pk 256 51 (dg 256 hi) = hi % 256 ^ 51 := by
        rw [← pk_dg (Nat.mod_lt hi (show 0 < 256 ^ 51 by positivity))]
        exact pk_congr fun i hi => by rw [dg_mod hi]
      rw [← pk_add, s]
      have := Nat.mod_add_div hi (256 ^ 51)
      omega
    rw [d, ← dg_mod he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (pk_lt fun i hi => by have := a1 i hi; omega), dg_pk (fun i hi => by have := a1 i hi; omega) he]
  have := a2 e he
  rw [l8_dg]; omega

/-- the pairs that are no edges -/
theorem outsF_sound {g : Og} {S : S6} {ks : ℕ} {f : ℕ → Bool} : ∀ {N : List (ℕ × ℕ)} {i s : ℕ}, outsF g S ks f (qN N i) s = true →
    f (s + ∑ k ∈ Finset.range N.length, ln ks (i + k)) = true ∧
      ∀ k < N.length, allB (pairE S g.t g.B g.K (64 * (20 * (N.getD k (0, 0)).1 + (N.getD k (0, 0)).2)) - ln ks (i + k) * 262144 * g.O) g.H = true := by
  intro N
  induction N with
  | nil => intro i s h; have h : f s = true := h; exact ⟨by simpa using h, fun k hk => by simp at hk⟩
  | cons p N ih =>
    intro i s h
    have h : (allB (pairE S g.t g.B g.K (64 * (20 * p.1 + p.2)) - ln ks i * 262144 * g.O) g.H && outsF g S ks f (qN N (i + 1)) (s + ln ks i)) = true := h
    rw [Bool.and_eq_true] at h
    obtain ⟨i1, i2⟩ := ih h.2
    refine ⟨?_, fun k hk => ?_⟩
    · rw [List.length_cons, Finset.sum_range_succ', add_zero, add_comm (∑ k ∈ _, _), ← add_assoc]
      refine Eq.trans (congrArg f (congrArg (s + ln ks i + ·) (Finset.sum_congr rfl fun k _ => ?_))) i1
      rw [show i + (k + 1) = i + 1 + k by ring]
    · cases k with
      | zero => simpa using h.1
      | succ k => have := i2 k (by simpa using hk); rw [show i + (k + 1) = i + 1 + k by ring]; simpa using this

/-- the further coefficients of the balls: degree 1 and 2 -/
def balA (D E F : Bq → ℕ → ℕ → ℕ) (l : List (ℕ × Bq)) (k i j : ℕ) : ℤ :=
  if k = 0 then ((l.map fun p => p.1 * D p.2 i j).sum : ℕ) - ((l.map fun p => p.1 * E p.2 i j).sum : ℕ) else if k = 1 then ((l.map fun p => p.1 * F p.2 i j).sum : ℕ) else 0
def fd0 : Fd := ⟨0, 0, 0, 0, 0, 0, false, false, false⟩
/-- the weights `ν` -/
def nuL (l : Lq) : List ℕ := [l.n0, l.n1, l.n2, l.n3, l.n4, l.n5]

/-- The fast test with any test `FF` of the faces and a function `e` for the right side of the final inequality. -/
def leafG (c : Cq) (h : Hq) (Bs : List Bq) (hi : ℕ) (l : Lq) (FF : List Sm → ℕ → (ℕ → Bool) → Bool) (e : ℕ → ℕ) : Bool :=
  headF c hi l && balS (fun a1 b1 a2 k0 => matsF c l a1 b1 a2 fun S => outsF c.og S l.ks (fun sN =>
    frc (shF c.sc l.n0 l.n1 l.n2 l.n3 l.n4 l.n5 l.l l.l') fun sh => edgF c.eg sh S l.tr (fun X => frc X fun X => noB X c.hX &&
      basF c.H30 l.m l.n0 l.n1 l.n2 l.n3 l.n4 l.n5 (fun sl => FF sl X (fun sK =>
        Nat.ble ((((c.U2 + k0) + sK * 16777216) + diagS S.h * 16777216) + c.P2 * (19 * l.m + sum19 l.d)) (e (sN * 524288 + c.os)))) c.tq) h.E l.kn 0) h.N 0)
    (List.zip l.mu Bs) 0 0 0 0 0

set_option maxRecDepth 20000 in
theorem leafF_G (c : Cq) (h : Hq) (Bs : List Bq) (lo hi : ℕ) (l : Lq) : leafF c h Bs lo hi l = leafG c h Bs hi l (fun sl X f => facsF c.LL sl l.d X lo hi l.tu l.Ks f h.F 0) (fun x => x) := rfl
set_option maxRecDepth 20000 in
theorem leafT_G (c : Cq) (h : Hq) (Bs : List Bq) (lo hi : ℕ) (n : Tn) (l : Lq) : leafT c h Bs lo hi n l =
    (relT lo hi n.fl n.fh n.lo' n.hi' && leafG c h Bs hi l (fun sl X f => facsT c.LL sl l.d X lo hi n.fl n.fh n.δ l.tu l.Ks f h.F 0) (fun x => x + n.δ * 33554432)) := rfl

/-- **What the tests before the faces prove**: coefficients `σ`, transfers `tr` of the edges, the vectors `a1`, `a2` of their sides, slabs `sl`. -/
structure LeafD (φ : ℕ → ℝ → ℝ) (far n' : ℕ) (L : List Nd) (hats : List ℕ) (p : ℕ → ℝ) (s0 o1 o2 oc : ℕ) (q : Cq) (h : Hd) (hi : ℕ) (l : Lq) (Bs : List Bq) (D E F : Bq → ℕ → ℕ → ℕ)
    (σ : ℕ → ℕ → ℕ → ℕ) (tr : ℕ → ℕ → ℝ) (a1 a2 : ℕ → ℕ) (X : ℕ) (sl : List Sm) : Prop where
  sv : ∀ k < 6, ∀ i < 19, ∀ j < 19, (σ k i j : ℤ) = gmF (colsF l k) i j + offF o1 o2 k + balA D E F (List.zip l.mu Bs) k i j
  out : ∀ k < h.N.length, ∀ t : ℝ, p 0 ≤ t → t ≤ p n' → ((ln l.ks k * 262144 : ℕ) : ℝ) / 2 ^ 50 ≤
    (√(2 - 2 * t))⁻¹ - ser φ (hh o1 o2 fun j => σ j (h.N.getD k (0, 0)).1 (h.N.getD k (0, 0)).2) t
  tr0 : ∀ e < 51, ∀ g : ℕ → ℕ, tv l.kn l.tr 0 e = pk B 50 g → (∀ j < 50, g j < 268435456) → ∀ j < 50, tr e j = (2 * g j - 65535 * s0) / 2 ^ 27
  sd : ∀ e < 51, ∀ (s : Bool) (i : ℕ), i + 1 < L.length →
    SideP L i (fun u => side φ L (hh o1 o2 fun j => σ j (h.E.getD e (0, 0)).1 (h.E.getD e (0, 0)).2) (uL 50 (nuL l) hats) u + plf L (st s (tr e)) u)
      (fun a => (dg B (cond s (a1 e) (a2 e)) a : ℝ) / 2 ^ 26 - (oc / 2 ^ 50 + 65535 * s0 / 2 ^ 27)) (l.m / 2 ^ 10) (quoC L (uL 50 (nuL l) hats) far i)
  vX : ∀ e < 51, ∀ s, v32 X (xb e s) = cond s (a1 e) (a2 e)
  dX : ∀ e < 51, ∀ s, cond s (a1 e) (a2 e) < B ^ 50 ∧ ∀ j < 50, dg B (cond s (a1 e) (a2 e)) j < 268435456
  sl1 : sl.length = 50
  SL : ∀ a < sl.length, SlP (slOf (sl.getD a sm0)) (bv l.m (nuL l) ((q.tq.map tbOf).getD a tb0)) (dg B ((q.tq.map tbOf).getD a tb0).v1) (dg B ((q.tq.map tbOf).getD a tb0).v2)
    (dg B ((q.tq.map tbOf).getD a tb0).v3) ∧ (sl.getD a sm0).c = 32 * a
  h60 : ∀ e < 51, l8 hi e ≤ 50
  Kl : ∀ k < 34, ln l.Ks k < 2147483648

theorem leafG_sound {φ : ℕ → ℝ → ℝ} {Kc far n' : ℕ} {L : List Nd} {R : List Row} {hats : List ℕ} {p : ℕ → ℝ} {s0 o1 o2 oc : ℕ} {q : Cq} (P : CqP φ Kc far n' L R hats p s0 o1 o2 oc q)
    {h : Hd} (hE : ∀ p ∈ h.E, p.1 < 19 ∧ p.2 < 19 ∧ p.1 ≠ p.2) (hN : ∀ p ∈ h.N, p.1 < 19 ∧ p.2 < 19 ∧ p.1 ≠ p.2) (lE : h.E.length = 51)
    {hi : ℕ} {l : Lq} {Bs : List Bq} {D E F : Bq → ℕ → ℕ → ℕ} (hb : ∀ x ∈ List.zip l.mu Bs, BqP x.2 (D x.2) (E x.2) (F x.2)) {FF : List Sm → ℕ → (ℕ → Bool) → Bool} {e0 : ℕ → ℕ}
    (t : leafG q (hqOf h) Bs hi l FF e0 = true) :
    ∃ (σ : ℕ → ℕ → ℕ → ℕ) (tr : ℕ → ℕ → ℝ) (a1 a2 : ℕ → ℕ) (X : ℕ) (sl : List Sm), LeafD φ far n' L hats p s0 o1 o2 oc q h hi l Bs D E F σ tr a1 a2 X sl ∧
      ∃ f : ℕ → Bool, FF sl X f = true ∧ ∀ s, f s = true →
        q.U2 + ((List.zip l.mu Bs).map fun p => p.1 * p.2.k).sum + s * 16777216 + (∑ i ∈ Finset.range 19, ht fun k => σ k i i) * 16777216 +
          q.P2 * (19 * l.m + ∑ i ∈ Finset.range 19, ln l.d i) ≤ e0 ((∑ k ∈ Finset.range h.N.length, ln l.ks k) * 524288 + q.os) := by
  obtain ⟨X, E', S', T', D', V', A', Q', R', C⟩ := P.cube
  obtain ⟨H4, lay⟩ := P.lay
  obtain ⟨bb, hk, gk, e, sc⟩ := P.sc
  obtain ⟨V, Q, iv, ic, la, lb, OR, OG⟩ := P.og
  unfold leafG headF at t
  simp only [Bool.and_eq_true] at t
  obtain ⟨⟨m1, n1, ⟨b1, b2⟩, kk, los⟩, t⟩ := t
  have m1 := and_ble.mp m1
  have n1 : ht (six l.n0 l.n1 l.n2 l.n3 l.n4 l.n5) ≤ 1024 := and_ble.mp n1
  rw [P.h7] at b1 b2
  have hi60 := hi_le b1 (by have := b2; rw [P.t67] at this; exact this)
  have los := losOK_sound sc m1 los
  have Kl : ∀ k < 34, ln l.Ks k < 2147483648 := fun k hk => by
    rw [noB_iff, P.hK] at kk
    have w : (2 : ℕ) ^ 32 = B := by norm_num
    have := zero_dg (w := 32) (by norm_num) (n := 34) (x := l.Ks) (h := fun _ => 2147483648) (fun _ _ => by norm_num) (by rw [w]; exact kk) k hk
    rw [w] at this
    rw [ln_dg']; exact lt_of_high (w := 32) (k := 31) (by norm_num) (by rw [w]; exact dg_lt (by norm_num) _ _) this
  -- balls and matrices
  obtain ⟨bn, t⟩ := balS_sound t
  simp only [zero_add] at bn t
  rw [sum_mt (g := Bq.d1) (D := D) fun x hx => (hb x hx).d1, sum_mt (g := Bq.e1) (D := E) fun x hx => (hb x hx).e1, sum_mt (g := Bq.d2) (D := F) fun x hx => (hb x hx).d2] at t
  have z0 : ∀ (G : Bq → ℕ → ℕ → ℕ), (∀ x ∈ (List.zip l.mu Bs), ∀ i, G x.2 i 19 = 0) → ∀ i, ((List.zip l.mu Bs).map fun p => p.1 * G p.2 i 19).sum = 0 := fun G hG i =>
    List.sum_eq_zero fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; rw [hG y hy i, mul_zero]
  obtain ⟨S, σ, t, SP, sv⟩ := matsF_sound P.mc rfl P.e1 P.e2 P.h1 P.h2 (sum_lt4 (fun x hx => (hb x hx).lD) bn) (sum_lt4 (fun x hx => (hb x hx).lE) bn) (sum_lt4 (fun x hx => (hb x hx).lF) bn)
    (z0 D fun x hx => (hb x hx).zD) (z0 E fun x hx => (hb x hx).zE) (z0 F fun x hx => (hb x hx).zF) t
  -- outer pairs
  obtain ⟨t, out⟩ := outsF_sound t
  simp only [zero_add] at t out
  rw [frc_eq, shF_eq sc los n1] at t
  -- edges
  have hU : ∀ a < 50, (uL 50 (nuL l) hats).getD a 0 = 1024 * dt (six l.n0 l.n1 l.n2 l.n3 l.n4 l.n5) fun k => ln (hats.getD k 0) a := fun a ha => by
    rw [uL_get ha]
    have := P.hl
    match hats, this with
    | [h0, h1, h2, h3, h4, h5], _ => simp [nuL, du, dt, six]
  obtain ⟨A, t, ed⟩ := edgF_sound sc P.T P.len rfl P.ho P.eg SP los n1 hU hE t
  rw [frc_eq, Bool.and_eq_true] at t
  obtain ⟨dig, t⟩ := t
  rw [pow_zero, one_mul, zero_add, lE] at dig t
  rw [lE] at ed
  have Al : ∀ i < 51, A i < B ^ 100 := fun i hi => by
    obtain ⟨a1, a2, x, e, l1, l2, -⟩ := ed i hi
    rw [e, B120]
    calc a1 + B ^ 50 * a2 < B ^ 50 + B ^ 50 * a2 := by omega
      _ = B ^ 50 * (a2 + 1) := by ring
      _ ≤ B ^ 50 * B ^ 50 := Nat.mul_le_mul_left _ l2
  have dg28 := digits_all Al rfl P.hX dig
  choose! a1 a2 ae al1 al2 ad1 ad2 aP using fun i (hi : i < 51) => edA_digits P.T.ax P.len P.eg.s1 (ed i hi) (dg28 i hi)
  choose! tr htr tr0 using fun i (hi : i < 51) => aP i hi
  -- slabs
  have tb : ∀ x ∈ q.tq, TbP (tbOf x) 6 := fun x hx => by have := C.ok (tbOf x) (List.mem_map_of_mem hx); rwa [P.hl] at this
  obtain ⟨sl, t, sl1, sl2⟩ := basF_sound P.h30 m1 n1 tb t
  rw [P.tl] at sl1
  refine ⟨σ, tr, a1, a2, _, sl, ⟨fun k hk i hi j hj => sv k hk i hi j hj, fun k hk t h0 h1 => ?_, fun e he => tr0 e he, fun e he s i hi => ?_, fun e he s => v32_eq Al he (ae e he) (al1 e he) (al2 e he) s,
    fun e he s => ?_, sl1, fun a ha => ?_, hi60, Kl⟩, _, t, fun s hs => ?_⟩
  · have o := out k hk
    obtain ⟨p1, p2, p3⟩ := hN (h.N.getD k (0, 0)) (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem hk)
    have : ln l.ks k < B := Nat.mod_lt _ (by norm_num)
    exact outF_sound OR P.n0 OG SP p1 p2 p3 (by omega) o h0 h1
  · cases s
    · exact (htr e he i hi).2
    · exact (htr e he i hi).1
  · cases s
    · exact ⟨al2 e he, ad2 e he⟩
    · exact ⟨al1 e he, ad1 e he⟩
  · have g : (q.tq.map tbOf).getD a tb0 = tbOf (q.tq.getD a tq0) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [P.tl]; omega)]; rfl
    obtain ⟨s1, s2⟩ := sl2 a ha
    rw [g]
    exact ⟨s1, by rw [s2, P.tc a (by omega)]⟩
  · -- the final test
    have t := and_ble.mp hs
    have dS : diagS S.h = ∑ i ∈ Finset.range 19, ht fun k => σ k i i := by
      have : ∀ i < 19, lnS S.h (1344 * i) = ht fun k => σ k i i := fun i hi => by
        rw [SP.h, show 1344 * i = 64 * (20 * i + i) by ring]
        exact lnS_mt (fun i _ j _ => by
          have := SP.lt 0 i j; have := SP.lt 1 i j; have := SP.lt 2 i j; have := SP.lt 3 i j; have := SP.lt 4 i j; have := SP.lt 5 i j; omega) hi (by omega)
      rw [← Finset.sum_congr rfl fun i hi => this i (Finset.mem_range.mp hi)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, diagS, Nat.add_eq]; ring
    have sD : sum19 l.d = ∑ i ∈ Finset.range 19, ln l.d i := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, sum19, Nat.add_eq]
      show ln l.d 0 + (ln l.d 1 + (ln l.d 2 + (ln l.d 3 + (ln l.d 4 + (ln l.d 5 + (ln l.d 6 + (ln l.d 7 + (ln l.d 8 + (ln l.d 9 + (ln l.d 10 + (ln l.d 11 + (ln l.d 12 +
        (ln l.d 13 + (ln l.d 14 + (ln l.d 15 + (ln l.d 16 + (ln l.d 17 + ln l.d 18))))))))))))))))) = _
      ring
    rw [dS, sD] at t
    exact t

/-- the ends and the range of an edge in a list -/
theorem edsK_all {h : Hd} (lE : h.E.length = 51) (lo hi : ℕ) : ∀ e < 51, (edAt (edsK lo hi h.E 0 [] []) e).y = (h.E.getD e (0, 0)).1 ∧ (edAt (edsK lo hi h.E 0 [] []) e).z = (h.E.getD e (0, 0)).2 ∧
    (edAt (edsK lo hi h.E 0 [] []) e).lo = l8 lo e ∧ (edAt (edsK lo hi h.E 0 [] []) e).hi = l8 hi e := fun e he => by
  have : ∀ {E : List (ℕ × ℕ)} {i : ℕ} {s t : List ℕ} {e : ℕ}, e < E.length → (edAt (edsK lo hi E i s t) e).y = (E.getD e (0, 0)).1 ∧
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
  have := this (E := h.E) (i := 0) (s := []) (t := []) (e := e) (by omega)
  rwa [zero_add] at this

/-- **A face**, from the inequality at the nodes of a box. -/
theorem LeafD.face {φ : ℕ → ℝ → ℝ} {Kc far n' : ℕ} {L : List Nd} {R : List Row} {hats : List ℕ} {p : ℕ → ℝ} {s0 o1 o2 oc : ℕ} {q : Cq} (P : CqP φ Kc far n' L R hats p s0 o1 o2 oc q)
    {h : Hd} (lE : h.E.length = 51) {hi0 : ℕ} {l : Lq} {Bs : List Bq} {D E F : Bq → ℕ → ℕ → ℕ} {σ : ℕ → ℕ → ℕ → ℕ} {tr : ℕ → ℕ → ℝ} {a1 a2 : ℕ → ℕ} {X : ℕ} {sl : List Sm}
    (G : LeafD φ far n' L hats p s0 o1 o2 oc q h hi0 l Bs D E F σ tr a1 a2 X sl) {f : Fa} (f1 : f.e1 < 51) (f2 : f.e2 < 51) (f3 : f.e3 < 51) {lo hi K : ℕ} (hi60 : ∀ e < 51, l8 hi e ≤ 50)
    (hK : K < 2147483648) (node : ∀ a b' c, l8 lo f.e1 ≤ a → a < l8 hi f.e1 → l8 lo f.e2 ≤ b' → b' < l8 hi f.e2 → l8 lo f.e3 ≤ c → c < l8 hi f.e3 →
      2147483648 ≤ bv l.m (nuL l) ((q.tq.map tbOf).getD a tb0) (52 * b' + c) + (ln l.d f.x1 * dg B ((q.tq.map tbOf).getD a tb0).v1 (52 * b' + c) +
        (ln l.d f.x2 * dg B ((q.tq.map tbOf).getD a tb0).v2 (52 * b' + c) + (ln l.d f.x3 * dg B ((q.tq.map tbOf).getD a tb0).v3 (52 * b' + c) +
          (dg B (cond f.s2 (a1 f.e2) (a2 f.e2)) b' + (dg B (cond f.s3 (a1 f.e3) (a2 f.e3)) c + K) + dg B (cond f.s1 (a1 f.e1) (a2 f.e1)) a))))) :
    FaceP φ L (uL 50 (nuL l) hats) ((Kc : ℝ) / 100000000) l.m l.d (oc / 2 ^ 50 + 65535 * s0 / 2 ^ 27)
      (fun e => hh o1 o2 fun j => σ j (edAt (edsK lo hi h.E 0 [] []) e).y (edAt (edsK lo hi h.E 0 [] []) e).z) tr (edsK lo hi h.E 0 [] []) { f with k := 2147483648 - K } := by
  obtain ⟨X, E', S', T', D', V', A', Q', R', C⟩ := P.cube
  have ge := edsK_all lE lo hi
  have sd : ∀ e < 51, ∀ (s : Bool) (i : ℕ), i + 1 < L.length →
      SideP L i (fun u => side φ L (hh o1 o2 fun j => σ j (edAt (edsK lo hi h.E 0 [] []) e).y (edAt (edsK lo hi h.E 0 [] []) e).z) (uL 50 (nuL l) hats) u + plf L (st s (tr e)) u)
        (fun a => (dg B (cond s (a1 e) (a2 e)) a : ℝ) / 2 ^ 26 - (oc / 2 ^ 50 + 65535 * s0 / 2 ^ 27)) (l.m / 2 ^ 10) (quoC L (uL 50 (nuL l) hats) far i) := fun e he s i hi => by
    rw [(ge e he).1, (ge e he).2.1]; exact G.sd e he s i hi
  intro x y z hx hy hz x1 y1 z1 c1 c2 c3
  obtain ⟨i, i0, ih1, ix⟩ := hx
  obtain ⟨j, j0, jh1, jy⟩ := hy
  obtain ⟨k', k0, kh1, kz⟩ := hz
  simp only at i0 ih1 j0 jh1 k0 kh1
  rw [(ge _ f1).2.2.1] at i0
  rw [(ge _ f1).2.2.2] at ih1
  rw [(ge _ f2).2.2.1] at j0
  rw [(ge _ f2).2.2.2] at jh1
  rw [(ge _ f3).2.2.1] at k0
  rw [(ge _ f3).2.2.2] at kh1
  have r1 := hi60 _ f1
  have r2 := hi60 _ f2
  have r3 := hi60 _ f3
  have len := P.len
  have lv := C.ax.live (i := i) (j := j) (k := k') (by omega) (by omega) (by omega) ix jy kz x1 y1 z1 c1 c2 c3
  have r := cube_face2 C (by rw [P.hl]; rfl) node (i := i) (j := j) (k := k') ⟨i0, ih1⟩ ⟨j0, jh1⟩ ⟨k0, kh1⟩ ⟨r1, r2, r3⟩ lv
    (sd f.e1 f1 f.s1 i (by omega)) (sd f.e2 f2 f.s2 j (by omega)) (sd f.e3 f3 f.s3 k' (by omega)) ix jy kz
  have kc : ((2147483648 - K : ℕ) : ℝ) = 2147483648 - K := by rw [Nat.cast_sub hK.le]; norm_num
  show ((2147483648 - K : ℕ) : ℝ) / 2 ^ 26 - _ ≤ _
  rw [kc]
  exact r

/-- the numbers of an edge in a face -/
theorem turn_lt {f : Fd} (hf : f.e1 < 51 ∧ f.e2 < 51 ∧ f.e3 < 51) (t : ℕ) : (turn f t 0).e1 < 51 ∧ (turn f t 0).e2 < 51 ∧ (turn f t 0).e3 < 51 := by
  obtain ⟨f1, f2, f3⟩ := hf
  match t with
  | 0 => exact ⟨f1, f2, f3⟩
  | 1 => exact ⟨f2, f3, f1⟩
  | _ + 2 => exact ⟨f3, f1, f2⟩
theorem turn_k (f : Fd) (t k : ℕ) : turn f t k = { turn f t 0 with k := k } := by
  match t with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

/-- **What a certificate proves about a box** `lo, hi`: coefficients `σ`, transfers `tr` of the edges, turns `tu` and bounds `Ks` of the faces. -/
def Cert (φ : ℕ → ℝ → ℝ) (Kc n' : ℕ) (L : List Nd) (hats : List ℕ) (p : ℕ → ℝ) (s0 o1 o2 oc : ℕ) (q : Cq) (h : Hd) (lo hi : ℕ) (l : Lq) (Bs : List Bq) (D E F : Bq → ℕ → ℕ → ℕ)
    (σ : ℕ → ℕ → ℕ → ℕ) (tr : ℕ → ℕ → ℝ) (tu Ks : ℕ → ℕ) : Prop :=
  (∀ k < 6, ∀ i < 19, ∀ j < 19, (σ k i j : ℤ) = gmF (colsF l k) i j + offF o1 o2 k + balA D E F (List.zip l.mu Bs) k i j) ∧
  (∀ k < h.N.length, ∀ t : ℝ, p 0 ≤ t → t ≤ p n' → ((ln l.ks k * 262144 : ℕ) : ℝ) / 2 ^ 50 ≤
    (√(2 - 2 * t))⁻¹ - ser φ (hh o1 o2 fun j => σ j (h.N.getD k (0, 0)).1 (h.N.getD k (0, 0)).2) t) ∧
  (∀ k < h.F.length, Ks k < 2147483648 ∧ FaceP φ L (uL 50 (nuL l) hats) ((Kc : ℝ) / 100000000) l.m l.d (oc / 2 ^ 50 + 65535 * s0 / 2 ^ 27)
    (fun e => hh o1 o2 fun j => σ j (edAt (edsK lo hi h.E 0 [] []) e).y (edAt (edsK lo hi h.E 0 [] []) e).z) tr (edsK lo hi h.E 0 [] [])
    (turn (h.F.getD k fd0) (tu k) (2147483648 - Ks k))) ∧
  q.U2 + ((List.zip l.mu Bs).map fun p => p.1 * p.2.k).sum + (∑ k ∈ Finset.range 34, Ks k) * 16777216 + (∑ i ∈ Finset.range 19, ht fun k => σ k i i) * 16777216 +
    q.P2 * (19 * l.m + ∑ i ∈ Finset.range 19, ln l.d i) ≤ (∑ k ∈ Finset.range h.N.length, ln l.ks k) * 524288 + q.os

/-- **What a leaf proves.** -/
theorem leafF_sound {φ : ℕ → ℝ → ℝ} {Kc far n' : ℕ} {L : List Nd} {R : List Row} {hats : List ℕ} {p : ℕ → ℝ} {s0 o1 o2 oc : ℕ} {q : Cq} (P : CqP φ Kc far n' L R hats p s0 o1 o2 oc q)
    {h : Hd} (hE : ∀ p ∈ h.E, p.1 < 19 ∧ p.2 < 19 ∧ p.1 ≠ p.2) (hN : ∀ p ∈ h.N, p.1 < 19 ∧ p.2 < 19 ∧ p.1 ≠ p.2) (lE : h.E.length = 51) (lF : h.F.length = 34)
    (hF : ∀ f ∈ h.F, f.e1 < 51 ∧ f.e2 < 51 ∧ f.e3 < 51) {lo hi : ℕ} {l : Lq} {Bs : List Bq} {D E F : Bq → ℕ → ℕ → ℕ} (hb : ∀ x ∈ List.zip l.mu Bs, BqP x.2 (D x.2) (E x.2) (F x.2))
    (t : leafF q (hqOf h) Bs lo hi l = true) :
    ∃ (σ : ℕ → ℕ → ℕ → ℕ) (tr : ℕ → ℕ → ℝ) (tu : ℕ → ℕ), Cert φ Kc n' L hats p s0 o1 o2 oc q h lo hi l Bs D E F σ tr tu (fun k => ln l.Ks k) ∧
      ∀ e < 51, ∀ g : ℕ → ℕ, tv l.kn l.tr 0 e = pk B 50 g → (∀ j < 50, g j < 268435456) → ∀ j < 50, tr e j = (2 * g j - 65535 * s0) / 2 ^ 27 := by
  rw [leafF_G] at t
  obtain ⟨σ, tr, a1, a2, X, sl, G, f, t, fin⟩ := leafG_sound P hE hN lE hb t
  obtain ⟨H4, lay⟩ := P.lay
  obtain ⟨t, fa⟩ := facsF_sound t
  simp only [zero_add] at t fa
  choose! tu htu using fa
  refine ⟨σ, tr, tu, ⟨G.sv, G.out, fun k hk => ⟨G.Kl k (by omega), ?_⟩, ?_⟩, G.tr0⟩
  · have mF : h.F.getD k fd0 ∈ h.F := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem hk
    obtain ⟨f1, f2, f3⟩ := turn_lt (hF _ mF) (tu k)
    rw [turn_k]
    exact G.face P lE f1 f2 f3 G.h60 (G.Kl k (by omega)) (facF_sound lay G.SL (G.Kl k (by omega)) (G.vX _ f1 _) (G.vX _ f2 _) (G.vX _ f3 _) (G.dX _ f1 _).2 (G.dX _ f2 _) (G.dX _ f3 _)
      (G.h60 _ f1) (G.h60 _ f2) (G.h60 _ f3) (htu k hk))
  · have := fin _ t
    rw [lF] at this
    exact this
end CAP.Face
