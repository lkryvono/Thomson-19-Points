module

public import CAP.Face.SideMrg

/-! # The side functions in lanes: soundness -/

@[expose] public noncomputable section
namespace CAP.Face
open Real K

local notation "W" => (18446744073709551616 : ℕ)
local notation "B" => (4294967296 : ℕ)
attribute [local irreducible] pk

/-! ### The side functions -/
/-- The data that all pairs of a certificate share, against the table of the axis. `l a`: loss at the node `a`, `l' i`: on the interval `i`,
`m`: weight of the angles (unit `2^-10`), `U`: multiplier of the convexity (unit `2^-30`), `off`: offset. -/
structure ShP (n far m off : ℕ) (R : List Row) (U : List ℕ) (sh : Sh) (l l' : ℕ → ℕ) : Prop where
  bas : sh.bas < W ^ 50
  lc : sh.lc < W ^ 50
  val : ∀ a < n, dg W sh.bas (nl a) + (U.getD a 0 * 4194304 + l a) ≤ (R.getD a r0).I + off
  vlt : ∀ a < 50, dg W sh.bas a < 36028797018963968
  cur : ∀ i, i + 1 < n → (R.getD i r0).C + (Nat.div ((Nat.sub (U.getD i 0) (U.getD (i+1) 0) * Nat.sub (R.getD (i+1) r0).x (R.getD i r0).x) * 262144) far + 1) +
    dg W sh.lc (nl i) ≤ 9223372036854775808 + l' i
  clt : ∀ a < 50, 4611686018427387904 ≤ dg W sh.lc a ∧ dg W sh.lc a < 13835058055282163712
  crd : ∀ i, i + 1 < n → (1024 * m) * (R.getD i r0).e ≤ l' i
  mon : ∀ i, i + 1 < n → l' i ≤ l i ∧ l' i ≤ l (i + 1)

/-- the tables of the degrees against the table of the axis -/
structure LgP (n : ℕ) (R : List Row) (T : List Lg) : Prop where
  lt : TabsLt T
  val : ∀ a < n, ValAt (nl a) T (R.getD a r0).P
  cur : ∀ i, i + 1 < n → CurAt (50 + nl i) T (R.getD i r0).Q
  all : ∀ j < 100, ∀ t ∈ T, dg W t.tp j ≤ 33554432 ∧ dg W t.tm j ≤ 33554432

theorem rl_le {j : ℕ} {T : List Lg} (h : ∀ t ∈ T, dg W t.tp j ≤ 33554432 ∧ dg W t.tm j ≤ 33554432) (ps qs : List ℕ) :
    rl (fun x => dg W x j) T ps qs ≤ 33554432 * hv T ps qs := by
  induction T generalizing ps qs with
  | nil => simp [rl, hv]
  | cons t T ih =>
    cases ps with
    | nil => simp [rl, hv]
    | cons p ps =>
      cases qs with
      | nil => simp [rl, hv]
      | cons q qs =>
        obtain ⟨h1, h2⟩ := h t (by simp)
        have := ih (fun x hx => h x (by simp [hx])) ps qs
        simp only [rl, hv]
        have e1 := Nat.mul_le_mul_left (p - q) h1
        have e2 := Nat.mul_le_mul_left (q - p) h2
        nlinarith

theorem SideP.anti {L : List Nd} {i : ℕ} {f : ℝ → ℝ} {β β' : ℕ → ℝ} {Λ d : ℝ} (h : SideP L i f β Λ d) (h0 : β' i ≤ β i) (h1 : β' (i+1) ≤ β (i+1)) :
    SideP L i f β' Λ d := by
  obtain ⟨v, c, M, a1, a2, a3, a4, a5⟩ := h
  exact ⟨v, c, M, a1, a2, a3, by linarith, by linarith⟩

/-- **The function of a pair in lanes.** -/
theorem side_lane {φ : ℕ → ℝ → ℝ} {N far : ℕ} {L : List Nd} {R : List Row} (T : TabR φ N far L R) (hL : L.length ≤ 50) {c : Lo} (P : LoP c) {TT : List Lg}
    (hN : 2 * TT.length ≤ N) (G : LgP L.length R TT) {m off cst : ℕ} (ho : off + cst ≤ 144115188075855872) (hc : cst ≤ 4503599627370496) {U : List ℕ} {sh : Sh} {l l' : ℕ → ℕ}
    (S : ShP L.length far m off R U sh l l') {ps qs : List ℕ} {f : ℕ → Bool} (h : sideK c sh cst TT ps qs f = true) :
    ∃ X : ℕ, f X = true ∧ X < B ^ 50 ∧ (∀ a < 50, dg B X a < 3221225472) ∧ ∀ i, i + 1 < L.length → SideP L i (side φ L (hl TT ps qs) U)
      (fun a => (dg B X a : ℝ) / 2 ^ 26 - (off + cst : ℕ) / 2 ^ 50) (m / 2 ^ 10) (quoC L U far i) := by
  have h := dotS_sound h
  simp only [zero_add, frc_eq, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h1 : hv TT ps qs * 16777216 ≤ cst := Nat.le_of_ble_eq_true h1
  have h2 : (sh.lc + hv TT ps qs * 16777216 * c.O - rv TT ps qs / c.P2) &&& c.H = c.H := Nat.eq_of_beq_eq_true h2
  have h3 : f (mrg c (sh.bas + (rv TT ps qs % c.P2 + (cst - hv TT ps qs * 16777216) * c.O))) = true := h3
  have p0 : 0 < W ^ 50 := Nat.pow_pos (by norm_num)
  have Sb := pk_dg S.bas
  have Sl := pk_dg S.lc
  set hs := hv TT ps qs with hsd
  set r : ℕ → ℕ := fun j => rl (fun x => dg W x j) TT ps qs with rd
  have rle : ∀ j < 100, r j ≤ 33554432 * hs := fun j hj => rl_le (G.all j hj) ps qs
  have hs1 : hs ≤ 268435456 := by omega
  have er : rv TT ps qs = pk W 50 r + W ^ 50 * pk W 50 fun j => r (50 + j) := by rw [rv_pk G.lt]; exact pk_append W 50 50 r
  have l0 : pk W 50 r < W ^ 50 := pk_lt fun i hi => by have := rle i (by omega); omega
  have r1 : rv TT ps qs % c.P2 = pk W 50 r := by rw [P.P2, er]; generalize W ^ 50 = Z at *; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l0]
  have r2 : rv TT ps qs / c.P2 = pk W 50 fun j => r (50 + j) := by
    rw [P.P2, er]; generalize W ^ 50 = Z at *; rw [Nat.add_mul_div_left _ _ p0, Nat.div_eq_of_lt l0, zero_add]
  -- the values
  have V : sh.bas + (rv TT ps qs % c.P2 + (cst - hs * 16777216) * c.O) = pk W 50 fun j => dg W sh.bas j + (r j + (cst - hs * 16777216)) := by
    rw [r1, P.O, pk_mul, pk_add]
    nth_rewrite 1 [← Sb]
    rw [pk_add]
    exact pk_congr fun i _ => by simp
  have Vlt : ∀ j < 50, dg W sh.bas j + (r j + (cst - hs * 16777216)) < 72057594037927936 := fun j hj => by
    have := S.vlt j hj
    have := rle j (by omega)
    omega
  rw [V, mrg_sound P Vlt] at h3
  have Xd : ∀ a < 50, dg B (pk B 50 fun a => (dg W sh.bas (nl a) + (r (nl a) + (cst - hs * 16777216))) / 16777216) a =
      (dg W sh.bas (nl a) + (r (nl a) + (cst - hs * 16777216))) / 16777216 := fun a ha =>
    dg_pk (fun i hi => by have := Vlt _ (nl_lt hi); omega) ha
  refine ⟨_, h3, pk_lt fun i hi => by have := Vlt _ (nl_lt hi); omega, fun a ha => ?_, fun i hi => ?_⟩
  · rw [Xd a ha]
    have := S.vlt _ (nl_lt ha)
    have := rle (nl a) (by have := nl_lt ha; omega)
    omega
  -- the curvatures
  have C : ∀ j < 50, r (50 + j) + 9223372036854775808 ≤ dg W sh.lc j + hs * 16777216 := by
    have e : sh.lc + hs * 16777216 * c.O - rv TT ps qs / c.P2 = pk W 50 fun j => dg W sh.lc j + hs * 16777216 - r (50 + j) := by
      rw [r2, P.O, pk_mul]
      nth_rewrite 1 [← Sl]
      rw [pk_add, pk_sub fun i hi => ?_]
      · exact pk_congr fun i _ => by simp
      · have := (S.clt i hi).1
        have := rle (50 + i) (by omega)
        omega
    rw [e, P.H, show W = 2 ^ 64 by norm_num, Nat.and_comm] at h2
    have := top_test (w := 64) (by norm_num) (fun j hj => ?_) h2
    · intro j hj
      have t := this j hj
      have := (S.clt j hj).1
      have := rle (50 + j) (by omega)
      norm_num at t ⊢
      omega
    · have := (S.clt j hj).2
      have := rle (50 + j) (by omega)
      norm_num
      omega
  -- the two ends
  have node : ∀ a < L.length, ∀ M : ℕ, M ≤ l a →
      nod (K.sum (hl TT ps qs)) (hl TT ps qs) (R.getD a r0) (U.getD a 0) (dg W sh.bas (nl a) + (r (nl a) + (cst - hs * 16777216)) + 144115188075855872 - (off + cst)) M = true := by
    intro a ha M hM
    have v := S.val a ha
    obtain ⟨d1, d2⟩ := val_dot (ps := ps) (qs := qs) (G.val a ha)
    have d1 : r (nl a) + dot (hl TT ps qs) (R.getD a r0).P = 33554432 * hs := d1
    rw [nod, sum_hl]
    refine Nat.ble_eq_true_of_le ?_
    show _ + (_ + (U.getD a 0 * 4194304 + M)) ≤ 144115188075855872 + (_ + hs * 16777216)
    omega
  have ci : corr (1024 * m) far (K.sum (hl TT ps qs)) (hl TT ps qs) (R.getD i r0) (R.getD (i+1) r0) (U.getD i 0) (U.getD (i+1) 0) ≤ l' i := by
    have j60 : nl i < 50 := nl_lt (by omega)
    have d1 := (cur_dot (ps := ps) (qs := qs) (G.cur i hi)).1
    have d1 : r (50 + nl i) = dot (hl TT ps qs) (R.getD i r0).Q := d1
    have c1 := C (nl i) j60
    have c2 := S.cur i hi
    have c3 := S.crd i hi
    rw [corr, mx_eq, sum_hl]
    refine max_le c3 ?_
    show (R.getD i r0).C + (dot (hl TT ps qs) (R.getD i r0).Q + (_ + 1)) - hs * 16777216 ≤ _
    rw [← d1]
    simp only [Nat.mul_eq, Nat.sub_eq] at c2 ⊢
    omega
  have M := S.mon i hi
  have side := side_core (β := fun a => ((dg W sh.bas (nl a) + (r (nl a) + (cst - hs * 16777216)) + 144115188075855872 - (off + cst) : ℕ) : ℝ) / 2 ^ 50 - 128)
    T ((hl_len TT ps qs).trans hN) hi (ci.trans M.1) (node i (by omega) _ le_rfl) (ci.trans M.2) (node (i+1) hi _ le_rfl) rfl rfl
  have lam : ((1024 * m : ℕ) : ℝ) / 2 ^ 20 = m / 2 ^ 10 := by push_cast; ring
  rw [lam] at side
  have low : ∀ a < L.length, (dg B (pk B 50 fun a => (dg W sh.bas (nl a) + (r (nl a) + (cst - hs * 16777216))) / 16777216) a : ℝ) / 2 ^ 26 - (off + cst : ℕ) / 2 ^ 50 ≤
      ((dg W sh.bas (nl a) + (r (nl a) + (cst - hs * 16777216)) + 144115188075855872 - (off + cst) : ℕ) : ℝ) / 2 ^ 50 - 128 := fun a ha => by
    rw [Xd a (by omega)]
    generalize dg W sh.bas (nl a) + (r (nl a) + (cst - hs * 16777216)) = v
    have q : ((v / 16777216 : ℕ) : ℝ) ≤ v / 16777216 := by exact_mod_cast Nat.cast_div_le (α := ℝ) (m := v) (n := 16777216)
    rw [Nat.cast_sub (by omega)]
    push_cast
    push_cast at q
    linarith
  exact side.anti (low i (by omega)) (low (i+1) hi)
end CAP.Face
