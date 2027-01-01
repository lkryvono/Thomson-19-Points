import N19.Bound.Tight
import CAP.Face.HalfLeaf
import CAP.Face.HalfTight

/-! # Tightened boxes with the test of the second order

For a configuration with an edge outside of its new range the certificate is a leaf: both nodes of the cell of this edge are not free, so that the bounds of its two faces are larger by `δ`. -/
noncomputable section
namespace N19.Hull
open Finset CAP.Face CAP.Face.K CaseGeometry
attribute [local irreducible] CAP.Face.pk
local notation "B" => (4294967296 : ℕ)

theorem freV_eq {O5 δ a b : ℕ} (h : O5 = pk B 50 fun _ => 1) (ab : a ≤ b) (b50 : b ≤ 50) : freV O5 δ a b = pk B 50 fun j => if a ≤ j ∧ j < b then δ else 0 := by
  have m : ∀ c ≤ 50, O5 % 2 ^ (32 * c) = pk B 50 fun j => if j < c then 1 else 0 := fun c hc => by
    have := win_lanes (n := 50) (s := 0) (m := c) (f := fun _ => 1) (fun _ _ => by norm_num) (by omega)
    rw [Nat.mul_zero, Nat.shiftRight_zero, ← h] at this
    rw [show (2 : ℕ) ^ (32 * c) = B ^ c by rw [pow_mul]; norm_num, this, pk_extend (n := c) (m := 50) (fun i hi => if_neg (by omega)) hc]
    exact pk_congr fun i hi => (if_pos hi).symm
  show δ * (O5 % 2 ^ (32 * b) - O5 % 2 ^ (32 * a)) = _
  rw [m b b50, m a (ab.trans b50), pk_sub fun i _ => by split_ifs <;> omega, pk_mul]
  exact pk_congr fun i _ => by split_ifs <;> omega

/-- the raised vectors -/
theorem raiK_sound {O5 δ fl fh X X' : ℕ} (h : O5 = pk B 50 fun _ => 1) (fr : ∀ e < 51, l8 fl e ≤ l8 fh e ∧ l8 fh e ≤ 50) {a : ℕ → Bool → ℕ} (vX : ∀ e < 51, ∀ s, v32 X (xb e s) = a e s)
    (dX : ∀ e < 51, ∀ s, a e s < B ^ 50 ∧ ∀ j < 50, dg B (a e s) j < 268435456) (t : raiK O5 δ fl fh X X' = true) : ∀ e < 51, ∀ s, v32 X' (xb e s) < B ^ 50 ∧ (∀ j < 50, dg B (v32 X' (xb e s)) j < 268435456) ∧
      ∀ j < 50, dg B (v32 X' (xb e s)) j = dg B (a e s) j + if l8 fl e ≤ j ∧ j < l8 fh e then δ else 0 := by
  have t : (Nat.ble δ 268435456 && frc (4026531840 * O5) fun H => allN 51 fun e => frc (freV O5 δ (l8 fl e) (l8 fh e)) fun z =>
    (frc (v32 X' (xb e true)) fun v => Nat.beq v (v32 X (xb e true) + z) && noB v H) && (frc (v32 X' (xb e false)) fun v => Nat.beq v (v32 X (xb e false) + z) && noB v H)) = true := t
  rw [Bool.and_eq_true, frc_eq] at t
  obtain ⟨t0, t⟩ := t
  have t0 := and_ble.mp t0
  intro e he s
  have t := allN_iff.mp t e he
  simp only [frc_eq, Bool.and_eq_true] at t
  have t : Nat.beq (v32 X' (xb e s)) (v32 X (xb e s) + freV O5 δ (l8 fl e) (l8 fh e)) = true ∧ noB (v32 X' (xb e s)) (4026531840 * O5) = true := by
    cases s
    · exact t.2
    · exact t.1
  have q := Nat.eq_of_beq_eq_true t.1
  obtain ⟨a1, a2⟩ := dX e he s
  obtain ⟨f1, f2⟩ := fr e he
  have dl : ∀ i < 50, dg B (a e s) i + (if l8 fl e ≤ i ∧ i < l8 fh e then δ else 0) < B := fun i hi => by have := a2 i hi; split_ifs <;> omega
  have q : v32 X' (xb e s) = pk B 50 fun i => dg B (a e s) i + if l8 fl e ≤ i ∧ i < l8 fh e then δ else 0 := by
    rw [q, vX e he s, freV_eq h f1 f2]; nth_rewrite 1 [← pk_dg a1]; rw [pk_add]
  have w : (2 : ℕ) ^ 32 = B := by norm_num
  refine ⟨by rw [q]; exact pk_lt dl, fun j hj => ?_, fun j hj => by rw [q]; exact dg_pk dl hj⟩
  have n := noB_iff.mp t.2
  rw [h, pk_mul] at n
  have := zero_dg (w := 32) (by norm_num) (n := 50) (x := v32 X' (xb e s)) (h := fun _ => 4026531840 * 1) (fun _ _ => by norm_num) (by rw [w]; exact n) j hj
  rw [w] at this
  exact lt_of_high (w := 32) (k := 28) (by norm_num) (by rw [w]; exact dg_lt (by norm_num) _ _) this

theorem fin_tightH {Z S S2 V X N d : ℕ} (h : Z + S * 16777216 + V * 16777216 + X ≤ N - d * 1677721600) (z : 0 < Z) (s : S2 + 2 * d ≤ S + 102 * d) : Z + S2 * 16777216 + V * 16777216 + X ≤ N := by
  have g := Nat.mul_le_mul_right 16777216 s
  have p : 0 < N - d * 1677721600 := lt_of_lt_of_le (by linarith [Nat.zero_le (S * 16777216), Nat.zero_le (V * 16777216), Nat.zero_le X]) h
  have q := Nat.add_le_of_le_sub (Nat.lt_of_sub_pos p).le h
  linarith
set_option maxRecDepth 20000 in
theorem leafR_G (c : Cq) (k : Hk) (h : Hq) (Bs : List Bq) (lo hi : ℕ) (n : Tn) (l : Lq) : leafR c k h Bs lo hi n l = ((relT lo hi n.fl n.fh n.lo' n.hi' && lowK l.Ks n.δ) &&
    leafGH c k h Bs lo hi l (fun sl X f => frc (X + freT k.O5 n.δ n.fl n.fh 51) fun X' => raiK k.O5 n.δ n.fl n.fh X X' && frc (lamH c.sc k l.m l.l') fun LV => hsOf c.LL k LV fun hs =>
      facsH c.LL k.O5 hs sl l.d X' lo hi l.tu l.Ks f h.F 0) (fun x => x - n.δ * 1677721600)) := rfl

variable {T : List Nd}
set_option maxHeartbeats 1000000 in
/-- **A certificate that passes the test of the second order tightens its box.** -/
theorem tightH (K : Known) {far n' : ℕ} {R : List Row} {hats : List ℕ} {p : ℕ → ℝ} {s0 o1 o2 oc : ℕ} {q : Cq} (P : CqP leg 180960000 far n' T R hats p s0 o1 o2 oc q)
    {kk : Hk} (Hk : HkP kk) (ee : ∀ i, i + 1 < T.length → dg B q.sc.E i = (iv T i).e)
    (Q : CqF q s0 o1 o2 oc) (U2 : U * 2 ^ 51 ≤ q.U2) (p0 : p 0 ≤ -1) (p1 : conp% ≤ p n') {h : Hd} (H : HdP h) {lo hi : ℕ} {n : Tn} {l : Lq} {Bs : List Bq} {D E F : Bq → ℕ → ℕ → ℕ} {ρ : Bq → ℝ}
    (hb : ∀ b ∈ Bs, BallP b (D b) (E b) (F b) (ρ b)) {N : Config → Equiv.Perm Label → Prop}
    (hN : ∀ b ∈ Bs, ∀ Y σ, dst (D b) (E b) (F b) Y σ < ρ b → N Y σ) (t : leafR q kk (hqOf h) Bs lo hi n l = true) : Red T h N lo hi n.lo' n.hi' := by
  rw [leafR_G, Bool.and_eq_true, Bool.and_eq_true] at t
  obtain ⟨⟨rl, lw⟩, t⟩ := t
  obtain ⟨σ, tr, a1, a2, X, sl, G, f, t, fin⟩ := leafGH_sound (D := D) (E := E) (F := F) P Hk ee (ends_ok H).1 (ends_ok H).2 H.lE (fun x hx => (hb x.2 (List.of_mem_zip (a := x.1) (b := x.2) hx).2).P) t
  obtain ⟨H4, lay⟩ := P.lay
  rw [frc_eq, Bool.and_eq_true, frc_eq] at t
  obtain ⟨ra, t⟩ := t
  obtain ⟨hs, t, HS⟩ := hsOf_sound lay Hk G.V1 G.V2 G.V3 t
  obtain ⟨t, fa⟩ := facsH_sound t
  simp only [zero_add] at t fa
  choose! tu wn htu using fa
  have fin := fin _ t
  intro Y hY A τ hτ box
  by_cases all : InBox T h n.lo' n.hi' Y τ
  · exact .inr all
  left
  unfold InBox at all
  push Not at all
  obtain ⟨e0, he, out⟩ := all
  obtain ⟨i, i0, i1, ix⟩ := box e0 he
  obtain ⟨-, w2, w3, w4⟩ := relT_sound rl he
  have h50 := G.h60 e0 he
  -- the nodes of the cell are not free
  have nf : ∀ a, i ≤ a → a < i + 2 → ¬(l8 n.fl e0 ≤ a ∧ a < l8 n.fh e0) := fun a a0 a1 ⟨q1, q2⟩ => by
    refine out ⟨i, ?_, ?_, ix⟩
    · rcases w3 with w | w <;> omega
    · rcases w4 with w | w <;> omega
  -- the box of the cell
  have lo2 : ∀ e, l8 (set8 lo e0 i) e = if e = e0 then i else l8 lo e := fun e => l8_set (by omega) e
  have hi2 : ∀ e, l8 (set8 hi e0 (i + 2)) e = if e = e0 then i + 2 else l8 hi e := fun e => l8_set (by omega) e
  have sub : ∀ e < 51, l8 lo e ≤ l8 (set8 lo e0 i) e ∧ l8 (set8 hi e0 (i + 2)) e ≤ l8 hi e := fun e _ => by
    rw [lo2, hi2]; by_cases q : e = e0
    · subst q; rw [if_pos rfl, if_pos rfl]; omega
    · rw [if_neg q, if_neg q]; exact ⟨le_rfl, le_rfl⟩
  have fr : ∀ e < 51, l8 n.fl e ≤ l8 n.fh e ∧ l8 n.fh e ≤ 50 := fun e he => ⟨(relT_sound rl he).1, (relT_sound rl he).2.1.trans (G.h60 e he)⟩
  have rs := raiK_sound Hk.O5 fr (a := fun e s => cond s (a1 e) (a2 e)) G.vX G.dX ra
  let Ks : ℕ → ℕ := fun k => if hasE (h.F.getD k fd0) e0 then ln l.Ks k + 2 * n.δ else ln l.Ks k + 3 * n.δ
  have kv : ∀ k, Ks k = if hasE (h.F.getD k fd0) e0 then ln l.Ks k + 2 * n.δ else ln l.Ks k + 3 * n.δ := fun _ => rfl
  have kl : ∀ k < 34, Ks k < 2147483648 := fun k hk => by
    have : ln l.Ks k + 3 * n.δ < 2147483648 := Nat.le_of_ble_eq_true (allN_iff.mp lw k hk)
    rw [kv]; split_ifs <;> omega
  have face : ∀ k < 34, FaceP leg T (uL 50 (nuL l) hats) ((180960000 : ℕ) / 100000000) l.m l.d (oc / 2 ^ 50 + 65535 * s0 / 2 ^ 27)
      (fun e => hh o1 o2 fun j => σ j (edAt (edsK (set8 lo e0 i) (set8 hi e0 (i + 2)) h.E 0 [] []) e).y (edAt (edsK (set8 lo e0 i) (set8 hi e0 (i + 2)) h.E 0 [] []) e).z) tr
      (edsK (set8 lo e0 i) (set8 hi e0 (i + 2)) h.E 0 [] []) (turn (h.F.getD k fd0) (tu k) (2147483648 - Ks k)) := fun k hk => by
    have mF : h.F.getD k fd0 ∈ h.F := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [H.lF]; exact hk)]; exact List.getElem_mem _
    obtain ⟨f1, f2, f3⟩ := turn_lt (H.F _ mF).2.1 (tu k)
    have has : hasE (h.F.getD k fd0) e0 → (turn (h.F.getD k fd0) (tu k) 0).e1 = e0 ∨ (turn (h.F.getD k fd0) (tu k) 0).e2 = e0 ∨ (turn (h.F.getD k fd0) (tu k) 0).e3 = e0 := fun q => by
      unfold hasE at q
      match tu k with
      | 0 => exact q
      | 1 => exact q.elim (fun q => .inr (.inr q)) fun q => q.elim .inl fun q => .inr (.inl q)
      | _ + 2 => exact q.elim (fun q => .inr (.inl q)) fun q => q.elim (fun q => .inr (.inr q)) .inl
    have w := htu k (by rw [H.lF]; exact hk)
    rw [turn_k]
    have Kk := G.Kl k hk
    obtain ⟨r, node, pl, cr⟩ := facH_sound lay Hk.O5 HS G.sl1.le G.SL Kk rfl rfl rfl ⟨(rs _ f1 _).1, (rs _ f1 _).2.1⟩ ⟨(rs _ f2 _).1, (rs _ f2 _).2.1⟩ ⟨(rs _ f3 _).1, (rs _ f3 _).2.1⟩ (G.h60 _ f2) (G.h60 _ f3) w
    have b1 := G.h60 _ f1
    have b2 := G.h60 _ f2
    have b3 := G.h60 _ f3
    have s1 := sub _ f1
    have s2 := sub _ f2
    have s3 := sub _ f3
    refine G.face P H.lE f1 f2 f3 sub (fun e he => ((sub e he).2).trans (G.h60 e he)) (kl k hk) (r := r) (fun a b c h1 h2 h3 h4 h5 h6 => ?_) (fun a h1 h2 => ?_) (fun a h1 h2 => ?_)
    · have nd := node a b c (s1.1.trans h1) (h2.trans_le s1.2) (s2.1.trans h3) (h4.trans_le s2.2) (s3.1.trans h5) (h6.trans_le s3.2)
      rw [(rs _ f1 _).2.2 a (by omega), (rs _ f2 _).2.2 b (by omega), (rs _ f3 _).2.2 c (by omega)] at nd
      refine nd.trans ?_
      have key : (if l8 n.fl (turn (h.F.getD k fd0) (tu k) 0).e1 ≤ a ∧ a < l8 n.fh (turn (h.F.getD k fd0) (tu k) 0).e1 then n.δ else 0) +
          (if l8 n.fl (turn (h.F.getD k fd0) (tu k) 0).e2 ≤ b ∧ b < l8 n.fh (turn (h.F.getD k fd0) (tu k) 0).e2 then n.δ else 0) +
          (if l8 n.fl (turn (h.F.getD k fd0) (tu k) 0).e3 ≤ c ∧ c < l8 n.fh (turn (h.F.getD k fd0) (tu k) 0).e3 then n.δ else 0) + ln l.Ks k ≤ Ks k := by
        rw [kv]
        by_cases q : hasE (h.F.getD k fd0) e0
        · rw [if_pos q]
          rcases has q with q | q | q
          · rw [q, lo2, if_pos rfl] at h1; rw [q, hi2, if_pos rfl] at h2; rw [q, if_neg (nf a h1 h2)]; split_ifs <;> omega
          · rw [q, lo2, if_pos rfl] at h3; rw [q, hi2, if_pos rfl] at h4; rw [q, if_neg (nf b h3 h4)]; split_ifs <;> omega
          · rw [q, lo2, if_pos rfl] at h5; rw [q, hi2, if_pos rfl] at h6; rw [q, if_neg (nf c h5 h6)]; split_ifs <;> omega
        · rw [if_neg q]; split_ifs <;> omega
      omega
    · exact PlnP.sub _ _ _ _ _ (pl a (s1.1.trans h1) (h2.trans_le s1.2)) s2.1 s2.2 s3.1 s3.2
    · exact CrsP.sub _ _ _ _ _ (cr a (s1.1.trans h1) (h2.trans_le s1.2)) s2.1 s2.2 s3.1 s3.2
  have sums : (∑ k ∈ range 34, Ks k) + 2 * n.δ ≤ (∑ k ∈ range 34, ln l.Ks k) + 102 * n.δ := by
    have e : ∀ k ∈ range 34, Ks k + n.δ * (if hasE (h.F.getD k fd0) e0 then 1 else 0) = ln l.Ks k + 3 * n.δ := fun k _ => by rw [kv]; split_ifs <;> ring
    have s := sum_congr rfl e
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, card_range, smul_eq_mul] at s
    have := Nat.mul_le_mul_left n.δ (two_faces H he)
    omega
  have final := fin
  beta_reduce at final
  rw [H.lF] at final
  have U0 : 0 < q.U2 := by
    have : (0 : ℝ) < q.U2 := lt_of_lt_of_le (by unfold U; positivity) U2
    exact_mod_cast this
  replace final : q.U2 + ((List.zip l.mu Bs).map fun p => p.1 * p.2.k).sum + (∑ k ∈ range 34, Ks k) * 16777216 + (∑ i ∈ range 19, ht fun k => σ k i i) * 16777216 +
      q.P2 * (19 * l.m + ∑ i ∈ range 19, ln l.d i) ≤ (∑ k ∈ range h.N.length, ln l.ks k) * 524288 + q.os := fin_tightH final (by omega) sums
  have C : Cert leg 180960000 n' T hats p s0 o1 o2 oc q h (set8 lo e0 i) (set8 hi e0 (i + 2)) l Bs D E F σ tr tu Ks :=
    ⟨G.sv, G.out, fun k hk => by rw [H.lF] at hk; exact ⟨kl k hk, face k hk⟩, final⟩
  refine cert_shut K P Q U2 p0 p1 H hb hN C Y hY A τ hτ fun e he' => ?_
  rw [lo2, hi2]
  by_cases q : e = e0
  · subst q; rw [if_pos rfl, if_pos rfl]; exact ⟨i, le_rfl, by omega, ix⟩
  · rw [if_neg q, if_neg q]; exact box e he'
end N19.Hull
