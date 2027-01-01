import N19.Bound.SecondOrder

/-! # Certificates with general conditions

A condition of a certificate has the form `∑ (D - E) ⟪Y i, Y j⟫ + F P₂(⟪Y i, Y j⟫) ≥ -k / 2^50` (units as in the kernel). `CondP b D E F N`: it holds for every configuration of unit vectors
without the property `N`. A ball is the special case `E = 3 F`; a condition that is linear in the inner products has `F = 0`. -/
noncomputable section
namespace N19.Hull
open Finset CAP.Face CAP.Face.K CaseGeometry N19.Near N19.Lab
open scoped RealInnerProductSpace
attribute [local irreducible] CAP.Face.pk
local notation "B" => (4294967296 : ℕ)

/-- the function of a condition -/
def cof (D E F : ℕ → ℕ → ℕ) (Y : Config) (σ : Equiv.Perm Label) : ℝ :=
  ∑ i : Label, ∑ j : Label, (((D (nu σ i) (nu σ j) : ℝ) - E (nu σ i) (nu σ j)) * ⟪Y i, Y j⟫ + F (nu σ i) (nu σ j) * ((3 * ⟪Y i, Y j⟫ ^ 2 - 1) / 2)) / 2 ^ 26
structure CondP (b : Bq) (D E F : ℕ → ℕ → ℕ) (N : Config → Equiv.Perm Label → Prop) : Prop where
  P : BqP b D E F
  z : ∀ i < 19, D i i = 0 ∧ E i i = 0 ∧ F i i = 0
  s : ∀ i < 19, ∀ j < 19, D i j = D j i ∧ E i j = E j i ∧ F i j = F j i
  k : ∀ (Y : Config) (σ : Equiv.Perm Label), (∀ i, ‖Y i‖ = 1) → ¬N Y σ → -((b.k : ℝ) / 2 ^ 50) ≤ cof D E F Y σ
/-- a ball is a condition -/
theorem BallP.cond {b : Bq} {D E F : ℕ → ℕ → ℕ} {ρ : ℝ} (h : BallP b D E F ρ) {N : Config → Equiv.Perm Label → Prop} (hN : ∀ Y σ, dst D E F Y σ < ρ → N Y σ) : CondP b D E F N where
  P := h.P
  z := h.z
  s := h.s
  k Y σ _ no := by
    have := ball_one (σ := σ) (Y := Y) h
    have d : ρ ≤ dst D E F Y σ := not_lt.mp fun l => no (hN Y σ l)
    unfold cof; linarith

section
variable {σ : Equiv.Perm Label}
/-- the sum of the conditions of a list -/
theorem conds_sum {Y : Config} {D E F : Bq → ℕ → ℕ → ℕ} : ∀ {l : List (ℕ × Bq)}, (∀ x ∈ l, -((x.2.k : ℝ) / 2 ^ 50) ≤ cof (D x.2) (E x.2) (F x.2) Y σ) →
    -((((l.map fun p => p.1 * p.2.k).sum : ℕ) : ℝ) / 2 ^ 50) ≤ ∑ i : Label, ∑ j : Label, ∑ k ∈ range 6, (balA D E F l k (nu σ i) (nu σ j) : ℝ) / 2 ^ 26 * Zonal.P (k + 1) ⟪Y i, Y j⟫ := by
  intro l
  simp only [bal_term]
  induction l with
  | nil => intro _; simp [bterm, lsum]
  | cons x l ih =>
    intro h
    have i1 := ih fun y hy => h y (by simp [hy])
    have m := mul_le_mul_of_nonneg_left (h x (by simp)) (Nat.cast_nonneg (α := ℝ) x.1)
    have sp : ∑ i : Label, ∑ j : Label, bterm D E F (x :: l) (nu σ i) (nu σ j) ⟪Y i, Y j⟫ =
        (x.1 : ℝ) * cof (D x.2) (E x.2) (F x.2) Y σ + ∑ i : Label, ∑ j : Label, bterm D E F l (nu σ i) (nu σ j) ⟪Y i, Y j⟫ := by
      unfold cof
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      unfold bterm
      rw [lsum_cons, lsum_cons, lsum_cons]; ring
    rw [sp]
    simp only [List.map_cons, List.sum_cons]
    push_cast at i1 m ⊢
    have r : (x.1 : ℝ) * -((x.2.k : ℝ) / 2 ^ 50) = -(x.1 * (x.2.k : ℝ) / 2 ^ 50) := by ring
    rw [r] at m
    rw [add_div]
    linarith
end

variable {T : List Nd}
/-- **A certificate closes its box.** -/
theorem cert_shutC (K : Known) {far n' : ℕ} {R : List Row} {hats : List ℕ} {p : ℕ → ℝ} {s0 o1 o2 oc : ℕ} {q : Cq} (P : CqP leg 180960000 far n' T R hats p s0 o1 o2 oc q)
    (Q : CqF q s0 o1 o2 oc) (U2 : U * 2 ^ 51 ≤ q.U2) (p0 : p 0 ≤ -1) (p1 : conp% ≤ p n') {h : Hd} (H : HdP h) {lo hi : ℕ} {l : Lq} {Bs : List Bq} {D E F : Bq → ℕ → ℕ → ℕ}
    {N : Config → Equiv.Perm Label → Prop} (hb : ∀ b ∈ Bs, CondP b (D b) (E b) (F b) N) {s : ℕ → ℕ → ℕ → ℕ} {tr : ℕ → ℕ → ℝ} {tu Ks : ℕ → ℕ}
    (t : Cert leg 180960000 n' T hats p s0 o1 o2 oc q h lo hi l Bs D E F s tr tu Ks) : Shut T h N lo hi := by
  have mem : ∀ x ∈ List.zip l.mu Bs, x.2 ∈ Bs := fun x hx => (List.of_mem_zip (a := x.1) (b := x.2) hx).2
  have hb : ∀ x ∈ List.zip l.mu Bs, CondP x.2 (D x.2) (E x.2) (F x.2) N := fun x hx => hb _ (mem x hx)
  intro Y hY A σ hσ box
  have e := cert_energy K.h11 K.h15 K.h19 K.h23 hY A H hσ P Q p0 p1 box (fun x hx => (hb x hx).P) (fun x hx => (hb x hx).z) (fun x hx => (hb x hx).s) t
  have lt := (K.h07 Y hY).1
  by_contra no
  have b := conds_sum (Y := Y) (σ := σ) (D := D) (E := E) (F := F) fun x hx => (hb x hx).k Y σ hY.1.2 no
  rw [add_div] at e
  have u : U * 2 ≤ (q.U2 : ℝ) / 2 ^ 50 := by rw [le_div_iff₀ (by positivity)]; linarith
  linarith
/-- **A leaf certificate that passes the test of the second order closes its box.** `N` holds in every ball of the certificate. -/
theorem leafC (K : Known) {far n' : ℕ} {R : List Row} {hats : List ℕ} {p : ℕ → ℝ} {s0 o1 o2 oc : ℕ} {q : Cq} (P : CqP leg 180960000 far n' T R hats p s0 o1 o2 oc q)
    {kk : Hk} (Hk : HkP kk) (ee : ∀ i, i + 1 < T.length → dg B q.sc.E i = (iv T i).e)
    (Q : CqF q s0 o1 o2 oc) (U2 : U * 2 ^ 51 ≤ q.U2) (p0 : p 0 ≤ -1) (p1 : conp% ≤ p n') {h : Hd} (H : HdP h) {lo hi : ℕ} {l : Lq} {Bs : List Bq} {D E F : Bq → ℕ → ℕ → ℕ}
    {N : Config → Equiv.Perm Label → Prop} (hb : ∀ b ∈ Bs, CondP b (D b) (E b) (F b) N) (t : leafH q kk (hqOf h) Bs lo hi l = true) : Shut T h N lo hi :=
  let ⟨_, _, _, C, _⟩ := leafH_sound P Hk ee (ends_ok H).1 (ends_ok H).2 H.lE H.lF (fun f hf => (H.F f hf).2.1) (fun x hx => (hb x.2 (List.of_mem_zip (a := x.1) (b := x.2) hx).2).P) t
  cert_shutC K P Q U2 p0 p1 H hb C

set_option maxHeartbeats 1000000 in
/-- **A certificate that passes the test of the second order tightens its box.** -/
theorem tightC (K : Known) {far n' : ℕ} {R : List Row} {hats : List ℕ} {p : ℕ → ℝ} {s0 o1 o2 oc : ℕ} {q : Cq} (P : CqP leg 180960000 far n' T R hats p s0 o1 o2 oc q)
    {kk : Hk} (Hk : HkP kk) (ee : ∀ i, i + 1 < T.length → dg B q.sc.E i = (iv T i).e)
    (Q : CqF q s0 o1 o2 oc) (U2 : U * 2 ^ 51 ≤ q.U2) (p0 : p 0 ≤ -1) (p1 : conp% ≤ p n') {h : Hd} (H : HdP h) {lo hi : ℕ} {n : Tn} {l : Lq} {Bs : List Bq} {D E F : Bq → ℕ → ℕ → ℕ}
    {N : Config → Equiv.Perm Label → Prop} (hb : ∀ b ∈ Bs, CondP b (D b) (E b) (F b) N) (t : leafR q kk (hqOf h) Bs lo hi n l = true) : Red T h N lo hi n.lo' n.hi' := by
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
  refine cert_shutC K P Q U2 p0 p1 H hb C Y hY A τ hτ fun e he' => ?_
  rw [lo2, hi2]
  by_cases q : e = e0
  · subst q; rw [if_pos rfl, if_pos rfl]; exact ⟨i, le_rfl, by omega, ix⟩
  · rw [if_neg q, if_neg q]; exact box e he'
/-- **A certificate that passes its test treats its box.** -/
theorem cert_redC (K : Known) {T : List Nd} {far n' : ℕ} {R : List Row} {hats : List ℕ} {p : ℕ → ℝ} {s0 o1 o2 oc : ℕ} {q : Cq} (P : CqP leg 180960000 far n' T R hats p s0 o1 o2 oc q)
    {kk : Hk} (Hk : HkP kk) (ee : ∀ i, i + 1 < T.length → dg B q.sc.E i = (iv T i).e)
    (Q : CqF q s0 o1 o2 oc) (U2 : U * 2 ^ 51 ≤ q.U2) (p0 : p 0 ≤ -1) (p1 : conp% ≤ p n') {h : Hd} (H : HdP h) {Bs : List Bq} {N : Config → Equiv.Perm Label → Prop}
    (hb : ∀ b ∈ Bs, CondP b (dB b) (eB b) (fB b) N) {x : Ce} (t : ceH q kk (hqOf h) Bs z0 x = true) :
    Red T h N (bxC x).1 (bxC x).2.1 (bxC x).2.2.1 (bxC x).2.2.2 := by
  have g : ∀ b ∈ pickB Bs z0 x.bs, CondP b (dB b) (eB b) (fB b) N := fun b m => by
    rcases pick_cases b m with m | rfl
    · exact hb b m
    · exact z0_ok.1.cond fun Y σ l => (z0_ok.2 Y σ l).elim
  obtain ⟨lo, hi, bs, n, l⟩ := x
  cases n with
  | none => exact fun Y hY A σ hσ b => .inl (leafC K P Hk ee Q U2 p0 p1 H g t Y hY A σ hσ b)
  | some n => exact tightC K P Hk ee Q U2 p0 p1 H g t

end N19.Hull
