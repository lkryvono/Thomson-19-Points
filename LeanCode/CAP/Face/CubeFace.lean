module

public import CAP.Face.Sum
public import CAP.Face.CubeQuot
public import CAP.Face.Slab
public import CAP.Face.BaseKernel

/-! # The inequality of a face from the tests in lanes -/

@[expose] public noncomputable section
namespace CAP.Face
open Real K

local notation "B" => (4294967296 : ℕ)
attribute [local irreducible] pk

/-! ### The base values -/
def dn : List ℕ → List ℕ → ℕ
  | n :: ns, q :: qs => n * q + dn ns qs
  | _, _ => 0
theorem dotN_eq : ∀ (ns qs : List ℕ) (s : ℕ), dotN ns qs s = s + dn ns qs := by
  intro ns
  induction ns with
  | nil => intro qs s; rfl
  | cons n ns ih =>
    intro qs s
    cases qs with
    | nil => rfl
    | cons q qs => simp only [dn]; rw [← add_assoc]; exact ih qs (s + n * q)
/-- the combination in a lane -/
def dl (t : ℕ) : List ℕ → List ℕ → ℕ
  | n :: ns, q :: qs => n * dg B q t + dl t ns qs
  | _, _ => 0
theorem dn_pk {N : ℕ} : ∀ {ns qs : List ℕ}, (∀ q ∈ qs, q < B ^ N) → dn ns qs = pk B N fun t => dl t ns qs := by
  intro ns
  induction ns with
  | nil => intro qs _; simp only [dn, dl, pk_zero]
  | cons n ns ih =>
    intro qs h
    cases qs with
    | nil => simp only [dn, dl, pk_zero]
    | cons q qs =>
      simp only [dn, dl]
      rw [ih fun x hx => h x (by simp [hx]), ← pk_add, ← pk_mul, pk_dg (h q (by simp))]

/-- the base value in the lane `t` -/
def bv (m : ℕ) (nu : List ℕ) (T : Tb) (t : ℕ) : ℕ := m * dg B T.a t + dg B T.d t + dl t nu T.q
def tb0 : Tb := ⟨0, 0, [], 0, 0, 0⟩

/-- Sizes of the tables of a slab. -/
structure TbP (T : Tb) (len : ℕ) : Prop where
  a : T.a < B ^ NL
  d : T.d < B ^ NL
  q : ∀ q ∈ T.q, q < B ^ NL
  lq : T.q.length = len
  v1 : T.v1 < B ^ NL
  v2 : T.v2 < B ^ NL
  v3 : T.v3 < B ^ NL
  la : ∀ t < NL, dg B T.a t < 524288
  ld : ∀ t < NL, dg B T.d t ≤ 536870912
  lm : ∀ t < NL, ∀ q ∈ T.q, dg B q t < 1048576
  l1 : ∀ t < NL, dg B T.v1 t < 262144
  l2 : ∀ t < NL, dg B T.v2 t < 262144
  l3 : ∀ t < NL, dg B T.v3 t < 262144

theorem dl_le {t : ℕ} : ∀ {ns qs : List ℕ}, (∀ q ∈ qs, dg B q t < 1048576) → dl t ns qs ≤ ns.sum * 1048576 := by
  intro ns
  induction ns with
  | nil => intro qs _; simp [dl]
  | cons n ns ih =>
    intro qs h
    cases qs with
    | nil => simp [dl]
    | cons q qs =>
      simp only [dl, List.sum_cons]
      have h1 := Nat.mul_le_mul_left n (h q (by simp)).le
      have := ih (qs := qs) fun x hx => h x (by simp [hx])
      rw [add_mul]; omega

theorem base_slab {H30 m : ℕ} (hH : H30 = pk B NL fun _ => 3221225472) {nu : List ℕ} {T : Tb} (P : TbP T nu.length) (hm : m ≤ 1024) (hn : nu.sum ≤ 1024)
    (h : Nat.beq (Nat.land (dotN nu T.q (m * T.a + T.d)) H30) 0 = true) :
    SlP ⟨dotN nu T.q (m * T.a + T.d), T.v1, T.v2, T.v3⟩ (bv m nu T) (dg B T.v1) (dg B T.v2) (dg B T.v3) := by
  have e : dotN nu T.q (m * T.a + T.d) = pk B NL (bv m nu T) := by
    rw [dotN_eq, dn_pk P.q]
    nth_rewrite 1 [← pk_dg P.a, ← pk_dg P.d]
    rw [pk_mul, pk_add, pk_add]; rfl
  have lt : ∀ t < NL, bv m nu T t < B := fun t ht => by
    have h1 := Nat.mul_le_mul hm (P.la t ht).le
    have h2 := P.ld t ht
    have h3 := (dl_le (ns := nu) fun q hq => P.lm t ht q hq).trans (Nat.mul_le_mul_right _ hn)
    unfold bv; omega
  refine ⟨e, (pk_dg P.v1).symm, (pk_dg P.v2).symm, (pk_dg P.v3).symm, fun t ht => ?_, P.l1, P.l2, P.l3⟩
  have h : dotN nu T.q (m * T.a + T.d) &&& H30 = 0 := Nat.eq_of_beq_eq_true h
  rw [e, hH, show B = 2 ^ 32 by norm_num] at h
  rw [pk_land (fun t ht => by have := lt t ht; norm_num; exact this) (fun _ _ => by norm_num)] at h
  have h := congrArg (fun x => dg (2 ^ 32) x t) h
  have h : dg (2 ^ 32) _ t = dg (2 ^ 32) 0 t := h
  rw [dg_pk (fun j _ => lt_of_le_of_lt Nat.and_le_right (by norm_num)) ht, show dg (2 ^ 32) 0 t = 0 by unfold dg; simp] at h
  have l := lt t ht
  generalize bv m nu T t = y at *
  have g : y / 2 ^ 30 &&& 3 = 0 := by
    have := congrArg (· / 2 ^ 30) h
    simp only [Nat.and_div_two_pow] at this
    norm_num at this ⊢; exact this
  rw [show 3 = 2 ^ 2 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by norm_num; omega))] at g
  have := (Nat.div_eq_zero_iff).mp g
  norm_num at this; omega

theorem bases_sound {H30 m : ℕ} (hH : H30 = pk B NL fun _ => 3221225472) {nu : List ℕ} (hm : m ≤ 1024) (hn : nu.sum ≤ 1024) :
    ∀ {l : List Tb} {f : List Sl → Bool}, (∀ T ∈ l, TbP T nu.length) → bases H30 m nu f l = true →
    ∃ r : List Sl, f r = true ∧ r.length = l.length ∧ ∀ a < r.length, SlP (r.getD a ⟨0, 0, 0, 0⟩) (bv m nu (l.getD a tb0)) (dg B (l.getD a tb0).v1)
      (dg B (l.getD a tb0).v2) (dg B (l.getD a tb0).v3) := by
  intro l
  induction l with
  | nil => intro f _ h; exact ⟨[], h, rfl, fun a ha => by simp at ha⟩
  | cons T l ih =>
    intro f P h
    have h : frc (dotN nu T.q (m * T.a + T.d)) (fun b => Nat.beq (Nat.land b H30) 0 && bases H30 m nu (fun r => f (⟨b, T.v1, T.v2, T.v3⟩ :: r)) l) = true := h
    rw [frc_eq, Bool.and_eq_true] at h
    obtain ⟨r, h1, h2, h3⟩ := ih (fun x hx => P x (by simp [hx])) h.2
    refine ⟨_, h1, by simp [h2], fun a ha => ?_⟩
    cases a with
    | zero => simpa using base_slab hH (P T (by simp)) hm hn h.1
    | succ a => simpa using h3 a (by simpa using ha)
end CAP.Face
