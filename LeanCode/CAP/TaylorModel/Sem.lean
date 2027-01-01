module

public import CAP.TaylorModel.ProgSound
public import CAP.TaylorModel.Int2Sound

/-!
# A semantics of Taylor models, and the composite operations for every semantics

`Sem X` is a context `c`, a set `D` of points of `X` and an enclosure `Encl T f` of a function `f : X → ℝ` by a
model `T`, together with the soundness of the elementary operations of `Core.lean` (`neg`, `add`, `addC`, `smul`,
`mul`, `refresh`, the two range bounds). The composite operations are compositions of these in the kernel code,
and their soundness is proved here once, for every semantics:

* `Sem.constTM_sound`, `Sem.hornerQ_sound`;
* `Sem.recip_sound`, `Sem.invN_sound`, `Sem.divN_sound` (a reciprocal by Newton's iteration and its test);
* `Sem.expSeries_sound`, `Sem.sqIter_sound`, `Sem.expTM_sound`;
* `Sem.altGo_sound`, `Sem.altSeries_sound`, `Sem.cosTM_sound`, `Sem.sinTM_sound`;
* `Sem.powT_sound`, `Sem.exTM_sound` (the model of an expression), `Sem.tmProg_sound` (a list of expressions).

The proofs are those of `Comp.lean`, `Transc.lean`, `TrigSound.lean` and `ProgSound.lean` for one variable; they
use the elementary operations only through their soundness. The models of a pattern of kept slots (`Pat`), in
particular the models in two variables, are a semantics (`Pat.sem`, `TwoSound.lean`).
-/

@[expose] public section

namespace CAP.TaylorModel

open CAP.Interval (Ex factN serK serF serDen horR)

/-- A semantics of the models of a context on a set of points. -/
structure Sem (X : Type*) where
  /-- the context -/
  c : Ctx
  /-- the points -/
  D : Set X
  /-- the enclosure of a function by a model -/
  Encl : TM → (X → ℝ) → Prop
  hS : c.twoS = 2 ^ c.S
  congr : ∀ {T : TM} {f g : X → ℝ}, Encl T f → (∀ x ∈ D, f x = g x) → Encl T g
  of_fields : ∀ {T T' : TM} {f : X → ℝ}, Encl T f → T'.v = T.v → T'.a = T.a → T'.s = T.s → T'.e = T.e →
    Encl T' f
  widen : ∀ {T : TM} {f g : X → ℝ} (δ : ℕ), Encl T f → (∀ x ∈ D, |g x - f x| ≤ (δ : ℝ) / 2 ^ c.S) →
    Encl (widen T δ) g
  self : ∀ {T : TM} {f : X → ℝ}, Encl T f → ∃ g, Encl (polyOnly T) g
  range : ∀ {T : TM} {f : X → ℝ}, Encl T f → ∀ x ∈ D, |f x| ≤ (range T : ℝ) / 2 ^ c.S
  rangeX : ∀ {T : TM} {f : X → ℝ}, Encl T f → ∀ x ∈ D, |f x| ≤ (rangeX c T : ℝ) / 2 ^ c.S
  zero : Encl zeroTM (fun _ => 0)
  neg : ∀ {A : TM} {f : X → ℝ}, Encl A f → Encl (neg c A) (fun x => -f x)
  add : ∀ {A B : TM} {f g : X → ℝ}, Encl A f → Encl B g → (add c A B).ok = true →
    Encl (add c A B) (fun x => f x + g x)
  addC : ∀ {A : TM} {f : X → ℝ}, Encl A f → ∀ (ng : Bool) (mag dq : ℕ) (κ : ℝ),
    |κ - (if ng then -(mag : ℝ) else mag) / 2 ^ c.S| ≤ (dq : ℝ) / 2 ^ c.S → (addC c ng mag dq A).ok = true →
    Encl (addC c ng mag dq A) (fun x => f x + κ)
  smul : ∀ {A : TM} {f : X → ℝ}, Encl A f → ∀ (ng : Bool) (q dq : ℕ) (σ : ℝ),
    |σ - (if ng then -(q : ℝ) else q) / 2 ^ c.S| ≤ (dq : ℝ) / 2 ^ c.S → (smul c ng q dq A).ok = true →
    Encl (smul c ng q dq A) (fun x => σ * f x)
  mul : ∀ {A B : TM} {f g : X → ℝ}, Encl A f → Encl B g → (mul c A B).ok = true →
    Encl (mul c A B) (fun x => f x * g x)
  refresh : ∀ {A : TM} {f : X → ℝ}, Encl A f → Encl (refresh c A) f

namespace Sem

variable {X : Type*} (M : Sem X)

/-! ## Constants and fixed polynomials -/

theorem ratMag_eq (n d : ℕ) : ratMag M.c n d = (n * 2 ^ M.c.S) / d := by
  show Nat.div (Nat.mul n M.c.twoS) d = _
  rw [M.hS]
  rfl

theorem ratMag_err (a : Bool × ℕ × ℕ) :
    |qval a - (if a.1 then -((ratMag M.c a.2.1 a.2.2 : ℕ) : ℝ) else ((ratMag M.c a.2.1 a.2.2 : ℕ) : ℝ)) /
      2 ^ M.c.S| ≤ ((1 : ℕ) : ℝ) / 2 ^ M.c.S := by
  have h := CAP.TaylorModel.ratMag_err (N := 0) (S := M.c.S) (B := 0) (W := 0) a
  have e : ratMag (mkCtx 0 M.c.S 0 0) a.2.1 a.2.2 = ratMag M.c a.2.1 a.2.2 := by
    rw [M.ratMag_eq]
    rfl
  rw [e] at h
  exact h

/-- The number `1` is the constant `twoS` units. -/
theorem one_exact : |(1 : ℝ) - (if false = true then -((M.c.twoS : ℕ) : ℝ) else ((M.c.twoS : ℕ) : ℝ)) / 2 ^ M.c.S|
    ≤ ((0 : ℕ) : ℝ) / 2 ^ M.c.S := by
  rw [M.hS]
  simp

theorem const_exact (n : ℕ) :
    |(n : ℝ) - (if false = true then -((Nat.mul n M.c.twoS : ℕ) : ℝ) else ((Nat.mul n M.c.twoS : ℕ) : ℝ)) /
      2 ^ M.c.S| ≤ ((0 : ℕ) : ℝ) / 2 ^ M.c.S := by
  have h := CAP.TaylorModel.const_exact M.c.S n
  rw [← M.hS] at h
  exact h

theorem constTM_sound (ng : Bool) (mag dq : ℕ) (κ : ℝ)
    (hκ : |κ - (if ng then -(mag : ℝ) else mag) / 2 ^ M.c.S| ≤ (dq : ℝ) / 2 ^ M.c.S)
    (hok : (constTM M.c ng mag dq).ok = true) : M.Encl (constTM M.c ng mag dq) (fun _ => κ) :=
  M.congr (M.addC M.zero ng mag dq κ hκ hok) (fun x _ => by simp)

theorem hornerQ_sound {G : TM} {g : X → ℝ} (hG : M.Encl G g) :
    ∀ (L : List (Bool × ℕ × ℕ)), (hornerQ M.c G L).ok = true →
      M.Encl (hornerQ M.c G L) (fun x => evalQ L (g x))
  | [], _ => M.congr M.zero (fun x _ => by simp [evalQ])
  | [a], hok => by
    have h := M.constTM_sound a.1 (ratMag M.c a.2.1 a.2.2) 1 (qval a) (M.ratMag_err a) hok
    exact M.congr h (fun x _ => by simp [evalQ])
  | a :: b :: rest, hok => by
    have hok1 : (CAP.TaylorModel.mul M.c (hornerQ M.c G (b :: rest)) G).ok = true := addC_ok hok
    have hok2 := (mul_ok hok1).1
    have ih := hornerQ_sound hG (b :: rest) hok2
    have hm := M.mul ih hG hok1
    have h := M.addC hm a.1 (ratMag M.c a.2.1 a.2.2) 1 (qval a) (M.ratMag_err a) hok
    refine M.congr h (fun x _ => ?_)
    show evalQ (b :: rest) (g x) * g x + qval a = evalQ (a :: b :: rest) (g x)
    simp only [evalQ]
    ring

/-! ## Reciprocals -/

/-- A model has a polynomial: without its error it encloses a function. -/
def Poly (T : TM) : Prop := ∃ g, M.Encl (polyOnly T) g

/-- A model encloses the function of its polynomial. -/
theorem Poly.encl {M : Sem X} {T : TM} (h : M.Poly T) : ∃ r, M.Encl (polyOnly T) r ∧ M.Encl T r := by
  obtain ⟨r, hr⟩ := h
  refine ⟨r, hr, M.of_fields (M.widen T.e hr (fun x _ => ?_)) rfl rfl rfl (Nat.zero_add _).symm⟩
  rw [sub_self, abs_zero]
  positivity

/-- `recip` certifies `q ≠ 0` on `D` and encloses `1/q` by the polynomial of the witness. -/
theorem recip_sound {Q R : TM} {q : X → ℝ} (hQ : M.Encl Q q) (hR : M.Poly R)
    (hok : (recip M.c Q R).ok = true) :
    (∀ x ∈ M.D, q x ≠ 0) ∧ M.Encl (recip M.c Q R) (fun x => (q x)⁻¹) := by
  obtain ⟨r, hr0, hrR⟩ := hR.encl
  have hokE : (recip M.c Q R).ok = (R.ok &&
      (CAP.TaylorModel.addC M.c false M.c.twoS 0 (CAP.TaylorModel.neg M.c (CAP.TaylorModel.mul M.c R Q))).ok &&
      Nat.blt (2 * CAP.TaylorModel.rangeX M.c (CAP.TaylorModel.addC M.c false M.c.twoS 0
        (CAP.TaylorModel.neg M.c (CAP.TaylorModel.mul M.c R Q)))) M.c.twoS) := rfl
  rw [hokE] at hok
  simp only [Bool.and_eq_true, Nat.blt_eq] at hok
  obtain ⟨⟨_, hDok⟩, heps⟩ := hok
  have hnegok : (CAP.TaylorModel.neg M.c (CAP.TaylorModel.mul M.c R Q)).ok = true := addC_ok hDok
  have hmulok : (CAP.TaylorModel.mul M.c R Q).ok = true := hnegok
  have hM := M.mul hrR hQ hmulok
  have hN := M.neg hM
  have hDc := M.addC hN false M.c.twoS 0 1 M.one_exact hDok
  have hrange := M.rangeX hDc
  set eps := CAP.TaylorModel.rangeX M.c (CAP.TaylorModel.addC M.c false M.c.twoS 0
    (CAP.TaylorModel.neg M.c (CAP.TaylorModel.mul M.c R Q))) with heps_def
  rw [M.hS] at heps
  have hD : (0 : ℝ) < 2 ^ M.c.S := by positivity
  have hepsR : (eps : ℝ) / 2 ^ M.c.S < 1 / 2 := by
    rw [div_lt_iff₀ hD]
    have : ((2 * eps : ℕ) : ℝ) < ((2 ^ M.c.S : ℕ) : ℝ) := by exact_mod_cast heps
    push_cast at this
    linarith
  have hpt : ∀ x ∈ M.D, q x ≠ 0 ∧
      |(q x)⁻¹ - r x| ≤ (eps : ℝ) / 2 ^ M.c.S * ((R.s : ℝ) / 2 ^ M.c.S) / (1 - (eps : ℝ) / 2 ^ M.c.S) := by
    intro x hx
    have h1 := hrange x hx
    have h2 : |1 - r x * q x| ≤ (eps : ℝ) / 2 ^ M.c.S := by
      rw [show 1 - r x * q x = -(r x * q x) + 1 by ring]
      exact h1
    have h3 : |r x| ≤ (R.s : ℝ) / 2 ^ M.c.S := by
      have := M.range hr0 x hx
      simpa [CAP.TaylorModel.range, polyOnly] using this
    exact recip_err_real h2 hepsR h3
  refine ⟨fun x hx => (hpt x hx).1, ?_⟩
  have he : (recip M.c Q R).e = R.e + (R.s * eps + (2 ^ M.c.S - eps - 1)) / (2 ^ M.c.S - eps) := by
    show R.e + (R.s * eps + (M.c.twoS - eps - 1)) / (M.c.twoS - eps) = _
    rw [M.hS]
  refine M.of_fields (M.widen (R.e + (R.s * eps + (2 ^ M.c.S - eps - 1)) / (2 ^ M.c.S - eps)) hr0
    (fun x hx => ?_)) rfl rfl rfl (by rw [he]; exact (Nat.zero_add _).symm)
  have h := (hpt x hx).2
  have hden : 0 < 2 ^ M.c.S - eps := by omega
  have hceil := le_ceil_div (R.s * eps) (2 ^ M.c.S - eps) hden
  have hepsle : eps ≤ 2 ^ M.c.S := by omega
  have hcastden : ((2 ^ M.c.S - eps : ℕ) : ℝ) = 2 ^ M.c.S - eps := by push_cast [Nat.cast_sub hepsle]; ring
  rw [hcastden] at hceil
  push_cast at hceil
  have hRe : (0 : ℝ) ≤ R.e := by positivity
  have hdpos : (0 : ℝ) < 2 ^ M.c.S - eps := by
    have : ((eps : ℕ) : ℝ) < ((2 ^ M.c.S : ℕ) : ℝ) := by exact_mod_cast (by omega : eps < 2 ^ M.c.S)
    push_cast at this
    linarith
  have hfrac : (eps : ℝ) / 2 ^ M.c.S * ((R.s : ℝ) / 2 ^ M.c.S) / (1 - (eps : ℝ) / 2 ^ M.c.S) =
      ((R.s : ℝ) * eps / (2 ^ M.c.S - eps)) / 2 ^ M.c.S := by
    field_simp
  rw [hfrac] at h
  push_cast
  calc |(q x)⁻¹ - r x| ≤ ((R.s : ℝ) * eps / (2 ^ M.c.S - eps)) / 2 ^ M.c.S := h
    _ ≤ ((((R.s * eps + (2 ^ M.c.S - eps - 1)) / (2 ^ M.c.S - eps) : ℕ) : ℝ)) / 2 ^ M.c.S :=
        div_le_div_of_nonneg_right (by exact_mod_cast hceil) hD.le
    _ ≤ ((R.e : ℝ) + (((R.s * eps + (2 ^ M.c.S - eps - 1)) / (2 ^ M.c.S - eps) : ℕ) : ℝ)) / 2 ^ M.c.S := by
        gcongr
        linarith

theorem constTM_poly (ng : Bool) (mag dq : ℕ) (hok : (constTM M.c ng mag dq).ok = true) :
    M.Poly (constTM M.c ng mag dq) :=
  M.self (M.constTM_sound ng mag dq ((if ng then -(mag : ℝ) else mag) / 2 ^ M.c.S)
    (by rw [sub_self, abs_zero]; positivity) hok)

theorem inv0_poly {D : TM} (hok : (inv0 M.c D).ok = true) : M.Poly (inv0 M.c D) :=
  M.constTM_poly (coef0 M.c D).1 (Nat.div (Nat.mul M.c.twoS M.c.twoS) (coef0 M.c D).2) 0 hok

theorem newtonStep_poly {D R : TM} {d : X → ℝ} (hD : M.Encl D d) (hR : M.Poly R)
    (hok : (newtonStep M.c D R).ok = true) : M.Poly (newtonStep M.c D R) := by
  obtain ⟨r, _, hr⟩ := hR.encl
  have hok' : (CAP.TaylorModel.add M.c R (CAP.TaylorModel.mul M.c R (CAP.TaylorModel.refresh M.c
      (CAP.TaylorModel.addC M.c false M.c.twoS 0
        (CAP.TaylorModel.neg M.c (CAP.TaylorModel.mul M.c R D)))))).ok = true := hok
  have h1 := add_ok hok'
  have h2 := mul_ok h1.2
  have hE : (CAP.TaylorModel.addC M.c false M.c.twoS 0
      (CAP.TaylorModel.neg M.c (CAP.TaylorModel.mul M.c R D))).ok = true := h2.2
  have h3 : (CAP.TaylorModel.neg M.c (CAP.TaylorModel.mul M.c R D)).ok = true := addC_ok hE
  have h4 : (CAP.TaylorModel.mul M.c R D).ok = true := h3
  have hm := M.mul hr hD h4
  have hn := M.neg hm
  have ha := M.addC hn false M.c.twoS 0 1 M.one_exact hE
  have hf := M.refresh ha
  have hm2 := M.mul hr hf h1.2
  have hp := M.self (M.add hr hm2 hok')
  exact hp

theorem newton_poly {D : TM} {d : X → ℝ} (hD : M.Encl D d) (tol : ℕ) :
    ∀ (k : ℕ) (R : TM), M.Poly R → (newton M.c D tol k R).ok = true → M.Poly (newton M.c D tol k R)
  | 0, _, hR, _ => hR
  | k + 1, R, hR, h => by
    have e : newton M.c D tol (k + 1) R = cond (Nat.ble (Nat.mul 8 (CAP.TaylorModel.rangeX M.c
        (CAP.TaylorModel.addC M.c false M.c.twoS 0 (CAP.TaylorModel.neg M.c (CAP.TaylorModel.mul M.c R D)))))
        (Nat.add (Nat.mul 9 (CAP.TaylorModel.addC M.c false M.c.twoS 0
          (CAP.TaylorModel.neg M.c (CAP.TaylorModel.mul M.c R D))).e) (Nat.mul 8 tol))) R
        (newton M.c D tol k (newtonStep M.c D R)) := rfl
    rw [e] at h ⊢
    cases hb : Nat.ble (Nat.mul 8 (CAP.TaylorModel.rangeX M.c
        (CAP.TaylorModel.addC M.c false M.c.twoS 0 (CAP.TaylorModel.neg M.c (CAP.TaylorModel.mul M.c R D)))))
        (Nat.add (Nat.mul 9 (CAP.TaylorModel.addC M.c false M.c.twoS 0
          (CAP.TaylorModel.neg M.c (CAP.TaylorModel.mul M.c R D))).e) (Nat.mul 8 tol)) <;> rw [hb] at h
    · have h' : (newton M.c D tol k (newtonStep M.c D R)).ok = true := h
      have hs := newton_ok k _ h'
      exact newton_poly hD tol k _ (M.newtonStep_poly hD hR hs) h'
    · exact hR

/-- `1/d` by Newton steps in the kernel (any number; verified by `recip`). -/
theorem invN_sound {D : TM} {d : X → ℝ} (hD : M.Encl D d) (k tol : ℕ) (hok : (invN M.c k tol D).ok = true) :
    (∀ x ∈ M.D, d x ≠ 0) ∧ M.Encl (invN M.c k tol D) (fun x => (d x)⁻¹) := by
  have h1 := (recip_ok hok).1
  have h3 := newton_ok k _ h1
  exact M.recip_sound hD (M.newton_poly hD tol k _ (M.inv0_poly h3) h1) hok

/-- `f/d` by Newton steps in the kernel. -/
theorem divN_sound {F D : TM} {f d : X → ℝ} (hF : M.Encl F f) (hD : M.Encl D d) (k tol : ℕ)
    (hok : (divN M.c k tol F D).ok = true) :
    (∀ x ∈ M.D, d x ≠ 0) ∧ M.Encl (divN M.c k tol F D) (fun x => f x / d x) := by
  have h1 := mul_ok hok
  obtain ⟨hne, hinv⟩ := M.invN_sound hD k tol h1.2
  exact ⟨hne, M.congr (M.mul hF hinv hok) (fun x _ => by rw [div_eq_mul_inv])⟩

/-! ## exp -/

theorem expSeries_sound {G0 : TM} {g : X → ℝ} (hG : M.Encl G0 g) (n : ℕ)
    (hok : (expSeries M.c n G0).ok = true) : M.Encl (expSeries M.c n G0) (fun x => Real.exp (g x)) := by
  have hG' := M.refresh hG
  have hokE : (expSeries M.c n G0).ok =
      ((hornerQ M.c (CAP.TaylorModel.refresh M.c G0) (expCoeffs n)).ok && G0.ok &&
        Nat.ble ((CAP.TaylorModel.refresh M.c G0).s + (CAP.TaylorModel.refresh M.c G0).e) M.c.twoS &&
        Nat.blt 0 n) := rfl
  rw [hokE, M.hS] at hok
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hok
  obtain ⟨⟨⟨hP, _⟩, hr⟩, hn⟩ := hok
  have hPE := M.hornerQ_sound hG' (expCoeffs n) hP
  set G := CAP.TaylorModel.refresh M.c G0 with hGdef
  set r := G.s + G.e with hrdef
  have hfact : 0 < fact n := by rw [fact_eq]; exact Nat.factorial_pos n
  have hD : 0 < (2 ^ M.c.S) ^ (n - 1) * fact n * n := by positivity
  have h2S : (0 : ℝ) < 2 ^ M.c.S := by positivity
  have hrem : ∀ x ∈ M.D, |Real.exp (g x) - evalQ (expCoeffs n) (g x)| ≤
      ((((r ^ n * (n + 1)) + (M.c.twoS ^ (n - 1) * fact n * n - 1)) /
        (M.c.twoS ^ (n - 1) * fact n * n) : ℕ) : ℝ) / 2 ^ M.c.S := by
    rw [M.hS]
    intro x hx
    have hx' : |g x| ≤ (r : ℝ) / 2 ^ M.c.S := M.range hG' x hx
    have hr1 : (r : ℝ) / 2 ^ M.c.S ≤ 1 := by rw [div_le_one h2S]; exact_mod_cast hr
    have hx1 : |g x| ≤ 1 := hx'.trans hr1
    have hb := Real.exp_bound hx1 hn
    rw [evalQ_expCoeffs]
    refine hb.trans ?_
    have hpow : |g x| ^ n ≤ ((r : ℝ) / 2 ^ M.c.S) ^ n := pow_le_pow_left₀ (abs_nonneg _) hx' n
    have hceil := le_ceil_div (r ^ n * (n + 1)) ((2 ^ M.c.S) ^ (n - 1) * fact n * n) hD
    have hpowS : ((2 : ℝ) ^ M.c.S) ^ n = ((2 : ℝ) ^ M.c.S) ^ (n - 1) * 2 ^ M.c.S := by
      rw [← pow_succ]; congr 1; omega
    have hnf : (0 : ℝ) < (n.factorial : ℝ) * n := by
      have := Nat.factorial_pos n
      have : (0 : ℝ) < n := by exact_mod_cast hn
      positivity
    calc |g x| ^ n * ((n.succ : ℝ) / (n.factorial * n))
        ≤ ((r : ℝ) / 2 ^ M.c.S) ^ n * ((n.succ : ℝ) / (n.factorial * n)) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = (((r ^ n * (n + 1) : ℕ) : ℝ) / (((2 ^ M.c.S) ^ (n - 1) * fact n * n : ℕ) : ℝ)) / 2 ^ M.c.S := by
          rw [fact_eq, div_pow, hpowS]
          push_cast
          field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hceil h2S.le
  have hw := M.widen _ hPE hrem
  exact M.of_fields hw rfl rfl rfl rfl

theorem sqIter_sound : ∀ (j : ℕ) {H : TM} {h : X → ℝ}, M.Encl H h → (sqIter M.c j H).ok = true →
    M.Encl (sqIter M.c j H) (fun x => h x ^ (2 ^ j))
  | 0, _, _, hH, _ => M.congr hH (fun x _ => by simp)
  | j + 1, H, h, hH, hok => by
    have hm := M.mul hH hH (sqIter_ok j _ hok)
    have ih := sqIter_sound j hm hok
    exact M.congr ih (fun x _ => by rw [← sq, ← pow_mul, ← pow_succ'])

/-- `exp F = (exp (F/2^j))^(2^j)` -/
theorem expTM_sound {F : TM} {f : X → ℝ} (hF : M.Encl F f) (n j : ℕ) (hok : (expTM M.c n j F).ok = true) :
    M.Encl (expTM M.c n j F) (fun x => Real.exp (f x)) := by
  obtain ⟨hSm, _, hjS⟩ := expTM_ok hok
  have e : (expTM M.c n j F).ok = ((sqIter M.c j (expSeries M.c n
      (CAP.TaylorModel.smul M.c false (Nat.pow 2 (Nat.sub M.c.S j)) 0 F))).ok && Nat.ble j M.c.S) := rfl
  rw [e] at hok
  simp only [Bool.and_eq_true] at hok
  have hq : (((2 ^ (M.c.S - j) : ℕ) : ℝ)) / 2 ^ M.c.S = ((2 : ℝ) ^ j)⁻¹ := by
    rw [show (2 : ℝ) ^ M.c.S = 2 ^ (M.c.S - j) * 2 ^ j by rw [← pow_add, Nat.sub_add_cancel hjS]]
    push_cast
    field_simp
  have hG0 := M.smul hF false (2 ^ (M.c.S - j)) 0 ((2 : ℝ) ^ j)⁻¹
    (by simp only [Bool.false_eq_true, if_false, hq, sub_self, abs_zero]; positivity) hSm
  have hE := M.expSeries_sound hG0 n (sqIter_ok j _ hok.1)
  have hQ := M.sqIter_sound j hE hok.1
  have hQ' : M.Encl (expTM M.c n j F) (fun x => Real.exp (((2 : ℝ) ^ j)⁻¹ * f x) ^ (2 ^ j)) :=
    M.of_fields hQ rfl rfl rfl rfl
  refine M.congr hQ' (fun x _ => ?_)
  show Real.exp (((2 : ℝ) ^ j)⁻¹ * f x) ^ (2 ^ j) = Real.exp (f x)
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  field_simp

/-! ## cos and sin -/

/-- **Soundness of the nested rule.** -/
theorem altGo_sound {α β : ℕ} {Z : TM} {z : X → ℝ} (hZ : M.Encl Z z) :
    ∀ (n off : ℕ), (altGo M.c α β Z n off).ok = true →
      M.Encl (altGo M.c α β Z n off) (fun x => horR (z x) (fun j => (serK α β (off + j) : ℝ)) n) := by
  intro n
  induction n with
  | zero =>
    intro off hok
    rw [altGo_zero] at hok ⊢
    exact M.constTM_sound false M.c.twoS 0 (1 : ℝ) M.one_exact hok
  | succ n ih =>
    intro off hok
    rw [altGo_succ] at hok ⊢
    have h1 : (CAP.TaylorModel.neg M.c (CAP.TaylorModel.smul M.c false (ratMag M.c 1 (serK α β off)) 1
        (CAP.TaylorModel.mul M.c Z (altGo M.c α β Z n (off + 1))))).ok = true := addC_ok hok
    have h2 : (CAP.TaylorModel.smul M.c false (ratMag M.c 1 (serK α β off)) 1
        (CAP.TaylorModel.mul M.c Z (altGo M.c α β Z n (off + 1)))).ok = true := h1
    have h3 := smul_ok h2
    have hH := ih (off + 1) (mul_ok h3).2
    have hm := M.mul hZ hH h3
    have hs := M.smul hm false (ratMag M.c 1 (serK α β off)) 1
      (qval (false, 1, serK α β off)) (M.ratMag_err (false, 1, serK α β off)) h2
    have ha := M.addC (M.neg hs) false M.c.twoS 0 (1 : ℝ) M.one_exact hok
    refine M.congr ha (fun x _ => ?_)
    have e : (fun j => (serK α β (off + (j + 1)) : ℝ)) = fun j => (serK α β (off + 1 + j) : ℝ) := by
      funext j
      rw [show off + (j + 1) = off + 1 + j by omega]
    show -(qval (false, 1, serK α β off) * (z x * horR (z x) (fun j => (serK α β (off + 1 + j) : ℝ)) n)) + 1
      = 1 - z x / (serK α β (off + 0) : ℝ) * horR (z x) (fun j => (serK α β (off + (j + 1)) : ℝ)) n
    have hq : qval (false, 1, serK α β off) = 1 / (serK α β off : ℝ) := by simp [qval]
    rw [e, Nat.add_zero, hq]
    ring_nf

/-- **Soundness of the series.** -/
theorem altSeries_sound {α β : ℕ} (hα : 1 ≤ α) (hβ : 1 ≤ β) {Z0 : TM} {f : X → ℝ}
    (hZ : M.Encl Z0 (fun x => f x ^ 2)) (n : ℕ) (hok : (altSeries M.c α β n Z0).ok = true) :
    M.Encl (altSeries M.c α β n Z0) (fun x => serF α β (f x)) := by
  obtain ⟨hH, _, hr⟩ := altSeries_ok hok
  have hZr := M.refresh hZ
  have hG := M.altGo_sound (α := α) (β := β) hZr n 0 hH
  set Z := CAP.TaylorModel.refresh M.c Z0 with hZdef
  set rz := Z.s + Z.e with hrz
  rw [M.hS] at hr
  have hr' : 2 * rz ≤ serK α β (n + 1) * 2 ^ M.c.S := hr
  have h2S : (0 : ℝ) < 2 ^ M.c.S := by positivity
  have hden : (0 : ℝ) < serDen α β (n + 1) := CAP.Interval.serDen_pos hα hβ (n + 1)
  have hden' : serDen α β (n + 1) ≠ 0 := hden.ne'
  have hDpos : 0 < (2 ^ M.c.S) ^ n * serDenN α β (n + 1) := by
    have h : (0 : ℝ) < (((2 ^ M.c.S) ^ n * serDenN α β (n + 1) : ℕ) : ℝ) := by
      push_cast
      rw [serDenN_eq]
      positivity
    exact_mod_cast h
  have hrem : ∀ x ∈ M.D,
      |serF α β (f x) - horR (f x ^ 2) (fun j => (serK α β (0 + j) : ℝ)) n| ≤
        (((2 * rz ^ (n + 1) + (M.c.twoS ^ n * serDenN α β (n + 1) - 1))
          / (M.c.twoS ^ n * serDenN α β (n + 1)) : ℕ) : ℝ) / 2 ^ M.c.S := by
    rw [M.hS]
    intro x hx
    have hx0 : (0 : ℝ) ≤ f x ^ 2 := sq_nonneg _
    have hxb : f x ^ 2 ≤ (rz : ℝ) / 2 ^ M.c.S := by
      have h := M.range hZr x hx
      rw [abs_of_nonneg hx0] at h
      exact h
    have hk : 2 * f x ^ 2 ≤ (serK α β (n + 1) : ℝ) := by
      have h1 : ((2 * rz : ℕ) : ℝ) ≤ ((serK α β (n + 1) * 2 ^ M.c.S : ℕ) : ℝ) := by exact_mod_cast hr'
      push_cast at h1
      have h2 : 2 * ((rz : ℝ) / 2 ^ M.c.S) ≤ serK α β (n + 1) := by
        rw [← mul_div_assoc, div_le_iff₀ h2S]
        exact h1
      linarith
    have htail := CAP.Interval.ser_tail hα hβ hk
    have e0 : (fun j => (serK α β (0 + j) : ℝ)) = fun j => (serK α β j : ℝ) := by
      funext j
      rw [Nat.zero_add]
    rw [e0, CAP.Interval.ser_partial_eq]
    refine htail.trans ?_
    have hpow : f x ^ (2 * (n + 1)) ≤ ((rz : ℝ) / 2 ^ M.c.S) ^ (n + 1) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ hx0 hxb (n + 1)
    have hceil := le_ceil_div (2 * rz ^ (n + 1)) ((2 ^ M.c.S) ^ n * serDenN α β (n + 1)) hDpos
    calc 2 * (f x ^ (2 * (n + 1)) / serDen α β (n + 1))
        ≤ 2 * (((rz : ℝ) / 2 ^ M.c.S) ^ (n + 1) / serDen α β (n + 1)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow hden.le) (by norm_num)
      _ = (((2 * rz ^ (n + 1) : ℕ) : ℝ) / (((2 ^ M.c.S) ^ n * serDenN α β (n + 1) : ℕ) : ℝ)) / 2 ^ M.c.S := by
          push_cast
          rw [serDenN_eq, div_pow, pow_succ]
          field_simp
          ring
      _ ≤ _ := div_le_div_of_nonneg_right hceil h2S.le
  have hw := M.widen _ hG hrem
  exact M.of_fields hw rfl rfl rfl rfl

/-- **Soundness of the cosine.** -/
theorem cosTM_sound {G : TM} {g : X → ℝ} (hG : M.Encl G g) (n : ℕ) (hok : (cosTM M.c n G).ok = true) :
    M.Encl (cosTM M.c n G) (fun x => Real.cos (g x)) := by
  have hok' : (altSeries M.c 1 2 n (CAP.TaylorModel.mul M.c G G)).ok = true := hok
  have hZ := M.congr (M.mul hG hG (altSeries_ok hok').2.1) (g := fun x => g x ^ 2) (fun x _ => by ring)
  have h := M.altSeries_sound (by norm_num) (by norm_num) hZ n hok'
  exact M.congr h (fun x _ => (CAP.Interval.cos_eq_ser (g x)).symm)

/-- **Soundness of the sine.** -/
theorem sinTM_sound {G : TM} {g : X → ℝ} (hG : M.Encl G g) (n : ℕ) (hok : (sinTM M.c n G).ok = true) :
    M.Encl (sinTM M.c n G) (fun x => Real.sin (g x)) := by
  have hok' : (CAP.TaylorModel.mul M.c G (altSeries M.c 2 3 n (CAP.TaylorModel.mul M.c G G))).ok = true := hok
  have hA := (mul_ok hok').2
  have hZ := M.congr (M.mul hG hG (altSeries_ok hA).2.1) (g := fun x => g x ^ 2) (fun x _ => by ring)
  have h := M.altSeries_sound (by norm_num) (by norm_num) hZ n hA
  have hm := M.mul hG h hok'
  refine M.congr hm (fun x _ => ?_)
  show g x * serF 2 3 (g x) = Real.sin (g x)
  rw [← CAP.Interval.sinc_eq_ser, mul_sinc]

/-! ## Expressions -/

/-- **Soundness of the power.** The model of the base counts only if the exponent is positive. -/
theorem powT_sound {A : TM} {f : X → ℝ} (hA : A.ok = true → M.Encl A f) :
    ∀ n : ℕ, (powT M.c A n).ok = true → M.Encl (powT M.c A n) (fun x => f x ^ n) := by
  intro n
  cases n with
  | zero =>
    intro hok
    rw [powT_zero] at hok ⊢
    exact M.congr (M.constTM_sound false M.c.twoS 0 (1 : ℝ) M.one_exact hok) (fun x _ => (pow_zero _).symm)
  | succ n =>
    induction n with
    | zero =>
      intro hok
      rw [powT_one] at hok ⊢
      exact M.congr (hA hok) (fun x _ => (pow_one _).symm)
    | succ n ih =>
      intro hok
      rw [powT_succ_succ] at hok ⊢
      have h1 := mul_ok hok
      exact M.congr (M.mul (ih h1.1) (hA h1.2) hok) (fun x _ => (pow_succ (f x) (n + 1)).symm)

/-- **Soundness of the model of an expression**, for models of the variables that enclose functions `ρ i`. -/
theorem exTM_sound {p : TPar} (hπ : |Real.pi - (p.piM : ℝ) / 2 ^ M.c.S| ≤ (p.piD : ℝ) / 2 ^ M.c.S)
    {env : List TM} {ρ : ℕ → X → ℝ} (henv : ∀ i, (nthT env i).ok = true → M.Encl (nthT env i) (ρ i)) :
    ∀ t : Ex, (t.tm M.c p env).ok = true → M.Encl (t.tm M.c p env) (fun x => t.eval (fun j => ρ j x)) := by
  intro t
  induction t with
  | var i => exact henv i
  | nat n =>
    intro hok
    exact M.constTM_sound false (Nat.mul n M.c.twoS) 0 (n : ℝ) (M.const_exact n) hok
  | rat a d =>
    intro hok
    have h := M.constTM_sound false (ratMag M.c a d) 1 (qval (false, a, d)) (M.ratMag_err (false, a, d)) hok
    refine M.congr h (fun x _ => ?_)
    show qval (false, a, d) = (a : ℝ) / d
    simp [qval]
  | pi =>
    intro hok
    refine M.constTM_sound false p.piM p.piD Real.pi ?_ hok
    rw [if_neg Bool.false_ne_true]
    exact hπ
  | fact n =>
    intro hok
    have h := M.constTM_sound false (Nat.mul (factN n) M.c.twoS) 0 ((factN n : ℕ) : ℝ)
      (M.const_exact (factN n)) hok
    refine M.congr h (fun x _ => ?_)
    show ((factN n : ℕ) : ℝ) = (n.factorial : ℝ)
    rw [CAP.Interval.factN_eq]
  | add a b iha ihb =>
    intro hok
    have h1 : (CAP.TaylorModel.add M.c (a.tm M.c p env) (b.tm M.c p env)).ok = true := hok
    have h2 := add_ok h1
    exact M.refresh (M.add (iha h2.1) (ihb h2.2) h1)
  | sub a b iha ihb =>
    intro hok
    have h1 : (CAP.TaylorModel.add M.c (a.tm M.c p env) (CAP.TaylorModel.neg M.c (b.tm M.c p env))).ok = true :=
      hok
    have h2 := add_ok h1
    have hb : (b.tm M.c p env).ok = true := h2.2
    exact M.congr (M.refresh (M.add (iha h2.1) (M.neg (ihb hb)) h1)) (fun x _ => (sub_eq_add_neg _ _).symm)
  | mul a b iha ihb =>
    intro hok
    have h1 : (CAP.TaylorModel.mul M.c (a.tm M.c p env) (b.tm M.c p env)).ok = true := hok
    have h2 := mul_ok h1
    exact M.refresh (M.mul (iha h2.1) (ihb h2.2) h1)
  | div a b iha ihb =>
    intro hok
    have h1 : (divN M.c p.kN p.tol (a.tm M.c p env) (b.tm M.c p env)).ok = true := hok
    have h2 := divN_ok h1
    exact M.refresh (M.divN_sound (iha h2.1) (ihb h2.2) p.kN p.tol h1).2
  | pow a n ih =>
    intro hok
    have h1 : (powT M.c (a.tm M.c p env) n).ok = true := hok
    exact M.refresh (M.powT_sound ih n h1)
  | sqrt a t ih =>
    intro hok
    exact absurd hok Bool.false_ne_true
  | cos a ih =>
    intro hok
    have h1 : (cosTM M.c p.nT (a.tm M.c p env)).ok = true := hok
    exact M.refresh (M.cosTM_sound (ih (cosTM_ok h1)) p.nT h1)
  | sin a ih =>
    intro hok
    have h1 : (sinTM M.c p.nT (a.tm M.c p env)).ok = true := hok
    exact M.refresh (M.sinTM_sound (ih (sinTM_ok h1)) p.nT h1)
  | max a b iha ihb =>
    intro hok
    exact absurd hok Bool.false_ne_true
  | e =>
    intro hok
    exact absurd hok Bool.false_ne_true
  | log a n ih =>
    intro hok
    exact absurd hok Bool.false_ne_true
  | asin a w r ih =>
    intro hok
    exact absurd hok Bool.false_ne_true
  | expn a ih =>
    intro hok
    have h1 : (expTM M.c p.nE p.jE (CAP.TaylorModel.neg M.c (a.tm M.c p env))).ok = true := hok
    have ha : (a.tm M.c p env).ok = true := (expTM_ok h1).2.1
    exact M.refresh (M.expTM_sound (M.neg (ih ha)) p.nE p.jE h1)

/-- **Soundness of the models of a list of expressions**: the model of the entry `i` encloses the value
`progVal` of the list at the values of the variables. -/
theorem tmProg_sound {p : TPar} (hπ : |Real.pi - (p.piM : ℝ) / 2 ^ M.c.S| ≤ (p.piD : ℝ) / 2 ^ M.c.S) :
    ∀ (l : List Ex) (env : List TM) (ρ : ℕ → X → ℝ),
      (∀ i, (nthT env i).ok = true → M.Encl (nthT env i) (ρ i)) →
      ∀ i, (nthT (tmProg M.c p l env) i).ok = true →
        M.Encl (nthT (tmProg M.c p l env) i) (fun x => progVal l env.length (fun j => ρ j x) i) := by
  intro l
  induction l with
  | nil => intro env ρ h i; exact h i
  | cons t l ih =>
    intro env ρ h i
    rw [tmProg_cons]
    have key := ih (snocT env (t.tm M.c p env))
      (fun i x => if i = env.length then t.eval (fun j => ρ j x) else ρ i x) ?_ i
    · rw [length_snocT] at key
      exact key
    · intro j
      rw [nthT_snocT]
      by_cases h1 : j < env.length
      · rw [if_pos h1]
        intro hj
        exact M.congr (h j hj) (fun x _ => (if_neg (Nat.ne_of_lt h1)).symm)
      · rw [if_neg h1]
        by_cases h2 : j = env.length
        · rw [if_pos h2]
          intro hj
          exact M.congr (M.exTM_sound hπ h t hj) (fun x _ => (if_pos h2).symm)
        · rw [if_neg h2]
          intro hbad
          exact absurd hbad Bool.false_ne_true

end Sem

end CAP.TaylorModel
