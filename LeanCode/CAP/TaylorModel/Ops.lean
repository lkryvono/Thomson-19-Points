module

public import CAP.TaylorModel.Pos

/-!
# Strict operations on Taylor models and lists of models (kernel code, `Init` only)

`rmul`, `radd`, `rsub` evaluate the result of an operation and reset its bounds to the exact magnitudes. The functions
on lists of models (`mapTM`, `mapTMM`, `zipTM`, `vecH`) pass their result to a continuation with all fields evaluated, so
that a model is computed once and used as a numeral.

* `hornR`, `hornE`: a polynomial with integer coefficients in the units `2^-(S + sh)` and `2^-S` at a model.
* `slotT`, `emb`: a model in one variable as a model in several variables. The objects of one variable are computed with
  a high order, and the terms above the order of the target go into the error.
* `vecH`: Horner's rule for a list of polynomials whose coefficients are models.
* `clen`: Clenshaw's rule for `Σ_k cos (k d) S_k` at the model of `cos d`.

The functions are bit-exact with `certgen/pole.py`. Soundness: `CAP/TaylorModel/OpsSound.lean`.
-/

@[expose] public section

namespace CAP.TaylorModel

/-! ## Operations with exact magnitudes -/

noncomputable def rf (c : Ctx) (A : TM) : TM := withTM A (fun A => refresh c A)
noncomputable def rmul (c : Ctx) (A B : TM) : TM := rf c (mul c A B)
noncomputable def radd (c : Ctx) (A B : TM) : TM := rf c (add c A B)
noncomputable def rsub (c : Ctx) (A B : TM) : TM := rf c (add c A (neg c B))
/-- `1 + A` -/
noncomputable def oneP (c : Ctx) (A : TM) : TM := rf c (addC c false c.twoS 0 A)
/-- `1 - A` -/
noncomputable def oneM (c : Ctx) (A : TM) : TM := rf c (addC c false c.twoS 0 (neg c A))
/-- `1 / A` -/
noncomputable def rinv (c : Ctx) (A : TM) : TM := rf c (invN c 8 0 A)

/-- The sign of an integer, `true` for the negative ones. -/
noncomputable def sgn (z : Int) : Bool := Int.rec (motive := fun _ => Bool) (fun _ => false) (fun _ => true) z

/-- Add the number `z 2^-S`. -/
noncomputable def addZ (c : Ctx) (z : Int) (A : TM) : TM := addC c (sgn z) (Int.natAbs z) 0 A
/-- The constant `z / d`. -/
noncomputable def cstQ (c : Ctx) (z : Int) (d : Nat) : TM := constTM c (sgn z) (ratMag c (Int.natAbs z) d) 1
/-- The multiple `(z / d) A`. -/
noncomputable def ratQ (c : Ctx) (z : Int) (d : Nat) (A : TM) : TM := rf c (smul c (sgn z) (ratMag c (Int.natAbs z) d) 1 A)
/-- The multiple `n A`. -/
noncomputable def natM (c : Ctx) (n : Nat) (A : TM) : TM := rf c (smul c false (Nat.mul n c.twoS) 0 A)

/-! ## Polynomials -/

/-- Horner's rule for coefficients in the units `2^-(S + sh)`, rounded towards `0`. -/
noncomputable def hornR (c : Ctx) (sh : Nat) (G : TM) : List Int → TM :=
  List.rec (motive := fun _ => TM) zeroTM (fun a _ ih => withTM ih (fun r =>
    rf c (addC c (sgn a) (Nat.shiftRight (Int.natAbs a) sh) 1 (mul c r G))))

/-- Horner's rule for coefficients in the units `2^-S`. -/
noncomputable def hornE (c : Ctx) (G : TM) : List Int → TM :=
  List.rec (motive := fun _ => TM) zeroTM (fun a _ ih => withTM ih (fun r => rf c (addZ c a (mul c r G))))

/-! ## From one variable to several -/

/-- The model of `z 2^-S` times the monomial of the slot `k`. -/
noncomputable def slotT (c : Ctx) (k : Nat) (z : Int) : TM :=
  Int.rec (motive := fun _ => TM)
    (fun n => ⟨Nat.shiftLeft n (Nat.mul c.W k), Nat.shiftLeft n (Nat.mul c.W k), n, 0, Nat.blt n c.twoB⟩)
    (fun n => ⟨Nat.sub c.twoK (Nat.shiftLeft (Nat.succ n) (Nat.mul c.W k)), Nat.shiftLeft (Nat.succ n) (Nat.mul c.W k),
      Nat.succ n, 0, Nat.blt (Nat.succ n) c.twoB⟩) z

/-- The coefficients up to the order `n` of a model in one variable with the biased digits `X`, as a model with this
variable in the slot `sl`. -/
noncomputable def embGo (c1 c : Ctx) (sl X : Nat) : Nat → TM :=
  Nat.rec (motive := fun _ => TM) (slotT c 0 (coefZ c1 X 0))
    (fun i ih => withTM ih (fun A => add c A (slotT c (Nat.mul sl (Nat.succ i)) (coefZ c1 X (Nat.succ i)))))

/-- A model `T` of the context `c1` of one variable, as a model of the context `c` with the variable in the slot `sl`. -/
noncomputable def emb (c1 c : Ctx) (sl n : Nat) (T : TM) : TM :=
  withNat (digits c1 T) (fun X => withTM (embGo c1 c sl X n) (fun A =>
    ⟨A.v, A.a, A.s, Nat.add T.e (Nat.sub T.s A.s), A.ok && T.ok⟩))

/-! ## Lists of models -/

/-- `k (l.map f)` with evaluated models. -/
noncomputable def mapTM {α R : Type} (f : α → TM) (l : List α) (k : List TM → R) : R :=
  List.rec (motive := fun _ => (List TM → R) → R) (fun k => k [])
    (fun a _ ih k => withTM (f a) (fun T => ih (fun ts => k (T :: ts)))) l k

/-- `k (l.map (·.map f))` with evaluated models. -/
noncomputable def mapTMM {α R : Type} (f : α → TM) (l : List (List α)) (k : List (List TM) → R) : R :=
  List.rec (motive := fun _ => (List (List TM) → R) → R) (fun k => k [])
    (fun a _ ih k => mapTM f a (fun T => ih (fun ts => k (T :: ts)))) l k

/-- One step of `vecH`: `a + r t` for the entries `a` of the first list and `r` of the second one, and `a` where the
second list has ended. -/
noncomputable def stepH {R : Type} (c : Ctx) (t : TM) (l : List TM) (r : List TM) (k : List TM → R) : R :=
  List.rec (motive := fun _ => List TM → (List TM → R) → R) (fun _ k => k [])
    (fun a _ ih r k => List.rec (motive := fun _ => R) (ih [] (fun ts => k (a :: ts)))
      (fun r rs _ => withTM (rf c (add c a (mul c r t))) (fun T => ih rs (fun ts => k (T :: ts)))) r) l r k

/-- Horner's rule in `t` for the lists `L_0, L_1, …` of coefficients: `k [Σ_j L_j[0] t^j, Σ_j L_j[1] t^j, …]`. -/
noncomputable def vecH {R : Type} (c : Ctx) (t : TM) (L : List (List TM)) (k : List TM → R) : R :=
  List.rec (motive := fun _ => (List TM → R) → R) (fun k => k [])
    (fun l _ ih k => ih (fun r => stepH c t l r k)) L k

/-- Clenshaw's rule for `Σ_k cos ((k + 1) d) S_k` at the model `X` of `cos d`: the pair of the last two terms. -/
noncomputable def clenGo {R : Type} (c : Ctx) (X : TM) (S : List TM) (k : TM → TM → R) : R :=
  List.rec (motive := fun _ => (TM → TM → R) → R) (fun k => k zeroTM zeroTM)
    (fun s _ ih k => ih (fun b b1 => withTM (mul c X b) (fun p =>
      withTM (rf c (add c (add c s (add c p p)) (neg c b1))) (fun b2 => k b2 b)))) S k

/-- `Σ_k cos (k d) S_k`. -/
noncomputable def clen (c : Ctx) (X : TM) (S : List TM) : TM :=
  List.rec (motive := fun _ => TM) zeroTM
    (fun s S _ => clenGo c X S (fun b b1 => rf c (add c (add c s (mul c X b)) (neg c b1)))) S

end CAP.TaylorModel
