module

public import CAP.TaylorModel.Prog

/-!
# E10, E19: Taylor models in two variables (kernel code, `Init` only)

**The models.** A model in two variables represents a function `f` on `[-1, 1]²` by integer coefficients
`c_ij` (`i ≤ Nx`, `j ≤ Ny`) and an error `e`:  `|f (s, t) - Σ c_ij 2^-S sⁱ tʲ| ≤ e 2^-S`.
The coefficient of `sⁱ tʲ` lies in the slot `i + (2 Nx + 1) j` of the packed numbers. The slot of a product of two
monomials is the sum of their slots, and two kept monomials never meet in a slot, because `i + i' ≤ 2 Nx`. So the
product of the packed numbers is the product of the polynomials, as for one variable.

**The same code.** The operations of `Core.lean`, `Core2.lean`, `Trig.lean` and `Prog.lean` read the kept slots
from the masks of the context only. `mkCtxP` builds a context from the pattern of the kept slots, and `mkCtx2`
is the context of the pattern `i ≤ Nx`, `j ≤ Ny`. With it `mul`, `refresh`, `expTM`, `cosTM`, `divN`, `Ex.tm`, …
are operations on models in two variables. No operation is written a second time, and a product is still one
product of natural numbers, now of `(2 Nx + 1) (2 Ny + 1)` slots.

**Strict evaluation.** `withTM` evaluates the fields of a model before an operation uses it. Equal computations
are then equal terms, which the kernel computes once: rectangles with the same interval of the first variable
share the models of all expressions in the first variable alone (`Ex.tmS`, `tmProgS`, `leaf2S`, `intMeshS`).
These functions are equal to `Ex.tm`, `tmProg`, `leaf2` and `intMesh` (`MeshSound.lean`).

**The integral.** `varTM` is the model of a variable on an interval. The integral of the polynomial of a model
over `[-1, 1]²` is one product more: the two parts of the coefficients by their signs (as in `pabs`) are multiplied
by the packed weights in reversed order, and the slot of the last kept monomial of the product is the sum of the
coefficients times their weights (`integ2`). `intMesh` runs through a tree of rectangles (`Mesh`): a leaf is a
rectangle with one model, and an inner node splits the first or the second variable at a position.

The functions are bit-exact with `certgen/taylor.py`, which was written first.
Soundness: `CAP/TaylorModel/TwoSound.lean`.
-/

@[expose] public section

namespace CAP.TaylorModel

open CAP.Interval (Ex factN)

/-! ## Contexts of a pattern of kept slots -/

/-- The context of a pattern: `n2` slots of `W` bits, of which the `m` slots of `pat` are kept; `pat` is the sum
of `2^(W k)` over the kept slots `k`, and `N` is the last kept slot. -/
def mkCtxP (S B W n2 m N pat : Nat) : Ctx :=
  let K := Nat.mul W n2
  { N := N, S := S, B := B, W := W, m := m, K := K,
    wm := Nat.mul W (Nat.add N 1),
    maskK := Nat.sub (Nat.pow 2 K) 1,
    modW := Nat.sub (Nat.pow 2 W) 1,
    maskWm := Nat.mul (Nat.sub (Nat.pow 2 W) 1) pat,
    maskW := Nat.sub (Nat.pow 2 W) 1,
    biasP := Nat.mul (Nat.pow 2 (Nat.sub W 1)) (ones W n2),
    hb := Nat.mul (Nat.pow 2 (Nat.sub W 1)) pat,
    rmask := Nat.mul (Nat.sub (Nat.pow 2 W) (Nat.pow 2 S)) pat,
    ceilAdd := Nat.mul (Nat.sub (Nat.pow 2 S) 1) pat,
    unb := Nat.sub (Nat.pow 2 K) (Nat.mul (Nat.pow 2 (Nat.sub (Nat.sub W 1) S)) pat),
    hiPat := Nat.mul (Nat.sub (Nat.pow 2 W) (Nat.pow 2 B)) pat,
    twoK := Nat.pow 2 K, twoB := Nat.pow 2 B, twoS := Nat.pow 2 S,
    hW := Nat.pow 2 (Nat.sub W 1) }

/-- The pattern of two variables: the slots `i + (2 Nx + 1) j` with `i ≤ Nx` and `j ≤ Ny`. -/
def pat2 (W Nx Ny : Nat) : Nat :=
  Nat.mul (ones W (Nat.add Nx 1)) (ones (Nat.mul W (Nat.add (Nat.mul 2 Nx) 1)) (Nat.add Ny 1))

/-- The context of the models in two variables of the orders `Nx` and `Ny`. -/
def mkCtx2 (Nx Ny S B W : Nat) : Ctx :=
  mkCtxP S B W (Nat.mul (Nat.add (Nat.mul 2 Nx) 1) (Nat.add (Nat.mul 2 Ny) 1))
    (Nat.mul (Nat.add Nx 1) (Nat.add Ny 1)) (Nat.add Nx (Nat.mul (Nat.add (Nat.mul 2 Nx) 1) Ny)) (pat2 W Nx Ny)

/-! ## A variable on an interval -/

/-- The model of `u ↦ (lo + hi) / (2 den) + (hi - lo) / (2 den) u` for the variable `u` of the slot `sl`. The
midpoint and the radius are rounded down to the grid `2^-S`, which gives an error of at most two units. Both
coefficients are nonnegative, so the packed coefficients are their own bounds. -/
noncomputable def varTM (c : Ctx) (sl den lo hi : Nat) : TM :=
  (fun (M R : Nat) =>
    (fun (a : Nat) => (⟨a, a, Nat.add M R, 2, Nat.blt (Nat.add M R) c.twoB⟩ : TM))
      (Nat.add M (Nat.shiftLeft R (Nat.mul c.W sl))))
    (ratMag c (Nat.add lo hi) (Nat.mul 2 den)) (ratMag c (Nat.sub hi lo) (Nat.mul 2 den))

/-! ## The integral of a model over `[-1, 1]²` -/

/-- The weights of the integral in reversed order: `intW L (n - i)` in the slot `st i`, for `i ≤ n`. -/
noncomputable def wrev (W L st : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) (intW L 0)
    (fun k ih => Nat.add (intW L (Nat.succ k)) (Nat.shiftLeft ih (Nat.mul W st)))

/-- `k + 1` divides `L` for every even `k ≤ n`. -/
noncomputable def wOk (L : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Bool) (Nat.beq (intW L 0) L)
    (fun k ih => ih && (Nat.beq (Nat.mod (Nat.succ k) 2) 1 ||
      Nat.beq (Nat.mul (intW L (Nat.succ k)) (Nat.succ (Nat.succ k))) L))

/-- `(P, Q)`: the integral of the polynomial of `T` over `[-1, 1]²` is `4 (P - Q) / (L² 2^S)`. `Rw` is the
product of the reversed weights of the two variables and `sh` the position of the last kept slot. `P` belongs
to the coefficients that are not negative and `Q` to the negative ones; the two packed parts are those of `pabs`. -/
noncomputable def integ2 (c : Ctx) (Rw sh : Nat) (T : TM) : Nat × Nat :=
  (fun (X : Nat) =>
    (fun (h : Nat) =>
      (fun (pm : Nat) =>
        (Nat.land (Nat.shiftRight (Nat.mul (Nat.sub (Nat.land X pm) h) Rw) sh) c.maskW,
          Nat.land (Nat.shiftRight
            (Nat.mul (Nat.sub (Nat.sub c.hb h) (Nat.land X (Nat.sub c.maskWm pm))) Rw) sh) c.maskW))
        (Nat.mul (Nat.shiftRight h (Nat.sub c.W 1)) c.maskW))
      (Nat.land X c.hb))
    (Nat.land (Nat.add T.v c.hb) c.maskK)

/-! ## The integral over a tree of rectangles -/

/-- A division of a rectangle: one rectangle, or a split of the first or of the second variable at a position,
with a division of each part. -/
inductive Mesh where
  | leaf : Mesh
  | splitX : Nat → Mesh → Mesh → Mesh
  | splitY : Nat → Mesh → Mesh → Mesh

/-- One rectangle `[x0 / denx, x1 / denx] × [y0 / deny, y1 / deny]`: `(ok, P, Q, R)` with
`|I · denx · deny · L² · 2^S - (P - Q)| ≤ R` for the integral `I` of the function of the last expression of `prog`
(variable `0`: the first variable, variable `1`: the second one). -/
noncomputable def leaf2 (c : Ctx) (p : TPar) (L nx ny denx deny : Nat) (prog : List Ex) (x0 x1 y0 y1 : Nat) :
    Bool × Nat × Nat × Nat :=
  (fun (sy : Nat) =>
    (fun (T : TM) =>
      (fun (I : Nat × Nat) (w : Nat) =>
        (Nat.blt x0 x1 && Nat.blt y0 y1 && T.ok, Nat.mul w I.1, Nat.mul w I.2,
          Nat.mul (Nat.mul w T.e) (Nat.mul L L)))
        (integ2 c (Nat.mul (wrev c.W L 1 nx) (wrev c.W L sy ny)) (Nat.mul c.W (Nat.add nx (Nat.mul sy ny))) T)
        (Nat.mul (Nat.sub x1 x0) (Nat.sub y1 y0)))
      (lastT (tmProg c p prog [varTM c 1 denx x0 x1, varTM c sy deny y0 y1])))
    (Nat.add (Nat.mul 2 nx) 1)

/-! ## Strict evaluation

The kernel substitutes the terms of the arguments of a function, not their values. The model of an expression
is therefore a term that contains the models of all variables, also of those on which it does not depend, and
the kernel cannot see that two rectangles with the same interval of the first variable ask for the same model
of `sin x`. A recursor evaluates its major premise. `withNat` uses this: the function `k` receives a numeral.
With `withTM` an operation receives models whose fields are numerals, so that equal computations are equal
terms, and the kernel computes each of them once for a theorem. -/

/-- `k n`, with `n` evaluated first. -/
noncomputable def withNat {R : Type} (n : Nat) (k : Nat → R) : R :=
  Nat.rec (motive := fun _ => R) (k 0) (fun m _ => k (Nat.succ m)) n

/-- `k T`, with the fields of the model `T` evaluated first. -/
noncomputable def withTM {R : Type} (T : TM) (k : TM → R) : R :=
  withNat T.v (fun v => withNat T.a (fun a => withNat T.s (fun s => withNat T.e (fun e =>
    Bool.rec (motive := fun _ => R) (k ⟨v, a, s, e, false⟩) (k ⟨v, a, s, e, true⟩) T.ok))))

/-- `Ex.tm` with strict operands: every operation receives models whose fields are numerals. -/
noncomputable def _root_.CAP.Interval.Ex.tmS (c : Ctx) (p : TPar) (env : List TM) : Ex → TM :=
  Ex.rec (motive := fun _ => TM)
    (fun i => nthT env i)
    (fun n => constTM c false (Nat.mul n c.twoS) 0)
    (fun a d => constTM c false (ratMag c a d) 1)
    (constTM c false p.piM p.piD)
    (fun n => constTM c false (Nat.mul (factN n) c.twoS) 0)
    (fun _ _ x y => withTM x (fun x => withTM y (fun y => refresh c (add c x y))))
    (fun _ _ x y => withTM x (fun x => withTM y (fun y => refresh c (add c x (neg c y)))))
    (fun _ _ x y => withTM x (fun x => withTM y (fun y => refresh c (mul c x y))))
    (fun _ _ x y => withTM x (fun x => withTM y (fun y => refresh c (divN c p.kN p.tol x y))))
    (fun _ n x => withTM x (fun x => refresh c (powT c x n)))
    (fun _ _ _ => badTM)
    (fun _ x => withTM x (fun x => refresh c (cosTM c p.nT x)))
    (fun _ x => withTM x (fun x => refresh c (sinTM c p.nT x)))
    (fun _ _ _ _ => badTM)
    badTM
    (fun _ _ _ => badTM)
    (fun _ _ _ _ => badTM)
    (fun _ x => withTM x (fun x => refresh c (expTM c p.nE p.jE (neg c x))))

/-- `tmProg` with strict evaluation: the model of every expression is evaluated before the next one. -/
noncomputable def tmProgS (c : Ctx) (p : TPar) : List Ex → List TM → List TM :=
  List.rec (motive := fun _ => List TM → List TM) (fun env => env)
    (fun t _ ih env => withTM (Ex.tmS c p env t) (fun T => ih (snocT env T)))

/-- `leaf2` with strict evaluation. -/
noncomputable def leaf2S (c : Ctx) (p : TPar) (L nx ny denx deny : Nat) (prog : List Ex) (x0 x1 y0 y1 : Nat) :
    Bool × Nat × Nat × Nat :=
  (fun (sy : Nat) =>
    (fun (T : TM) =>
      (fun (I : Nat × Nat) (w : Nat) =>
        (Nat.blt x0 x1 && Nat.blt y0 y1 && T.ok, Nat.mul w I.1, Nat.mul w I.2,
          Nat.mul (Nat.mul w T.e) (Nat.mul L L)))
        (integ2 c (Nat.mul (wrev c.W L 1 nx) (wrev c.W L sy ny)) (Nat.mul c.W (Nat.add nx (Nat.mul sy ny))) T)
        (Nat.mul (Nat.sub x1 x0) (Nat.sub y1 y0)))
      (lastT (tmProgS c p prog [varTM c 1 denx x0 x1, varTM c sy deny y0 y1])))
    (Nat.add (Nat.mul 2 nx) 1)

/-- The sum of two results. -/
def join4 (a b : Bool × Nat × Nat × Nat) : Bool × Nat × Nat × Nat :=
  (a.1 && b.1, Nat.add a.2.1 b.2.1, Nat.add a.2.2.1 b.2.2.1, Nat.add a.2.2.2 b.2.2.2)

/-- The integral of the last expression of `prog` over the rectangle `[x0 / denx, x1 / denx] × [y0 / deny, y1 / deny]`
that the tree divides: `(ok, P, Q, R)` as in `leaf2`. -/
noncomputable def intMesh (c : Ctx) (p : TPar) (L nx ny denx deny : Nat) (prog : List Ex) :
    Mesh → Nat → Nat → Nat → Nat → Bool × Nat × Nat × Nat :=
  Mesh.rec (motive := fun _ => Nat → Nat → Nat → Nat → Bool × Nat × Nat × Nat)
    (fun x0 x1 y0 y1 => leaf2 c p L nx ny denx deny prog x0 x1 y0 y1)
    (fun xm _ _ ihl ihr x0 x1 y0 y1 => join4 (ihl x0 xm y0 y1) (ihr xm x1 y0 y1))
    (fun ym _ _ ihl ihr x0 x1 y0 y1 => join4 (ihl x0 x1 y0 ym) (ihr x0 x1 ym y1))

/-- `intMesh` with strict evaluation: the test that the kernel runs. Rectangles with the same interval of a
variable share the models of the expressions in this variable alone. -/
noncomputable def intMeshS (c : Ctx) (p : TPar) (L nx ny denx deny : Nat) (prog : List Ex) :
    Mesh → Nat → Nat → Nat → Nat → Bool × Nat × Nat × Nat :=
  Mesh.rec (motive := fun _ => Nat → Nat → Nat → Nat → Bool × Nat × Nat × Nat)
    (fun x0 x1 y0 y1 => leaf2S c p L nx ny denx deny prog x0 x1 y0 y1)
    (fun xm _ _ ihl ihr x0 x1 y0 y1 => join4 (ihl x0 xm y0 y1) (ihr xm x1 y0 y1))
    (fun ym _ _ ihl ihr x0 x1 y0 y1 => join4 (ihl x0 x1 y0 ym) (ihr x0 x1 ym y1))

end CAP.TaylorModel
