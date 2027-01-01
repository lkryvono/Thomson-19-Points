module

public import CAP.TaylorModel.Two

/-!
# Positivity of a function of three variables on a box (kernel code, `Init` only)

**The models.** `mkCtx3` is the context of the models in three variables: the coefficient of `sⁱ tʲ uˡ` lies in the
slot `i + (2 Nx + 1) j + (2 Nx + 1) (2 Ny + 1) l`. All operations of `Core.lean` and `Core2.lean` work with it.

**The test.** `pos3` proves that a function with a given model is positive on `[-1, 1]³`. It reads the coefficients of
the polynomial up to the second order. The other coefficients and the error of the model are bounded by the sum of
their absolute values, `rest`. For numbers `mᵢ ≥ 2 cᵢᵢ` and `|xᵢ| ≤ 1`

  `2 f ≥ 2 c₀ - 2 rest - Σ (mᵢ - 2 cᵢᵢ) + 2 Σ bᵢ xᵢ + Σ mᵢ xᵢ² + 2 Σ_{i<j} cᵢⱼ xᵢ xⱼ`,

and the right side is a quadratic form in `(1, x₁, x₂, x₃)`. The test eliminates the variables one by one with integers
(`pd4`, `pd3`, `pd2`). The bound sees the minimum of a function inside the box, so that a function with a small minimum
needs a box whose size is given by its terms of the third order, and not by its gradient.

The functions are bit-exact with `certgen/taylor.py`. Soundness: `CAP/TaylorModel/PosSound.lean`.
-/

@[expose] public section

namespace CAP.TaylorModel

/-! ## The context -/

/-- The pattern with one more variable of the order `Nz`, for a pattern `pat` of `n` slots. -/
def patX (W n pat Nz : Nat) : Nat := Nat.mul pat (ones (Nat.mul W n) (Nat.add Nz 1))

/-- The context of the models in three variables of the orders `Nx`, `Ny`, `Nz`. -/
def mkCtx3 (Nx Ny Nz S B W : Nat) : Ctx :=
  mkCtxP S B W (Nat.mul (Nat.mul (Nat.add (Nat.mul 2 Nx) 1) (Nat.add (Nat.mul 2 Ny) 1)) (Nat.add (Nat.mul 2 Nz) 1))
    (Nat.mul (Nat.mul (Nat.add Nx 1) (Nat.add Ny 1)) (Nat.add Nz 1))
    (Nat.add (Nat.add Nx (Nat.mul (Nat.add (Nat.mul 2 Nx) 1) Ny))
      (Nat.mul (Nat.mul (Nat.add (Nat.mul 2 Nx) 1) (Nat.add (Nat.mul 2 Ny) 1)) Nz))
    (patX W (Nat.mul (Nat.add (Nat.mul 2 Nx) 1) (Nat.add (Nat.mul 2 Ny) 1)) (pat2 W Nx Ny) Nz)

/-! ## Integers -/

/-- `k z`, with the natural number inside `z` evaluated first. -/
noncomputable def withZ {R : Type} (z : Int) (k : Int → R) : R :=
  Int.rec (motive := fun _ => R) (fun n => withNat n (fun n => k (Int.ofNat n)))
    (fun n => withNat n (fun n => k (Int.negSucc n))) z

/-- `0 < z`. -/
noncomputable def posZ (z : Int) : Bool := Int.rec (motive := fun _ => Bool) (fun n => Nat.blt 0 n) (fun _ => false) z

/-- The signed coefficient of the slot `k`, for the biased digits `X` of a model. -/
def coefZ (c : Ctx) (X k : Nat) : Int :=
  Int.subNatNat (Nat.land (Nat.shiftRight X (Nat.mul c.W k)) c.maskW) c.hW

/-- The biased digits of a model. -/
def digits (c : Ctx) (T : TM) : Nat := Nat.land (Nat.add T.v c.hb) c.maskK

/-! ## The quadratic form -/

/-- `a₀₀ + 2 a₀₁ x + a₁₁ x² > 0` for all `x`. -/
noncomputable def pd2 (a11 a01 a00 : Int) : Bool :=
  posZ a11 && posZ (Int.sub (Int.mul a00 a11) (Int.mul a01 a01))

/-- The form in `(1, x₁, x₂)`. -/
noncomputable def pd3 (a22 a12 a02 a11 a01 a00 : Int) : Bool :=
  posZ a22 && withZ (Int.sub (Int.mul a11 a22) (Int.mul a12 a12)) (fun b11 =>
    withZ (Int.sub (Int.mul a01 a22) (Int.mul a02 a12)) (fun b01 =>
      withZ (Int.sub (Int.mul a00 a22) (Int.mul a02 a02)) (fun b00 => pd2 b11 b01 b00)))

/-- The form in `(1, x₁, x₂, x₃)`. -/
noncomputable def pd4 (a33 a23 a13 a03 a22 a12 a02 a11 a01 a00 : Int) : Bool :=
  posZ a33 && withZ (Int.sub (Int.mul a22 a33) (Int.mul a23 a23)) (fun b22 =>
    withZ (Int.sub (Int.mul a12 a33) (Int.mul a13 a23)) (fun b12 =>
      withZ (Int.sub (Int.mul a02 a33) (Int.mul a03 a23)) (fun b02 =>
        withZ (Int.sub (Int.mul a11 a33) (Int.mul a13 a13)) (fun b11 =>
          withZ (Int.sub (Int.mul a01 a33) (Int.mul a03 a13)) (fun b01 =>
            withZ (Int.sub (Int.mul a00 a33) (Int.mul a03 a03)) (fun b00 => pd3 b22 b12 b02 b11 b01 b00))))))

/-- The coefficient of a square on the diagonal: at least `2 c`, and larger than the sum of the other entries. -/
noncomputable def diagZ (c x y z : Int) : Int :=
  withZ (Int.ofNat (Nat.succ (Nat.add (Nat.add (Int.natAbs x) (Int.natAbs y)) (Int.natAbs z)))) (fun t =>
    withZ (Int.add c c) (fun d => cond (posZ (Int.sub t d)) t d))

/-! ## The test -/

/-- The function with the model `T` is positive on `[-1, 1]³`; `s2` and `s3` are the slots of the second and of the
third variable. -/
noncomputable def pos3 (c : Ctx) (s2 s3 : Nat) (T : TM) : Bool :=
  T.ok && withNat (digits c T) (fun X =>
    withZ (coefZ c X 0) (fun c0 => withZ (coefZ c X 1) (fun b1 => withZ (coefZ c X s2) (fun b2 =>
    withZ (coefZ c X s3) (fun b3 => withZ (coefZ c X 2) (fun c11 => withZ (coefZ c X (Nat.mul 2 s2)) (fun c22 =>
    withZ (coefZ c X (Nat.mul 2 s3)) (fun c33 => withZ (coefZ c X (Nat.add 1 s2)) (fun c12 =>
    withZ (coefZ c X (Nat.add 1 s3)) (fun c13 => withZ (coefZ c X (Nat.add s2 s3)) (fun c23 =>
    withZ (Int.sub (Int.ofNat (Nat.add (ssum c (pabs c T)) T.e))
      (Int.ofNat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
        (Int.natAbs c0) (Int.natAbs b1)) (Int.natAbs b2)) (Int.natAbs b3)) (Int.natAbs c11)) (Int.natAbs c22))
        (Int.natAbs c33)) (Int.natAbs c12)) (Int.natAbs c13)) (Int.natAbs c23)))) (fun rest =>
    withZ (diagZ c11 b1 c12 c13) (fun m1 => withZ (diagZ c22 b2 c12 c23) (fun m2 => withZ (diagZ c33 b3 c13 c23) (fun m3 =>
    withZ (Int.sub (Int.add (Int.mul 2 (Int.sub c0 rest)) (Int.mul 2 (Int.add (Int.add c11 c22) c33)))
      (Int.add (Int.add m1 m2) m3)) (fun m0 =>
    pd4 m3 c23 c13 b3 m2 c12 b2 m1 b1 m0))))))))))))))))

end CAP.TaylorModel
