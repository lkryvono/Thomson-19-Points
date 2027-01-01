module

public import CAP.Face.PieceKernel

/-! # The whole test of a certificate -/

@[expose] public section
namespace CAP.Face.K
set_option linter.unusedVariables false

local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul

/-- The constants that all certificates share: tables and layouts; `N`: number of points. -/
structure Ct where
  (N far off cst : Nat) (ON H30 H4 : Nat) (LL : Lay) (lo : Lo) (tb : List Tb) (rt : Rt) (HU : List Nat) (TT : List Lg) (Ks : List (List Nat)) (ou : Ou) (TO : List Lg)

/-- **A certificate.** `m`, `nu`, `d`: weights of the angles and multiplier of the convexity, `La`: columns of the harmonic part by degrees, `Ad`: further
terms of the harmonic part by points, `sh`: vectors of the sides, `E`: edges, `Ns`: pairs that are no edges with their bounds, `F`: faces. -/
structure Pc where
  (m : Nat) (nu : List Nat) (d : Nat) (La : List (List Nat)) (Ad : List (List (Nat × Nat))) (sh : Sh) (E : List Ed) (Ns : List (Nat × Nat × Nat)) (F : List Fa)

/-- `∑_l P_l (i)` and `∑_l 2 q_l` over the degrees of a row -/
noncomputable def rowT (i : Nat) (f : Nat → Nat → Bool) (r : List (Nat × Nat)) : Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Bool) (fun s t => f s t) (fun x _ ih s t => frc (s +' lw x.1 i) fun s' => frc (t +' 2 *' x.2) fun t' => ih s' t') r
/-- the trace of the harmonic part, as a difference -/
noncomputable def traceK (R : List (List (Nat × Nat))) (n : Nat) (f : Nat → Nat → Bool) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun s t => f s t) (fun i ih s t => rowT i ih (rowAt R i) s t) n
/-- sum of the weights `d` -/
noncomputable def sumL (d n : Nat) (f : Nat → Bool) : Nat → Bool := Nat.rec (motive := fun _ => Nat → Bool) (fun s => f s) (fun i ih s => frc (s +' ln d i) ih) n
/-- the columns: 19 lanes with entries below `2^14`; `M`: `2^64 - 2^14` in 19 lanes -/
def laOK (n : Nat) (M : Nat) (La : List (List Nat)) : Bool := La.all fun l => and (Nat.ble l.length 32) (l.all fun C => and (Nat.blt C (Nat.pow 18446744073709551616 n)) (Nat.beq (Nat.land C M) 0))

/-- **The whole test.** `fin` gets the sums: bounds of the outer pairs (unit `2^-50`), bounds of the faces (`2^-26`), trace as a difference (`2^-26`),
weights `d` (`2^-10`). -/
noncomputable def pieceK (K : Ct) (c : Pc) (fin : Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  and (and (Nat.ble c.m 1024) (and (Nat.ble (List.sum c.nu) 1024) (and (Nat.beq c.nu.length K.HU.length) (Nat.beq c.La.length K.TT.length))))
    (bases K.H30 c.m c.nu (fun sl => and (shT 50 K.far c.m K.off K.rt c.sh (dotN c.nu K.HU 0))
      (rowsS K.ON c.La c.Ad K.N fun R =>
        edgesK K.lo c.sh K.cst K.TT K.Ks R (fun XL => outersK K.ou K.TO R c.Ns 0 fun sN => facesK K.LL K.H4 sl c.d XL c.E c.F 0 fun sF =>
          traceK R K.N (fun s t => sumL c.d K.N (fun w => fin sN sF s t w) 0) 0 0) c.E)) K.tb)
end CAP.Face.K
