module

public import CAP.Face.QuotKernel

/-! # Checker for the tables on the cube of all node triples

One axis with `n` nodes serves all three sides. A table is a list of slabs, one for every node of the first side; a slab is a matrix with rows
of 52 lanes of 32 bits. The first side is the one opposite to the angle, or the own side of a quotient.

* `X`: the nodes `x` (unit `2^-14`), `E`: their credits (unit `2^-30`), `S`, `T`: for the interval with the shifted index `i + 1` the
  largest square of the side (unit `2^-13`) and the bound of the circumradius test; the entries `0` and `n` belong to no interval.
* `D`: witnesses for the determinant, and from entry 50 on finer lower bounds of the angles (unit `2^-30`), from which the sums are formed;
  `V`: angles, `A`: sums of the angles, both in units of `2^-16`.
* `Q`: quotients in units of `2^-20`, `R`: witnesses for their roots. -/

@[expose] public section
namespace CAP.Face.K
set_option linter.unusedVariables false

local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
local infixl:75 " >>' " => Nat.shiftRight

/-- `e` is evaluated before it is used. -/
noncomputable def frc (e : Nat) (f : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) false (fun n _ => f n) (Nat.add e 1)
noncomputable def frcB (b : Bool) (f : Bool → Bool) : Bool := Bool.rec (motive := fun _ => Bool) (f false) (f true) b
noncomputable def allN (n : Nat) (p : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) true (fun i ih => and (p i) ih) n

/-- lane `i` -/
def ln (T i : Nat) : Nat := Nat.mod (T >>' (32 *' i)) 4294967296
def sl (L : List Nat) (a : Nat) : Nat := List.getD L a 0
/-- entry of a table -/
def en (L : List Nat) (a b c : Nat) : Nat := ln (sl L a) (52 *' b +' c)

/-- The cell with the shifted indices `i, j, k` can contain a face. -/
def lv (S T i j k : Nat) : Bool :=
  and (Nat.blt (ln T k) (ln S i +' ln S j)) (and (Nat.blt (ln T i) (ln S j +' ln S k)) (Nat.blt (ln T j) (ln S i +' ln S k)))
/-- a live cell before, behind the node `a` -/
def lowF (S T a b c : Nat) : Bool := or (or (lv S T a b c) (lv S T a b (Nat.succ c))) (or (lv S T a (Nat.succ b) c) (lv S T a (Nat.succ b) (Nat.succ c)))
def used (S T a b c : Nat) : Bool := or (lowF S T a b c) (lowF S T (Nat.succ a) b c)
/-- the record of the node `a`, cut at the sides without live cells -/
noncomputable def recF (X E a : Nat) (lo hi : Bool) (f : Nd → Bool) : Bool :=
  frc (ln X a) fun x => frc (cond lo (ln X (Nat.pred a)) x) fun l => frc (cond hi (ln X (Nat.succ a)) x) fun h =>
    frc (mx (x -' l) (h -' x)) fun w => frc (ln E a) fun e => f ⟨x, l, h, w, e⟩

/-- The angles at one node; the reference side is the third one, the longest side of a sorted node. -/
noncomputable def nodeT (X E S T : Nat) (D V A : List Nat) (a b c : Nat) : Bool :=
  frcB (lowF S T a b c) fun l1 => frcB (lowF S T (Nat.succ a) b c) fun h1 =>
    cond (or l1 h1)
      (recF X E a l1 h1 fun r1 => recF X E b (lowF S T b a c) (lowF S T (Nat.succ b) a c) fun r2 =>
        recF X E c (lowF S T c a b) (lowF S T (Nat.succ c) a b) fun r3 =>
          frc (en D a b c) fun d => frc (en D (c +' 50) a b) fun w1 => frc (en D (a +' 50) b c) fun w2 => frc (en D (b +' 50) a c) fun w3 =>
            and (and (Nat.ble (en V c a b *' 16384) w1) (and (Nat.ble (en V a b c *' 16384) w2) (Nat.ble (en V b a c *' 16384) w3))) (nodeOK r3 r1 r2 d w1 w2 w3 (en A a b c *' 16384)))
      true
/-- all nodes `a ≥ b ≥ c` -/
noncomputable def nodesT (X E S T : Nat) (D V A : List Nat) (a : Nat) : Bool :=
  allN (Nat.succ a) fun b => allN (Nat.succ b) fun c => nodeT X E S T D V A a b c

/-- The quotient at one node, own side `a`. -/
noncomputable def quoT (X E S T : Nat) (Q R : List Nat) (a b c : Nat) : Bool :=
  cond (used S T a b c)
    (recF X E b (lowF S T b a c) (lowF S T (Nat.succ b) a c) fun r2 => recF X E c (lowF S T c a b) (lowF S T (Nat.succ c) a b) fun r3 =>
      frc (Nat.mod (sl R a >>' (64 *' (52 *' b +' c))) 18446744073709551616) fun h => quoOK (ln X a) r2 r3 (en Q a b c) h) true
/-- all nodes `a` and `b ≥ c` -/
noncomputable def quosT (n X E S T : Nat) (Q R : List Nat) (a : Nat) : Bool :=
  allN n fun b => allN (Nat.succ b) fun c => quoT X E S T Q R a b c

/-- `M a b c = L a b c` for all nodes, with the arguments of `L` in another order -/
noncomputable def eqT (n : Nat) (f g : Nat → Nat → Nat → Nat) : Bool := allN n fun a => allN n fun b => allN n fun c => Nat.beq (f a b c) (g a b c)
/-- The sum of the three quotients with the hat `h` (unit `2^-10`), at a node that is used; `M` has the unit `2^-16`. -/
noncomputable def hatT (n S T h : Nat) (Q M : List Nat) : Bool := allN n fun a => allN n fun b => allN n fun c =>
  or (not (used S T a b c)) (Nat.ble (en M a b c *' 16384) (ln h a *' en Q a b c +' (ln h b *' en Q b a c +' ln h c *' en Q c a b)))
/-- The entries that switch a node off are zero at the nodes that are used. -/
noncomputable def offT (n S T : Nat) (M : List Nat) : Bool := allN n fun a => allN n fun b => allN n fun c =>
  or (not (used S T a b c)) (Nat.beq (en M a b c) 0)

/-- thresholds of the circumradius test: `K = 4 (1 - cap^2) 10^8` -/
def thrOK (K s t : Nat) : Bool := Nat.blt t s && (Nat.ble (Nat.mul 100000000 s) (Nat.mul K 8192) &&
  Nat.blt (Nat.mul (Nat.mul t t) (Nat.sub (Nat.mul K 8192) (Nat.mul 100000000 s))) (Nat.mul (Nat.mul K 8192) (Nat.mul (Nat.sub s t) (Nat.sub s t))))
/-- The axis: `L` is the list of the nodes, `S` and `T` belong to the intervals; the last test: the threshold of an interval, for its least square. -/
noncomputable def axT (K n X E S T : Nat) (L : List Nd) : Bool :=
  and (axisOK L) (and (Nat.beq (List.length L) n) (and
    (allN n fun a => (fun r => and (Nat.beq r.x (ln X a)) (and (Nat.beq r.e (ln E a)) (and (Nat.beq (ln S (Nat.succ a)) (16384 -' ln X a)) (Nat.ble (ln X a) 16383)))) (List.getD L a ⟨0, 0, 0, 0, 0⟩))
    (and (allN (Nat.pred n) fun a => or (thrOK K (16384 -' ln X (Nat.succ a)) (ln T (Nat.succ a))) (Nat.beq (ln T (Nat.succ a)) 0))
      (and (Nat.ble 32768 (ln T 0)) (and (Nat.ble 32768 (ln T n)) (Nat.ble (ln S 0) 16384))))))
end CAP.Face.K
