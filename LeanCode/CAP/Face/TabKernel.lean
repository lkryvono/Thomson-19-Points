module

public import CAP.Face.BaseKernel

/-! # Tests that relate the tables of the cube to each other

A slab is a matrix of 50 rows with 52 lanes of 32 bits. -/

@[expose] public section
namespace CAP.Face.K
set_option linter.unusedVariables false

local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
local infixl:75 " >>' " => Nat.shiftRight

/-- row `b` of a slab -/
def rwK (T b : Nat) : Nat := Nat.mod (T >>' (1664 *' b)) (Nat.pow 2 1664)
/-- row `b` of the slab `a` of `L` is row `a` of the slab `b` of `M` -/
noncomputable def swapT (n : Nat) (L M : List Nat) : Bool :=
  allN n fun a => frc (sl L a) fun F => allN n fun b => Nat.beq (rwK F b) (rwK (sl M b) a)
/-- `g` is the transposed matrix of `f` -/
noncomputable def trT (n f g : Nat) : Bool := allN n fun b => frc (rwK f b) fun r => allN n fun c => Nat.beq (ln r c) (ln g (52 *' c +' b))
/-- all lanes are below `2^32 - m`, `M` holds `m` in all lanes, `m` consists of the highest bits -/
def lowT (M T : Nat) : Bool := and (Nat.beq (Nat.land T M) 0) (Nat.blt T (Nat.pow 2 83200))

/-- the sums of the quotients with the hats at one node: `x, y, z` are the quotients at the nodes `a, b, c` -/
noncomputable def hatsT (t a b c x y z : Nat) : List Nat → List Nat → Bool :=
  fun l => List.rec (motive := fun _ => List Nat → Bool) (fun qs => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) qs)
    (fun h _ ih qs => List.rec (motive := fun _ => Bool) false (fun q qs' _ =>
      and (Nat.ble (ln q t *' 16384) (ln h a *' x +' (ln h b *' y +' ln h c *' z))) (ih qs')) qs) l
/-- all nodes of the slab `a` that are used: the switch is off, the sums are small enough; `Q1, Q2, Q3`: quotients of the three sides -/
noncomputable def slabM (n S T : Nat) (hats : List Nat) (Q1 Q2 Q3 d : Nat) (q : List Nat) (a : Nat) : Bool :=
  allN n fun b => allN n fun c => cond (used S T a b c)
    (frc (52 *' b +' c) fun t => and (Nat.beq (ln d t) 0) (hatsT t a b c (ln Q1 t) (ln Q2 t) (ln Q3 t) hats q)) true

/-- credits: a lane of 64 bits holds the witnesses `e + 2^32 d` -/
noncomputable def credT (n S T : Nat) (L : List Nd) (C a : Nat) : Bool :=
  frc (Nat.pred n) fun n => allN n fun b => allN n fun c => cond (lv S T (Nat.succ a) (Nat.succ b) (Nat.succ c))
    (frc (Nat.mod (C >>' (64 *' (52 *' b +' c))) 18446744073709551616) fun w =>
      credOK (ivK L a) (ivK L b) (ivK L c) (Nat.mod w 4294967296) (w >>' 32)) true
where ivK (L : List Nd) (i : Nat) : Iv := ⟨(List.getD L i ⟨0, 0, 0, 0, 0⟩).x, (List.getD L (Nat.succ i) ⟨0, 0, 0, 0, 0⟩).x,
  mx (List.getD L i ⟨0, 0, 0, 0, 0⟩).e (List.getD L (Nat.succ i) ⟨0, 0, 0, 0, 0⟩).e⟩
end CAP.Face.K
