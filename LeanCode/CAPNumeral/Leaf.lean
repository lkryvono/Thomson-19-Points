module

public meta import Lean.Elab.Term

/-!
# Certificate transport for the leaves of the hull trees

`ce% P "file" o` is a certificate of `CAP/Face/TightKernel.lean` (the type `Ce`). The file holds its numbers from the byte `o` on: every number has two bytes with its length and then
its bytes, the least significant one first. A list is the number of its elements and then the elements. The order: `lo`, `hi`, 0 or 1 and the five numbers of a tightened box, the numbers of `Lq`,
the numbers of the balls. `P` is the prefix of the names of the systems of knots. The elaborator only produces a term with `Nat` literals; the kernel checks all theorems about it.
-/

public meta section

open Lean Elab Term

namespace CAP.Transport

private partial def value (b : ByteArray) (lo hi : Nat) : Nat :=
  if hi - lo ≤ 8 then Id.run do
    let mut v : UInt64 := 0
    for i in [lo:hi] do
      v := (v <<< 8) ||| (b.get! (lo + hi - 1 - i)).toUInt64
    return v.toNat
  else
    let mid := lo + (hi - lo + 1) / 2
    ((value b mid hi) <<< (8 * (mid - lo))) ||| value b lo mid

/-- reads numbers one after the other -/
private abbrev RdM := StateRefT Nat (ReaderT ByteArray TermElabM)
private def num : RdM Nat := do
  let b ← read
  let o ← get
  if b.size < o + 2 then throwError "lq%: the file is too short"
  let n := (b.get! o).toNat + 256 * (b.get! (o + 1)).toNat
  if b.size < o + 2 + n then throwError "lq%: the file is too short"
  set (o + 2 + n)
  return value b (o + 2) (o + 2 + n)
private def lit : RdM Expr := return mkRawNatLit (← num)
private def listE (t : Expr) (l : Array Expr) : Expr :=
  l.foldr (fun a l => mkApp3 (Lean.mkConst ``List.cons [.zero]) t a l) (mkApp (Lean.mkConst ``List.nil [.zero]) t)
private def lits : RdM Expr := do
  let n ← num
  let mut a : Array Expr := #[]
  for _ in [0:n] do a := a.push (← lit)
  return listE (Lean.mkConst ``Nat) a
private def leafE (p : String) : RdM Expr := do
  let mut a : Array Expr := #[]
  for _ in [0:8] do a := a.push (← lit)
  for _ in [0:6] do a := a.push (← lits)
  a := a.push (← lit)
  a := a.push (← lit)
  let n ← num
  let mut kn : Array Expr := #[]
  for _ in [0:n] do kn := kn.push (Lean.mkConst (s!"{p}{← num}").toName)
  a := a.push (listE (Lean.mkConst `CAP.Face.K.Kn) kn)
  for _ in [0:4] do a := a.push (← lit)
  a := a.push (← lits)
  return mkAppN (Lean.mkConst `CAP.Face.K.Lq.mk) a
private def certE (p : String) : RdM Expr := do
  let lo ← lit
  let hi ← lit
  let tn := Lean.mkConst `CAP.Face.K.Tn
  let n ← if (← num) = 0 then pure (mkApp (Lean.mkConst ``Option.none [.zero]) tn) else do
    let mut a : Array Expr := #[]
    for _ in [0:5] do a := a.push (← lit)
    pure (mkApp2 (Lean.mkConst ``Option.some [.zero]) tn (mkAppN (Lean.mkConst `CAP.Face.K.Tn.mk) a))
  let l ← leafE p
  return mkAppN (Lean.mkConst `CAP.Face.K.Ce.mk) #[lo, hi, ← lits, n, l]

syntax (name := leafBin) "ce% " ident str num : term

@[term_elab leafBin] def elabLeafBin : TermElab := fun stx _ => do
  let some s := stx[2].isStrLit? | throwUnsupportedSyntax
  let some o := stx[3].isNatLit? | throwUnsupportedSyntax
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let b ← IO.FS.readBinFile (dir / s)
  let (e, _) ← ((certE (stx[1].getId.toString)).run o).run b
  return e

/-- `tr% "file"` is a tree of `CAP/Face/CutKernel.lean`: a byte 0 for a leaf, 1 with the edge and the node (one byte each) and the two subtrees for a cut, 2 with the number of
the automorphism (one byte) and of the box (two bytes) for an image, 3 with the subtree for a tightened box. -/
syntax (name := treeBin) "tr% " str : term

private partial def treeE (b : ByteArray) (o : Nat) : Except String (Expr × Nat) := do
  if b.size ≤ o then throw "tr%: the file is too short"
  match (b.get! o).toNat with
  | 0 => return (Lean.mkConst `CAP.Face.K.Tr.leaf, o + 1)
  | 1 =>
    if b.size < o + 3 then throw "tr%: the file is too short"
    let (x, p) ← treeE b (o + 3)
    let (y, q) ← treeE b p
    return (mkApp4 (Lean.mkConst `CAP.Face.K.Tr.cut) (mkRawNatLit (b.get! (o + 1)).toNat) (mkRawNatLit (b.get! (o + 2)).toNat) x y, q)
  | 2 =>
    if b.size < o + 4 then throw "tr%: the file is too short"
    return (mkApp2 (Lean.mkConst `CAP.Face.K.Tr.mir) (mkRawNatLit (b.get! (o + 1)).toNat) (mkRawNatLit ((b.get! (o + 2)).toNat + 256 * (b.get! (o + 3)).toNat)), o + 4)
  | 3 =>
    let (x, p) ← treeE b (o + 1)
    return (mkApp (Lean.mkConst `CAP.Face.K.Tr.tig) x, p)
  | _ => throw "tr%: unknown byte"

@[term_elab treeBin] def elabTreeBin : TermElab := fun stx _ => do
  let some s := stx[1].isStrLit? | throwUnsupportedSyntax
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let b ← IO.FS.readBinFile (dir / s)
  match treeE b 0 with
  | .ok (e, o) =>
    if o != b.size then throwError "tr%: the file is too long"
    return e
  | .error m => throwError m

end CAP.Transport
