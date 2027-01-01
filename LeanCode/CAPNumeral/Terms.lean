module

public meta import Lean.Elab.Term

/-!
# Certificate transport for decision trees and triangulations

`mx% "file"` is a tree of `CAP/Slice/Kernel.lean`: a byte 0 for an empty tree, 1 and two subtrees for a node, 2 and the value in two bytes, the least significant one first, for a leaf.
`hd% "file" n` is the triangulation with the number `n` in a file, a term of the type `CAP.Face.K.Hd`. Every triangulation has 580 bytes: the ends of the 51 edges, for each of the 34 triangles its corners, its
edges and the bits of its signs, and the 120 other pairs.
The elaborators only produce terms with literals; the kernel checks all theorems about them.
-/

public meta section

open Lean Elab Term

namespace CAP.Transport

syntax (name := mxBin) "mx% " str : term
syntax (name := hdBin) "hd% " str num : term

private partial def mxE (b : ByteArray) (o : Nat) : Except String (Expr × Nat) := do
  if b.size ≤ o then throw "mx%: the file is too short"
  match (b.get! o).toNat with
  | 0 => return (Lean.mkConst `CAP.Slice.Mx.no, o + 1)
  | 1 =>
    let (x, p) ← mxE b (o + 1)
    let (y, q) ← mxE b p
    return (mkApp2 (Lean.mkConst `CAP.Slice.Mx.nd) x y, q)
  | 2 =>
    if b.size < o + 3 then throw "mx%: the file is too short"
    let v := (b.get! (o + 1)).toNat + 256 * (b.get! (o + 2)).toNat
    let mut e := Lean.mkConst `CAP.Slice.Mx.lf
    for i in [0:14] do e := mkApp e (if v.testBit i then Lean.mkConst ``Bool.true else Lean.mkConst ``Bool.false)
    return (e, o + 3)
  | _ => throw "mx%: unknown byte"

private def fileOf (stx : Syntax) : TermElabM ByteArray := do
  let some s := stx.isStrLit? | throwUnsupportedSyntax
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  IO.FS.readBinFile (dir / s)

@[term_elab mxBin] def elabMxBin : TermElab := fun stx _ => do
  let b ← fileOf stx[1]
  match mxE b 0 with
  | .ok (e, o) =>
    if o != b.size then throwError "mx%: the file is too long"
    return e
  | .error m => throwError m

private def listOf (t : Expr) (l : Array Expr) : Expr :=
  l.foldr (fun a l => mkApp3 (Lean.mkConst ``List.cons [.zero]) t a l) (mkApp (Lean.mkConst ``List.nil [.zero]) t)

@[term_elab hdBin] def elabHdBin : TermElab := fun stx _ => do
  let b ← fileOf stx[1]
  let some n := stx[2].isNatLit? | throwUnsupportedSyntax
  let o := 580 * n
  if b.size < o + 580 then throwError "hd%: the file is too short"
  let g := fun i => mkRawNatLit (b.get! (o + i)).toNat
  let nat := Lean.mkConst ``Nat
  let pt := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) nat nat
  let pr := fun i => mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) nat nat (g i) (g (i + 1))
  let bl := fun v i => if Nat.testBit v i then Lean.mkConst ``Bool.true else Lean.mkConst ``Bool.false
  let es := (Array.range 51).map fun i => pr (2 * i)
  let fs := (Array.range 34).map fun i =>
    let q := 102 + 7 * i
    let s := (b.get! (o + q + 6)).toNat
    mkAppN (Lean.mkConst `CAP.Face.K.Fd.mk) #[g q, g (q + 1), g (q + 2), g (q + 3), g (q + 4), g (q + 5), bl s 0, bl s 1, bl s 2]
  let ns := (Array.range 120).map fun i => pr (340 + 2 * i)
  return mkApp3 (Lean.mkConst `CAP.Face.K.Hd.mk) (listOf pt es) (listOf (Lean.mkConst `CAP.Face.K.Fd) fs) (listOf pt ns)

end CAP.Transport
