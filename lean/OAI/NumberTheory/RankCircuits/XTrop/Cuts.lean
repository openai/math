module

public meta import OAI.NumberTheory.RankCircuits.Trop.Problem

/-!
Cuts for the multiscale LP solver.
Verbatim certificate backend of Trop/Magnitude (visibility/namespace adjusted;
duplicated for now to not touch high fan-out files).
-/

public meta section
namespace OAI.NumberTheory.RankCircuits.Tropic.X.Cuts
open Lean

/-- Term used with indicated orientation. -/
structure Piece where
  row : MagRow
  flip : Bool
deriving Inhabited

def Piece.hyps (p : Piece) : List Lit :=
  match p.row with
  | .eq m => m.prem?.toList
  | .cost .. => []
  | .cmp _ x y c => if p.flip then [c.flip,y.nz] else [c,x.nz]

/-- Requires previously marked bound on this scale. -/
private def Piece.dep? (p : Piece) : Option Scale :=
  match p.row with
  | .cost g _ => if p.flip then some g else none
  | .cmp g .. => if p.flip then none else some g
  | _ => none

structure Force where
  g : Scale
  target : Piece -- cost (→mark) or strict (→out)
  rest : Array (Piece × Nat)
deriving Inhabited

def Force.deps (f : Force) : List Nat :=
  f.rest.toList.filterMap fun (p,_) => p.dep?.map (·.idx)

structure Conflict where
  marks : Array Force
  roots : Array Force

private def unitCert (hy : Lit → Expr) (m : Monomial) : Builder Cert := do
  let c ← read
  match m with
  | .one x =>
    let a ← locate x.e
    return ⟨a.code,a.toCert.args (c.withBasis ``Mag.ofOne)⟩
  | .mul x y z pr =>
    let a ← locate x.e
    let b ← locate y.e
    let d ← locate z.e
    let th := c.withBasis ``Mag.ofMul |> a.useAt |> b.useAt |> d.useAt
    return ⟨(a.code.plus b.code).plus d.code.swap,mkApp2 th pr (hy z.nz)⟩
  | .inv x y pr =>
    let a ← locate x.e
    let b ← locate y.e
    let th := c.withBasis ``Mag.ofInv |> a.useAt |> b.useAt
    return ⟨a.code.plus b.code,mkApp2 th pr (hy x.nz)⟩
  | .pow x y n pr =>
    let a ← locate x.e
    let b ← locate y.e
    let th := c.withBasis ``Mag.ofPow |> a.useAt |> b.useAt
    return ⟨(a.code.times n).plus b.code.swap,mkApp3 th (mkRawNatLit n) pr (hy x.nz)⟩

private def pieceCert (p : Piece) (thm : Name → Expr) (hy : Lit → Expr)
    (marks : Std.HashMap Nat Expr) (target : Bool) : Builder Cert := do
  match p.row with
  | .eq m =>
    let u ← unitCert hy m
    let c ← read
    let u := if p.flip then u.neg (c.withBasis ``Mag.negUnit) else u
    return ⟨u.code,u.args (thm ``Mag.ofUnit)⟩
  | .cost g x =>
    let a ← locate x.e
    let ap n := a.toCert.args (mkApp (thm n) g.g)
    if p.flip then
      return ⟨a.code.swap,mkApp (ap ``Mag.marked) marks[g.idx]!⟩
    else return ⟨a.code,ap (if target then ``Mag.forceMark else ``Mag.scaleLB)⟩
  | .cmp g x y c =>
    let (x,y,c) := if p.flip then (y,x,c.flip) else (x,y,c)
    let a ← locate x.e
    let b ← locate y.e
    let ap n :=
      mkApp2 (mkApp (thm n) g.g |> a.useAt |> b.useAt) (hy c) (hy x.nz)
    let code := b.code.plus a.code.swap
    if p.flip then
      return ⟨code,ap (if target then ``Mag.forceOut else ``Mag.strong)⟩
    else return ⟨code,mkApp (ap ``Mag.weak) marks[g.idx]!⟩

private def forceProof (f : Force) (g : Expr) (hy : Lit → Expr)
    (marks : Std.HashMap Nat Expr) : Builder Expr := do
  let c ← read
  let thm n := mkApp (c.withBasis n) g
  let t ← pieceCert f.target thm hy marks true
  let rest ← f.rest.mapM fun (p,n) => do
    return (← pieceCert p thm hy marks false).times (thm ``Mag.times) n
  let r := (Cert.fold? (thm ``Mag.plus) rest).getD ⟨.zero,thm ``Mag.zero⟩
  return mkApp (r.args t.proof) (← (t.code.plus r.code).check)

private def conflictProof (c : Conflict) (hy : Lit → Expr) : Builder Expr := do
  let f := (← read).toFieldCtx
  -- Left-associated joins for choosing common maximum G.
  let first := c.roots[0]!
  let mut joins := #[first.g.g]
  for r in c.roots[1:] do
    joins := joins.push (mkApp2 (f.fn ``Mag.join) joins.back! r.g.g)
  let g := joins.back!
  let thm n := mkApp (f.fn n) g
  let mut marks : Std.HashMap Nat Expr := (∅ : Std.HashMap Nat Expr).insert 0 (thm ``Mag.twoMark)
  let mut m := thm ``Mag.rootMark
  for j in [1:c.roots.size] do
    let i := c.roots.size-j
    let r := c.roots[i]!
    let ap n := mkApp3 (thm n) joins[i-1]! r.g.g m
    marks := marks.insert r.g.idx (ap ``Mag.rightMark)
    m := ap ``Mag.leftMark
  marks := marks.insert first.g.idx m
  for fm in c.marks do
    marks := marks.insert fm.g.idx (← forceProof fm g hy marks)
  let mut p ← forceProof first g hy marks
  for i in [1:c.roots.size] do
    let r := c.roots[i]!
    p := mkApp4 (thm ``Mag.joinOut) joins[i-1]! r.g.g p (← forceProof r g hy marks)
  return mkApp (thm ``Mag.finish) p

def makeClause (p : Problem) (c : Conflict) : Cdcl.Clause := Id.run do
  let mut prem := #[]
  let mut idx : Std.HashMap Lit Nat := {}
  for f in c.marks ++ c.roots do
    for piece in f.target :: (f.rest.toList.map Prod.fst) do
      for l in piece.hyps do
        if !idx.contains l then
          idx := idx.insert l prem.size
          prem := prem.push l
  return p.clause prem (fun args => conflictProof c (fun l => args[idx[l]!]!))

end OAI.NumberTheory.RankCircuits.Tropic.X.Cuts
