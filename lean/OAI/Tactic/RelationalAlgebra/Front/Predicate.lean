module

public import OAI.Tactic.RelationalAlgebra.Front.Context

public section

namespace OAI.Tactic.RelationalAlgebra.Front

open SIMD

/-!
# Predicate wrappers

Rule variables are grouped into tuples; each tuple uses the standard
`Codec` layout on balanced products.
-/

meta section
open Lean Meta

structure Tuple extends Data where
  fields : Array Data
deriving Inhabited

private partial def tupleType (ds : Array Data) : Expr :=
  if ds.size == 0 then mkConst ``Unit
  else if ds.size == 1 then ds[0]!.type
  else
    let m := ds.size / 2
    mkApp2 (mkConst ``Prod [0,0]) (tupleType (ds.take m)) (tupleType (ds.drop m))

def mkTuple (ds : Array Data) : MetaM Tuple := do
  return ⟨← mkData (tupleType ds), ds⟩

def Tuple.arity (t : Tuple) := t.fields.size

partial def Tuple.pack (t : Tuple) (xs : Array Expr) : Expr :=
  go t.type xs
where
 go (ty : Expr) (xs : Array Expr) : Expr :=
  if xs.size == 0 then mkConst ``PUnit.unit [1]
  else if xs.size == 1 then xs[0]!
  else
    let m := xs.size / 2
    let l := ty.appFn!.appArg!
    let r := ty.appArg!
    mkApp4 (mkConst ``Prod.mk [0,0]) l r (go l (xs.take m)) (go r (xs.drop m))

partial def Tuple.unpack (t : Tuple) (x : Expr) : Array Expr :=
  go t.arity x
where
 go (n : Nat) (x : Expr) : Array Expr :=
  if n == 0 then #[]
  else if n == 1 then #[x]
  else
    let m := n / 2
    go m (mkProj ``Prod 0 x) ++ go (n-m) (mkProj ``Prod 1 x)

def Tuple.fromBV (t : Tuple) (x : Expr) :=
  t.unpack (t.decode x)

/-- Constant head and exact arity as a pattern for rule atoms. -/
structure Pattern where
  head : Name
  arity : Nat
deriving Inhabited, BEq

structure Predicate where
  name : Name
  tuple : Tuple
  orig : Expr
  pattern : Pattern
  measure? : Option (Pattern × Expr)
  packed : Expr
  mu : Expr
deriving Inhabited

def Predicate.predTuple (p : Predicate) (y : Expr) :=
  mkAppN p.orig (p.tuple.unpack y)

def Predicate.muTuple (p : Predicate) (y : Expr) : Expr :=
  if let some (_,m) := p.measure? then mkAppN m (p.tuple.unpack y)
  else mkRawNatLit 0

partial def pattern? (e : Expr) : Option (Pattern × Array Expr) :=
  go e []
where
 go (e : Expr) (args : List Expr) : Option (Pattern × Array Expr) :=
  match e.consumeMData with
  | .app f a => go f (a::args)
  | .const n _ => some (⟨n,args.length⟩, args.toArray)
  | _ => none

private def mkPattern (fn : Expr) (arity : Nat) : MetaM Pattern := do
  let some (p,_) := pattern? fn | throwError "expected constant head in {fn}"
  return { p with arity := p.arity + arity }

/-- If the given packed predicate is impossible on all keys, transfer back. -/
private def transfer (c : Context) (p : Predicate) : MetaM Unit :=
  withLocalDeclD `k p.tuple.BV fun k => do
    let premise ← mkForallFVars #[k] (mkNot (mkApp p.packed k))
    withLocalDeclD `h premise fun h => do
      let prop ← withLocalDeclD `y p.tuple.type fun y =>
        mkLambdaFVars #[y] (mkNot (p.predTuple y))
      bindTypes (p.tuple.fields.map (·.type)) fun xs => do
        let binders := #[h] ++ xs
        let pf := mkApp5 (mkConst ``allData) p.tuple.type p.tuple.codec prop h (p.tuple.pack xs)
        c.addDecl (`transfer ++ p.name) true
          (← mkForallFVars binders (mkNot (mkAppN p.orig xs)))
          (← mkLambdaFVars binders pf)

def makePredicate (c : Context) (name : Name) (orig : Expr) (measure? : Option Expr) :
    MetaM Predicate := do
  let (ds,_) ← forallData (← inferType orig)
  let tuple ← mkTuple ds
  c.out.write s!"pred {asText name} {tuple.w}"
  c.out.modify fun m => { m with predicates := m.predicates.push name }
  let p : Predicate := {
    name, tuple, orig
    pattern := ← mkPattern orig tuple.arity
    measure? := ← measure?.mapM fun e => return (← mkPattern e tuple.arity, e)
    packed := c.ref (`pred ++ name)
    mu := c.ref (`mu ++ name)
  }
  withLocalDeclD `k tuple.BV fun k => do
    let y := tuple.decode k
    c.addDecl (`pred ++ name) false (← mkArrow tuple.BV (mkSort 0))
      (← mkLambdaFVars #[k] (p.predTuple y))
    c.addDecl (`mu ++ name) false (← mkArrow tuple.BV (mkConst ``Nat))
      (← mkLambdaFVars #[k] (p.muTuple y))
  transfer c p
  return p
