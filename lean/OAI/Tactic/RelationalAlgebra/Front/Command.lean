module

public import OAI.Tactic.RelationalAlgebra.Front.Forward
public meta import Lean.Elab.Binders

public section

namespace OAI.Tactic.RelationalAlgebra.Front

open SIMD

meta section
open Lean Meta Elab Term

declare_syntax_cat ra_entry (behavior := symbol)
syntax &"param " ident " : " term : ra_entry
syntax &"define " ident " : " term " := " term : ra_entry
syntax &"scalar " ident " := " term : ra_entry
syntax &"obligation " ident " : " term : ra_entry
syntax &"env " (ppSpace bracketedBinder)+ : ra_entry
syntax &"predicate " ident " := " term : ra_entry
syntax &"decreases " ident " := " term : ra_entry
syntax &"rule " ident " := " term : ra_entry
syntax &"forward " ident " := " term : ra_entry

private structure Inputs where
  params : Array (Name × Syntax) := #[]
  defs : Array (Name × Syntax × Syntax) := #[]
  scalars : Array (Name × Syntax) := #[]
  obligations : Array (Name × Syntax) := #[]
  env : Array Syntax := #[]
  predicates : Array (Name × Syntax) := #[]
  measures : NameMap Syntax := {}
  rules : Array (Name × Syntax) := #[]
  forwards : Array (Name × Syntax) := #[]

private def nameOf (n : Ident) : TermElabM Name := do
  checkName n.getId
  return n.getId

private def atomicName (n : Ident) : TermElabM Name := do
  unless n.getId.isAtomic do throwError "expected atomic name"
  nameOf n

private def addInput (i : Inputs) (e : TSyntax `ra_entry) : TermElabM Inputs :=
  withRef e <| match e with
  | `(ra_entry| param $n : $ty) =>
    return { i with params := i.params.push (← atomicName n, ty) }
  | `(ra_entry| define $n : $ty := $v) =>
    return { i with defs := i.defs.push (← atomicName n, ty, v) }
  | `(ra_entry| scalar $n := $v) =>
    return { i with scalars := i.scalars.push (← nameOf n, v) }
  | `(ra_entry| obligation $n : $ty) =>
    return { i with obligations := i.obligations.push (← nameOf n, ty) }
  | `(ra_entry| env $bs*) =>
    return { i with env := i.env ++ bs.map (·.raw) }
  | `(ra_entry| predicate $n := $v) =>
    return { i with predicates := i.predicates.push (← nameOf n, v) }
  | `(ra_entry| decreases $n := $v) => do
    let name ← nameOf n
    if i.measures.contains name then throwError "duplicate measure"
    return { i with measures := i.measures.insert name v }
  | `(ra_entry| forward $n := $v) =>
    return { i with forwards := i.forwards.push (← nameOf n, v) }
  | `(ra_entry| rule $n := $v) =>
    return { i with rules := i.rules.push (← nameOf n, v) }
  | _ => throwUnsupportedSyntax

private def termOf (stx : Syntax) (ty : Option Expr := none) : TermElabM Expr := do
  checked (← withSynthesize (elabTermEnsuringType stx ty))

private def withAlias (c : Context) (n : Name) (ty rhs : Expr)
    (k : Context → TermElabM Unit) : TermElabM Unit := do
  c.addDecl n false ty rhs
  let v := c.ref n
  withLetDecl n ty v fun x => k { c with aliases := c.aliases.push x, values := c.values.push v }

/-- Introduce all raw parameters first; then aliases are definitions
abstracted over all raw parameters. -/
private def withParams (c : Context) (params : Array (Name × Syntax))
    (k : Context → TermElabM Unit) : TermElabM Unit :=
  go params.toList c #[]
where
 go : List (Name × Syntax) → Context → Array (Name × Expr × Expr) → TermElabM Unit
  | [], c, defs =>
    defs.toList.foldr (fun (n,ty,rhs) next c => withAlias c n ty rhs next) k c
  | (name,stx)::rest, c, defs => do
    let ty ← closed (← withSynthesize (elabType stx))
    let next := fun (w : Nat) (table : Bool) (xs : Array Expr) (rhs : Expr) => do
      c.out.modify fun m => { m with params := m.params.push ⟨name,w,table⟩ }
      go rest
        { c with params := c.params ++ xs, paramNames := c.paramNames.insert xs.back! name }
        (defs.push (name,ty,rhs))
    match_expr ← whnf ty with
    | Table α =>
      let d ← mkData α
      withLocalDeclD (← mkFreshUserName `size) (mkConst ``Nat) fun n => do
        let col := mkApp (mkConst ``Col) (mkRawNatLit d.w)
        withLocalDeclD (← mkFreshUserName name) col fun f =>
          next d.w true #[n,f] (mkApp4 (mkConst ``decoded) α d.codec n f)
    | _ =>
      let d ← mkData ty
      withLocalDeclD (← mkFreshUserName name) d.BV fun x =>
        next d.w false #[x] (d.decode x)

private def withDefs (c : Context) (defs : List (Name × Syntax × Syntax))
    (k : Context → TermElabM Unit) : TermElabM Unit := do
  match defs with
  | [] => k c
  | (name,typeStx,stx)::rest =>
    let ty ← checked (← withSynthesize (elabType typeStx))
    let v ← termOf stx ty
    c.out.modify fun m => { m with defines := m.defines.push name }
    withAlias c name ty v fun c => withDefs c rest k

private def emit (ns : Name) (i : Inputs) : TermElabM Unit := do
  checkName ns
  let out ← Emitter.new ns
  withParams { ns, out } i.params fun c =>
    withDefs c i.defs.toList fun c => do
      for (name,stx) in i.scalars do
        withRef stx do makeScalar c name (← termOf stx)
      for (name,stx) in i.obligations do
        withRef stx do makeObligation c name (← termOf stx (mkSort 0))
      elabBinders i.env fun env => do
        synthesizeSyntheticMVarsNoPostponing
        let c := { c with env }
        c.addDecl `scope true (mkConst ``True) (mkConst ``True.intro)
        let mut predicates := #[]
        for (name,stx) in i.predicates do
          let μ ← (i.measures.find? name).mapM (termOf ·)
          let p ← withRef stx do makePredicate c name (← termOf stx) μ
          predicates := predicates.push p
        for (name,stx) in i.measures do
          unless predicates.any (·.name == name) do throwErrorAt stx "unknown predicate"
        for (name,stx) in i.rules do
          withRef stx do makeRule c predicates name (← termOf stx)
        for (name,stx) in i.forwards do
          withRef stx do makeForward c predicates name (← termOf stx)
  out.finish

/-- Emit wrapper declarations for a finite certificate schema.
See `OAI.Tactic.RelationalAlgebra.Front`. -/
syntax (name := raSchema)
  "ra_schema " ident " where" manyIndent(ppLine ra_entry) : command

@[command_elab raSchema] def elabRASchema : Command.CommandElab
  | `(ra_schema $n where $es*) =>
    Command.liftTermElabM <| withExporting <| withoutErrToSorry do
      let ns := (← getCurrNamespace) ++ n.getId
      withDeclName ns do emit ns (← es.foldlM addInput {})
  | _ => throwUnsupportedSyntax
