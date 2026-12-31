module

public meta import OAI.Tactic.ProofInput
public import OAI.Tactic.RelationalAlgebra.Front
public import OAI.Tactic.RelationalAlgebra.Access

public section

namespace OAI.Tactic.RelationalAlgebra.Front

open SIMD

/-!
# Instantiating RelationalAlgebra schemas

`ra_instance X using Pkg "path"` produces concrete wrapper theorems for
a schema S (`ra_schema S where ...`, see `OAI.Tactic.RelationalAlgebra.Front`). The path points at metadata from Rust `Instance::emit`; X and Pkg are
fully qualified, Pkg referring to the RelationalAlgebra export used. Like `ra_schema`,
the command generates public declarations and uses no section variables.

Under X:

* Each parameter and `define`, concretely instantiated.
* `obligation.foo`: theorem fully proved, using exported RelationalAlgebra proofs.
* `pred.P`, `mu.P`, `transfer.P`, `rule.R`, `forward.R`, `scalar.foo`, `scope`:
  signatures as in S but at concrete parameters (environment arguments
  still taken, if any).
* `witness.R`: chosen witness as function of environment, key and play.
* `facts.R`: rule properties of this witness; `fact.R.f0` etc.: individual
  facts (theorems, with the guards as in `rule.R`).

The results align syntactically with direct Tm instantiation; see also
`OAI.Tactic.RelationalAlgebra.Access`. In particular we substitute the RelationalAlgebra references
for columns representing hardcoded LUTs.
-/

meta section
open Lean Meta

/-- Defeq replacements with independent types, in proofs.
Use congruence so defeq needn't traverse statement DAGs looking
for occurrences of replaced terms. -/
private def viaCongr (propFn : Expr) (types before after : Array Expr)
    (proof : Expr) : MetaM Expr := do
  let mut ty ← mkArrowN types (mkSort 0)
  let mut eq := mkApp2 (mkConst ``Eq.refl [1]) ty propFn
  let mut f := propFn
  let mut g := propFn
  for α in types, x in before, y in after do
    ty := ty.bindingBody!
    let h := mkApp2 (mkConst ``Eq.refl [1]) α x
    eq := mkAppN (mkConst ``congr [1,1]) #[α,ty,f,g,x,y,eq,h]
    f := mkApp f x
    g := mkApp g y
  return mkApp4 (mkConst ``Eq.mp [0]) f g eq proof

private def renameCols (cols : Array (Name × Expr)) (stmt proof : Expr) :
    MetaM (Expr × Expr) := do
  if cols.isEmpty then return (stmt,proof)
  let used := stmt.getUsedConstantsAsSet
  let cols := cols.filter (used.contains ·.1)
  if cols.isEmpty then return (stmt,proof)
  let types ← cols.mapM fun (n,_) => return (← getConstInfo n).type
  bindTypes types fun xs => do
    let repl : NameMap Expr :=
      (cols.zip xs).foldl (fun m ((n,_),x) => m.insert n x) {}
    let body := stmt.replace (fun e => e.constName?.bind (repl.find? ·))
    let propFn ← mkLambdaFVars xs body
    let ys := cols.map (·.2)
    let pf ← viaCongr propFn types (cols.map (mkConst ·.1)) ys proof
    return (body.replaceFVars xs ys, pf)

/-- Given `rule.R`, define a witness and fact accessor theorems. -/
private def mkWitness (ns rule : Name) : MetaM Unit := do
  let exName := ns ++ `rule ++ rule
  forallTelescope (← getConstInfo exName).type fun xs ex => do
    let_expr Exists α f := ex | throwError "expected rule Exists"
    let exPF := mkAppN (mkConst exName) xs
    let wName := ns ++ `witness ++ rule
    let w := mkApp3 (mkConst ``Classical.choose [1]) α f exPF
    declare wName false (← mkForallFVars xs α) (← mkLambdaFVars xs w)
    let w' := mkAppN (mkConst wName) xs
    let spec := mkApp3 (mkConst ``Classical.choose_spec [1]) α f exPF
    let spec' ← viaCongr f #[α] #[w] #[w'] spec
    let conjunction := (mkApp f w').headBeta
    let factsName := ns ++ `facts ++ rule
    declare factsName true (← mkForallFVars xs conjunction) (← mkLambdaFVars xs spec')
    let mut PF := mkAppN (mkConst factsName) xs
    let mut rest := conjunction
    let mut i := 0
    while !rest.isConstOf ``True do
      let_expr And a b := rest | throwError "bad rule conjunction"
      declare ((ns ++ `fact ++ rule).str s!"f{i}") true
        (← mkForallFVars xs a) (← mkLambdaFVars xs (mkProj ``And 0 PF))
      rest := b
      PF := mkProj ``And 1 PF
      i := i + 1

structure Args where
  schema : Name
  inputs : Array Expr := #[]
  paramIds : NameMap Nat := {}
  obligations : NameMap TheoremRef := {}

private def parseArgs (pkg : Export) (s : String) : MetaM Args := do
  let name := fun t => ((t : String).splitOn ".").foldl Name.str Name.anonymous
  let ns::lines := s.splitOn "\n" | throwError "empty ra instance"
  let nat := fun t => do
    let some n := (t : String).toNat? | throwError "expected Nat id"
    pure n
  let mut a : Args := {schema := name ns}
  for line in lines do
    if line.isEmpty then continue
    match line.splitOn " " with
    | ["input", k] =>
      a := {a with inputs := a.inputs.push (pkg.col (← nat k)).col}
    | ["param", n, k] =>
      a := {a with paramIds := a.paramIds.insert (name n) (← nat k)}
    | ["obligation", n, k] =>
      a := {a with obligations :=
        a.obligations.insert (name n) (pkg.theoremRef (← nat k))}
    | _ => throwError "bad ra instance metadata"
  return a

private structure Specialize where
  raw : Array Expr
  source : Name
  target : Name
  cols : Array (Name × Expr)
  aliases : Std.HashMap Expr Expr := {}

private def Specialize.old (s : Specialize) (n : Name) :=
  mkAppN (mkConst (s.source ++ n)) s.raw

private def Specialize.alias (s : Specialize) (e : Expr) :=
  e.replace (s.aliases[·]?)

private def Specialize.stmt (s : Specialize) (n : Name) : MetaM Expr := do
  let mut ty := (← getConstInfo (s.source ++ n)).type
  for _ in s.raw do ty := ty.bindingBody!
  return ty.instantiateRev s.raw

/-- Declaration specialized to raw parameters. Keep high-level aliases to
ease user proofs with these results. -/
private def Specialize.value (s : Specialize) (n : Name) : MetaM Specialize := do
  let value := s.old n
  let name := s.target ++ n
  declare name false (s.alias (← s.stmt n)) value
  return { s with aliases := s.aliases.insert value (mkConst name) }

private def Specialize.theorem (s : Specialize) (n : Name) : MetaM Unit := do
  let (stmt,pf) ← renameCols s.cols (← s.stmt n) (s.old n)
  declare (s.target ++ n) true (s.alias stmt) pf

private def Specialize.obligation (s : Specialize) (n : Name) (k : Nat)
    (proof : TheoremRef) : MetaM Unit := do
  let n := `obligation ++ n
  let (stmt,pf) ← renameCols s.cols (← s.stmt n) (s.old n)
  let .forallE _ goal body _ := stmt | throwError "bad obligation wrapper"
  let argument ← forallBoundedTelescope goal k fun xs _ =>
    mkLambdaFVars xs (mkAppN (mkConst proof.name) (proof.vars.map (fun (_,i) => xs[i]!)))
  declare (s.target ++ n) true (s.alias body) (mkApp pf argument)

def instantiate (pkg : Export) (args : Args) (target : Name) : MetaM Unit := do
  checkName target
  let md ← getMetadata args.schema
  unless md.inputs.size == args.inputs.size do throwError "wrong LUT count"
  let mut raw := #[]
  for p in md.params do
    let some id := args.paramIds.find? p.name | throwError "missing parameter {p.name}"
    if p.table then
      let col := pkg.col id
      raw := (raw.push col.size).push col.col
    else
      raw := raw.push (pkg.expr (fun _ _ => panic! "expected closed term") id)
  let mut s : Specialize :=
    { raw, source := args.schema, target, cols := md.inputs.zip args.inputs }
  for p in md.params do s ← s.value p.name
  for n in md.defines do s ← s.value n
  for p in md.predicates do
    s ← s.value (`pred ++ p)
    s ← s.value (`mu ++ p)
    s.theorem (`transfer ++ p)
  s.theorem `scope
  for n in md.scalars do s.theorem (`scalar ++ n)
  for (n,k) in md.obligations do
    let some proof := args.obligations.find? n | throwError "missing obligation {n}"
    s.obligation n k proof
  for r in md.forwards do s.theorem (`forward ++ r)
  for r in md.rules do
    s.theorem (`rule ++ r)
    mkWitness target r

elab "ra_instance " x:ident " using " pkg:ident path:str : command =>
  Elab.Command.liftTermElabM <| withExporting do
    let pkg ← getExport pkg.getId
    instantiate pkg (← parseArgs pkg (← readTextInput path.getString)) x.getId
