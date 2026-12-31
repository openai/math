module

public import OAI.Tactic.RelationalAlgebra.Front.Scalar

public section

namespace OAI.Tactic.RelationalAlgebra.Front

open SIMD

/-!
# Generating frontend wrappers: shared context, scalar and obligation support
-/

theorem allData (α : Type) [Codec α] (p : α → Prop)
    (h : ∀ x, p (Codec.decode x)) : ∀ a, p a :=
  fun a => by simpa using h (Codec.encode a)

meta section
open Lean Meta

structure Context where
  ns : Name
  out : Emitter
  /-- Raw column sizes + columns / raw scalar parameters. -/
  params : Array Expr := #[]
  paramNames : Std.HashMap Expr Name := {}
  /-- High-level dictionary aliases are let-bound during elaboration;
  inline before producing declarations (aliases point to named constants). -/
  aliases : Array Expr := #[]
  values : Array Expr := #[]
  /-- Common environment for rules. -/
  env : Array Expr := #[]

def Context.addDecl (c : Context) (name : Name) (isThm : Bool) (type value : Expr) :
    MetaM Unit := do
  let inlineAliases := fun e => do
    return (← checked e).replaceFVars c.aliases c.values
  let type ← inlineAliases (← mkForallFVars c.env type)
  let value ← inlineAliases (← mkLambdaFVars c.env value)
  declare (c.ns ++ name) isThm
    (← mkForallFVars c.params type) (← mkLambdaFVars c.params value)

def Context.ref (c : Context) (name : Name) : Expr :=
  mkAppN (mkConst (c.ns ++ name)) (c.params ++ c.env)

structure Data where
  type : Expr
  codec : Expr
  w : Nat
deriving Inhabited

def mkData (type : Expr) : MetaM Data := do
  let (codec,w) ← Reify.synthCodec type
  return { type, codec, w }

def Data.BV (d : Data) := mkBV d.w

def Data.decode (d : Data) (x : Expr) :=
  mkApp3 (mkConst ``Codec.decode) d.type d.codec x

/-- Open independent binders. -/
def bindTypes {α : Type} [Inhabited α] (tys : Array Expr) (k : Array Expr → MetaM α) :
    MetaM α :=
  withLocalDeclsD (tys.map fun t => (`x, fun _ => pure t)) k

/-- Number of syntactic leading data binders. -/
private partial def numData (e : Expr) : MetaM Nat := do
  if let .forallE name d b _ := e.consumeMData then
    if !(← isProp d) then
      return (← withLocalDeclD name d fun x => numData (b.instantiate1 x)) + 1
  return 0

/-- Syntactic leading data binders, types independent; return remaining body
(with loose variables). -/
def forallData (e : Expr) : MetaM (Array Data × Expr) := do
  let mut ds := #[]
  let mut body := e
  for _ in [0:← numData e] do
    let .forallE _ d b _ := body.consumeMData | unreachable!
    if d.hasLooseBVars then throwError "dependent data binders"
    ds := ds.push (← mkData d)
    body := b
  return (ds,body)

structure ReifiedProp where
  expr : Expr
  scalar : Expr
  iffProof : Expr
deriving Inhabited

structure Compile where
  reify : Expr → MetaM (Expr × Expr)
  serialize : Expr → MetaM String

def Context.mkCompile (c : Context) (vars : Array Expr) : MetaM Compile := do
  return ⟨← mkReifier c.out, ← c.out.mkSerializer c.paramNames vars⟩

def Compile.prop (f : Compile) (e : Expr) : MetaM ReifiedProp := do
  let (a,p) ← f.reify e
  return ⟨e,a,p⟩

def ReifiedProp.holds (r : ReifiedProp) := mkHolds r.scalar

def ReifiedProp.orig (r : ReifiedProp) (h : Expr) :=
  mkApp4 (mkConst ``Iff.mp) r.holds r.expr r.iffProof h

def ReifiedProp.enc (r : ReifiedProp) (h : Expr) :=
  mkApp4 (mkConst ``Iff.mpr) r.holds r.expr r.iffProof h

private def many (xs : Array String) : String :=
  xs.foldl (fun s x => s ++ " " ++ x) (toString xs.size)

def widths (ds : Array Data) := many (ds.map (toString ∘ Data.w))

def makeScalar (c : Context) (name : Name) (expr : Expr) : MetaM Unit := do
  let (ds,_) ← forallData (← inferType expr)
  bindTypes (ds.map Data.BV) fun xs => do
    let f ← c.mkCompile xs
    let (a,p) ← f.reify (mkAppN expr (ds.zipWith Data.decode xs))
    c.out.write s!"scalar {asText name} {widths ds} {← f.serialize a}"
    c.out.modify fun m => {m with scalars := m.scalars.push name}
    c.addDecl (`scalar ++ name) true (← mkForallFVars xs (← inferType p)) (← mkLambdaFVars xs p)

/-- Split remaining independent propositional hypotheses syntactically. -/
partial def parts (e : Expr) (hyps : Array Expr := #[]) :
    MetaM (Array Expr × Expr) := do
  if let .forallE _ d b _ := e.consumeMData then
    if b.hasLooseBVars || !(← isProp d) then throwError "expected implication: {e}"
    parts b (hyps.push d)
  else return (hyps,e)

/-- Wrap a proof in applications of `allData` to change leading binders
back from BV. -/
private def generalizeData (stmt : Expr) (ds : Array Data) (xs : Array Expr)
    (proof : Expr) : MetaM Expr :=
  go stmt (ds.zip xs).toList
where
 go (e : Expr) : List (Data × Expr) → MetaM Expr
  | [] => return proof
  | (d,x)::rest => do
    let .forallE name _ b _ := e.consumeMData | unreachable!
    let next ← go (b.instantiate1 (d.decode x)) rest
    let p := mkLambda name .default d.type b
    return mkApp4 (mkConst ``allData) d.type d.codec p (← mkLambdaFVars #[x] next)

def makeObligation (c : Context) (name : Name) (stmt : Expr) : MetaM Unit := do
  let (ds,body) ← forallData stmt
  bindTypes (ds.map Data.BV) fun xs => do
    let (hyps,concl) ← parts (body.instantiateRev (ds.zipWith Data.decode xs))
    let f ← c.mkCompile xs
    let hs ← hyps.mapM f.prop
    let t ← f.prop concl
    let ids ← hs.mapM (f.serialize ·.scalar)
    c.out.write s!"obligation {asText name} {widths ds} {many ids} {← f.serialize t.scalar}"
    c.out.modify fun m => {m with obligations := m.obligations.push (name, xs.size)}
    let goal ← mkForallFVars xs (← mkArrowN (hs.map (·.holds)) t.holds)
    withLocalDeclD `verify goal fun thm => do
      let p ← bindTypes hyps fun ys => do
        let args := hs.zipWith ReifiedProp.enc ys
        mkLambdaFVars ys (t.orig (mkAppN (mkAppN thm xs) args))
      let p ← generalizeData stmt ds xs p
      c.addDecl (`obligation ++ name) true (← mkArrow goal stmt) (← mkLambdaFVars #[thm] p)
