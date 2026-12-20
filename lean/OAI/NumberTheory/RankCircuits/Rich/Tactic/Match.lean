module
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Attr

public meta section

namespace OAI.NumberTheory.RankCircuits.NSA.RichMeta
open Lean Meta Elab

/-- Family goal with point under bvar0 (head βζ). -/
structure Family where
  idx : Expr
  pred : Name
  point : Expr
  deriving Inhabited

def indexType (f : Expr) : MetaM Expr := do
  let .forallE _ idx .. ← whnf (← inferType f) |
    throwError "not a family: {f}"
  return idx

/-- Convert a Lean kernel projection to a projection function application, if possible.
As for `legal`. -/
def canonProj (idx point : Expr) : MetaM Expr := do
  unless point.getAppFn.isProj do return point
  withLocalDeclD `i idx fun x => do
    if let .proj name i s := point.getAppFn.instantiate1 x then
      if let some n := (getStructureInfo? (← getEnv) name).bind (·.getProjFn? i) then
        let ty ← whnf (← inferType s)
        if ty.isAppOf name && (← getEnv).contains n then
          let p := mkApp (mkAppN (mkConst n ty.getAppFn.constLevels!) ty.getAppArgs) s
          return mkAppN (p.abstract #[x]) point.getAppArgs
    return point

/-- Recognize family goal after head normalization. -/
def family? (db : Database) (t : Expr) : MetaM (Option Family) := do
  let some p := t.getAppFn.constName? | return none
  unless db.predKind.find? p == some .family do return none
  let .app _ f := t | throwError "expected family argument: {t}"
  let idx ← indexType f
  return some ⟨idx,p,← canonProj idx (← betaHead (mkApp f (.bvar 0)))⟩

def Family.toGoal (g : Family) (t : Expr) (point := g.point) : Expr :=
  mkApp t.appFn! <| mkLambda `i .default g.idx point

/--
Syntactically unify the outer spine, with application-pattern
wildcards like `?f i (?x i)`.
-/
def matchPoint (p t : Expr) : MetaM Bool := do
  let xs := p.getAppArgs
  let k := if p.getAppFn.isMVar then (xs.toList.takeWhile (·.isFVar)).length
    else 0
  let args := xs.extract k
  let n := args.size
  let ys := t.getAppArgs
  if n > ys.size then return false
  for a in args, b in ys.extract (ys.size-n) do
    unless ← isDefEq a b do return false
  isDefEq (p.getBoundedAppFn n) (t.getBoundedAppFn n)

/-- Try syntactic eta contraction until a head is exposed (beta/let
again after contraction). Used as an extra way to access hypotheses,
not generally when matching rule patterns: a lambda-headed pattern may
intentionally constrain matching. -/
partial def compact? (e : Expr) : MetaM (Option Expr) := do
  unless e.isLambda do return none
  let t := e.eta
  if t == e then return none
  let t ← betaHead t
  if t.isLambda then withIncRecDepth (compact? t)
  else return some t

/-- Unify parameters of a rule after `predHead`. For family predicates,
match the index type and point application, then unify remaining arguments
(with a retry using `help`, typically instance synthesis). `.instances`
transparency in ordinary rich rule application. Not exhaustive,
particularly for higher-order and dependent unification. -/
def unify (out goal : Expr) (g? : Option Family) (help : MetaM Unit)
    (compact := false) : MetaM Bool := do
  if let some g := g? then
    unless out.getAppFn.constName? == some g.pred do return false
    let .app _ f := out | return false
    let pf ← instantiateMVars f
    unless ← isDefEq (← indexType pf) g.idx do return false
    let ok ← withLocalDeclD `i g.idx fun i => do
      let p ← betaHead (mkApp pf i)
      let p ← if compact then do pure <| (← compact? p).getD p else pure p
      matchPoint p (g.point.instantiate1 i)
    unless ok do return false

    let ps := out.appFn!.getAppArgs
    let ts := goal.appFn!.getAppArgs
    if ps.size != ts.size then return false
    let finish : MetaM Bool := do
      for a in ps, b in ts do
        unless ← isDefEq a b do return false
      isDefEq out goal
    let saved ← saveState
    if ← finish then return true
    saved.restore
    help
    return ← finish
  isDefEq out goal

/-- Metas applied to a rule's proof. -/
structure Raw where
  term : Expr
  args : Array (MVarId × BinderInfo)
  out : Expr
  deriving Inhabited

partial def Raw.start (db : Database) (h type : Expr) (args : Array (MVarId × BinderInfo) := #[]) : MetaM Raw :=
  withIncRecDepth do
    let type ← predHead db type
    let .forallE n d b bi := type | return ⟨h,args,type⟩
    let x ← mkFreshExprMVar d .natural n
    Raw.start db (mkApp h x) (b.instantiate1 x) (args.push (x.mvarId!,bi))

def rawLocal (db : Database) (h : Expr) : MetaM Raw := do
  -- Instantiate at the beginning; search runs at fresh depth to
  -- freeze outer metavariables as far as possible.
  Raw.start db h (← instantiateMVars (← inferType h))

def rawConst (db : Database) (n : Name) : MetaM Raw := do
  let h ← mkConstWithFreshMVarLevels n
  Raw.start db h (← inferType h)

/-- Opportunistically synthesize implicit instance arguments. -/
def Raw.help (r : Raw) : MetaM Unit := do
  for (x,bi) in r.args do
    if bi.isInstImplicit && !(← x.isAssigned) then
      discard <| observing? do
        let ty ← instantiateMVars (← x.getType)
        let .some v ← trySynthInstance ty | failure
        unless ← isDefEq (.mvar x) v do failure

/-- Unify one premise with an actual local fact. Local fact is bare, no binders here. -/
def Raw.set (r : Raw) (db : Database) (premise : Nat) (h : Expr) : MetaM Bool := do
  let some (x,_) := r.args[premise]? | return false
  let type ← predHead db (← instantiateMVars (← inferType h))
  unless ← unify (← predHead db (← x.getType)) type (← family? db type) r.help do return false
  isDefEq (.mvar x) h

/-- Lambda over all outstanding proof premises, otherwise ground
(outer metavars left as-is). -/
structure Plan where
  term : Expr
  arity : Nat := 0

export LegalMeta (freeze)

/-- Solve instance slots; do not ask recursively for these. -/
def Raw.instances (r : Raw) : MetaM Unit := do
  for (x,bi) in r.args do
    if bi.isInstImplicit && !(← x.isAssigned) then
      let ty ← instantiateMVars (← x.getType)
      let .some v ← trySynthInstance ty | throwError "instance not found:{indentExpr ty}"
      unless ← isDefEq (.mvar x) v do throwError "instance failure:{indentExpr ty}"

/-- Abstract all remaining rule slots explicitly. Require they are
premises, in dependency order. -/
def Raw.close (r : Raw) : MetaM Plan := do
  let mut xs := #[]
  let mut ds := #[]
  for (x,_) in r.args do
    unless ← x.isAssigned do
      let ty ← instantiateMVars (← x.getType)
      unless ← isProp ty do throwError "unresolved parameter {mkMVar x} of type {ty}"
      ds := ds.push (ty.abstract xs)
      xs := xs.push (.mvar x)
  let p ← instantiateMVars r.term
  let proof := ds.foldr (mkLambda `h .default) (p.abstract xs)
  return ⟨← freeze proof,xs.size⟩
