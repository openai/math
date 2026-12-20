module

public import OAI.NumberTheory.RankCircuits.Tally.Focus
public import OAI.NumberTheory.RankCircuits.Tally.Atom
public import Mathlib.Order.Filter.Defs

public meta section

namespace OAI.NumberTheory.RankCircuits.Tally

open Lean Meta Elab Tactic
open Parser.Tactic (optConfig location)

/-- Pull occurrences of a linear sum (optionally specify `[op]`)
out of a goal `R lhs rhs`. Leaves a goal `∀ i, R ...` (`+ae`: along,
`+full`: along second variant).
Options `+right` for products, `+swap` for Fubini,
`+prob` to assume probability, `+normalize` divide constants by mass,
`+side` to return side conditions. -/
scoped syntax (name := focusTac) &"focus_sum" optConfig (ppSpace "[" term "]")? : tactic

/-- In goal or hypotheses `R lhs rhs` over a field, push linear sums inward.
Options `+square`, `-sort`, `-expand`, `-nested`, `+prob` to assume probability,
`+side` to return side conditions. -/
scoped syntax (name := atomTac) &"atom_sum" optConfig (location)? : tactic

/-- `summed[op] h`: lift a proof `∀ i, R ...` to the corresponding `R`
between sums (linear operator `op`). Also accepts membership or eventually
if supported by `Ascend`. -/
scoped syntax:max (name := summedTerm) "summed[" term "] " term:max : term

/-- `atomized% h`: push sums as `atom_sum` in a proof of `R lhs rhs`. -/
scoped syntax:max (name := atomTerm) "atomized% " term:max : term

/-- `pulled[op] x`: proof of `x = op ...` by pulling out the sum, as `focus_sum`. -/
scoped syntax:max (name := pulledTerm) "pulled[" term "] " term:max : term

/-- Single side-goal tactic extension point. Default: assumption. -/
scoped syntax (name := singleTac) &"tally_side" : tactic

/-- Batched side-goals tactic. Defaults to `tally_side` on each. -/
scoped syntax (name := batchTac) &"tally_batch" : tactic

declare_config_elab elabConfig Engine.Config

namespace Engine

@[tactic singleTac]
def singleFallback : Tactic := fun _ =>
  liftMetaTactic fun g => g.withContext do
    if ← withReducibleAndInstances <| g.assumptionCore then return []
    throwError "failed tally side condition (`+side` to expose):{indentExpr (← g.getType)}"

def solveSingles : TacticM Unit := do
  let tac ← `(tactic| tally_side)
  let mut out := #[]
  for g in ← getUnsolvedGoals do
    unless ← g.isAssigned do
      for g' in ← evalTacticAt tac g do
        out := out.push g'
  setGoals out.toList

@[tactic batchTac]
def batchFallback : Tactic := fun _ => solveSingles

/-- Solve a batch of tally side goals from a fixed context.
Launches `tally_batch`. -/
def solveSides (side : Array MVarId) : TermElabM Unit :=
  Term.withoutTacticIncrementality true <| Term.withoutErrToSorry do
    let gs ← side.toList.filterM fun g => return !(← g.isAssigned)
    let some g := gs.head? | return
    let rest ← Tactic.run g <| withoutRecover <| Term.withSynthesize do
      setGoals gs
      evalTactic (← `(tactic| tally_batch))
    for h in gs ++ rest do
      unless ← h.isAssigned do
        h.withContext do throwError "unsolved goal in tally discharger:{indentExpr (← h.getType)}"

/-! ## Relations -/

structure Rel where
  R : Expr
  lhs : Expr
  rhs : Expr

def asRel? (p : Expr) : MetaM (Option Rel) := do
  let .app (.app R lhs) rhs ← head p | return none
  return some { R, lhs, rhs }

def Rel.parse (p : Expr) : MetaM Rel := do
  let some r ← asRel? (← settled p) |
    throwError "tally expected a binary relation:{indentExpr p}"
  return r

def Rel.expect (r : Rel) (s : Scalars) : MetaM Unit := do
  unless ← hasType r.R s.relType do
    throwError "tally expected a relation on {s.K}:{indentExpr r.R}"

def Rel.getScalars (r : Rel) : MetaM Scalars := do
  let .forallE _ K .. ← withReducibleAndInstances <| whnf (← inferType r.R)
    | throwError "tally couldn't determine field from:{indentExpr r.R}"
  let s ← Scalars.load K
  r.expect s
  return s

def completeTerm (stx : Syntax) : TermElabM Expr :=
  Term.withoutErrToSorry do
    let e ← Term.withSynthesize <| Term.elabTerm stx none
    settled e

def elabOp (stx : Syntax) (s : Scalars) (i? : Option Expr := none) : TermElabM Expr :=
  Term.withoutErrToSorry do
    let i ←
      match i? with
      | some i => pure i
      | none => mkFreshExprMVar (mkSort (← mkFreshLevelMVar))
    let op ← Term.withSynthesize <| Term.elabTermEnsuringType stx (some (opType s.K i))
    discard <| settled i
    settled op

/-! ## Focus tactic -/

/-- Tactic helper: assign goal via the focus implication.
Relation `r` on `s` must represent `g`'s target, current local context `g`'s.
Returns main goal and side goals (not solved). -/
def applyFocus (g : MVarId) (r : Rel) (s : Scalars)
    (config : Config) (op? : Option Expr) : MetaM (MVarId × Array MVarId) := do
  let (imp, sides) ← run s config <| focus r.R r.lhs r.rhs op?
  let p ← mkFreshExprSyntheticOpaqueMVar imp.premise (← g.getTag)
  g.checkNotAssigned `focus_sum
  g.assign (mkApp imp.rule p)
  return (p.mvarId!, sides)

def commitGoals (config : Config) (main : MVarId) (sides : Array MVarId) :
    TacticM Unit := do
  if config.side then
    replaceMainGoal (main :: sides.toList)
  else
    solveSides sides
    replaceMainGoal [main]

@[tactic focusTac]
def evalFocusTac : Tactic
  | `(tactic| focus_sum $config:optConfig $[[$op:term]]?) =>
    withMainContext do
      let config ← elabConfig config
      let g ← getMainGoal
      let r ← Rel.parse (← g.getType)
      let s ← r.getScalars
      let op? ← op.mapM fun stx => elabOp stx s
      let (main,sides) ← applyFocus g r s config op?
      commitGoals config main sides
  | _ => throwUnsupportedSyntax

/-! ## Atom tactic -/

def rewriteRelation (r : Rel) : M Rewrite := do
  r.expect (← scalars)
  atomRelation r.R r.lhs r.rhs

def Rewrite.castProof (w : Rewrite) (h : Expr) : Expr :=
  if let some pf := w.pf? then
    mkApp4 (mkConst ``Eq.mp [Level.zero]) w.start w.stop pf h
  else mkExpectedPropHint h w.stop

def Rewrite.castGoal (w : Rewrite) (g : MVarId) : MetaM MVarId :=
  if let some pf := w.pf? then
    g.replaceTargetEq w.stop pf
  else g.replaceTargetDefEq w.stop

/-- Rewrite in hypotheses/goal over a common field, sharing tally
computation. `g` in current local context. -/
def atomAt (g : MVarId) (config : Config) (hs : Array FVarId) (target : Bool) :
    MetaM (MVarId × Array MVarId) := do
  let hyps ← hs.mapM fun h => do
    let d ← h.getDecl
    if d.isImplementationDetail then throwError "cannot atomize this hypothesis"
    return (h, ← Rel.parse d.type)
  let goal? ← if target then pure (some (← Rel.parse (← g.getType))) else pure none
  let some first := goal? <|> ((hyps[0]?).map (·.2))
    | throwError "specify locations for atom_sum"
  let ((gw?,new), sides) ← run (← first.getScalars) config do
    let gw? ← goal?.mapM rewriteRelation
    let new ← hyps.mapM fun (h,r) => do
      let w ← rewriteRelation r
      return ({ userName := (← h.getDecl).userName
                type := w.stop
                value := w.castProof (.fvar h) } : Hypothesis)
    return (gw?,new)
  let g ← match gw? with
    | some w => w.castGoal g
    | none => pure g
  let (_,g) ← g.assertHypotheses new
  return (← g.tryClearMany hs, sides)

@[tactic atomTac]
def evalAtomTac : Tactic
  | `(tactic| atom_sum $config:optConfig $[$loc:location]?) =>
    withMainContext do
      let cfg ← elabConfig config
      let loc := expandOptLocation (mkNullNode (loc.toArray.map (·.raw)))
      let .targets hyps target := loc
        | throwError "use explicit locations with atom_sum"
      let hs := (← getFVarIds hyps).toList.eraseDups.toArray
      let (main,sides) ← atomAt (← getMainGoal) cfg hs target
      commitGoals cfg main sides
  | _ => throwUnsupportedSyntax

/-! ## Terms -/

@[term_elab atomTerm]
def elabAtomTerm : Term.TermElab
  | `(atomized% $p), _ => do
    let h ← completeTerm p
    let r ← Rel.parse (← inferType h)
    let (w,sides) ← run (← r.getScalars) {} (rewriteRelation r)
    solveSides sides
    return w.castProof h
  | _, _ => throwUnsupportedSyntax

@[term_elab pulledTerm]
def elabPulled : Term.TermElab
  | `(pulled[$op] $e), _ => do
    let x ← completeTerm e
    let s ← Scalars.load (← inferType x)
    let o ← elabOp op s
    let (p,sides) ← run s {} do
      let t ← loadOp o
      let w := t.eq (← pull t x)
      return mkApp4 (mkConst ``Eq.symm [s.u.succ]) s.K w.start x (w.proof s)
    solveSides sides
    return p
  | _, _ => throwUnsupportedSyntax

/-- Read enough of a pointwise theorem to determine indexing type and
pointwise relation, and flag to try `Along`. `lhs` and `rhs` of relation
are bodies (open in the index). -/
def parsePremise? (p : Expr) : MetaM (Option (Expr × Rel × Bool)) := do
  let p ← head p
  if p.isAppOfArity ``Filter.Eventually 3 then
    let some r ← asRel? (mkApp (p.getArg! 1) (.bvar 0)) | return none
    return some (p.getArg! 0, r, true)
  if let .forallE _ i b _ := p then
    if let .forallE _ _ b' _ ← head b then
      if b'.hasLooseBVar 0 then return none
      let some r ← asRel? (b'.lowerLooseBVars 1 1) | return none
      return some (i,r,true)
    let some r ← asRel? b | return none
    return some (i,r,false)
  return none

@[term_elab summedTerm]
def elabSummed : Term.TermElab
  | `(summed[$op] $p), _ => do
    let h ← completeTerm p
    let type ← settled (← inferType h)
    let some (i,r,along) ← parsePremise? type |
      throwError "summed: expected pointwise relation proof, got{indentExpr type}"
    if r.R.hasLooseBVars then throwError "relation depends on index"
    let s ← r.getScalars
    let o ← elabOp op s (some i)
    let full := if (← head type).isAppOf ``Filter.Eventually then none else some false
    let (imp,sides) ← run s {} do
      let t ← loadOp o
      unless ← withTransparency .default <| isDefEq i t.i do
        throwError "summed: operator index mismatch"
      ascend t r.R (← t.selfCert r.lhs) (← t.selfCert r.rhs) along full
    unless ← withTransparency .default <| isDefEq type imp.premise do
      throwError "summed: expected proof of{indentExpr imp.premise}\ngot{indentExpr type}"
    solveSides sides
    return mkExpectedPropHint (mkApp imp.rule h) imp.conclusion
  | _, _ => throwUnsupportedSyntax

end Engine
end OAI.NumberTheory.RankCircuits.Tally
