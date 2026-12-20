module
public import OAI.NumberTheory.RankCircuits.NSA.Transfer

/-!
# Naming terms when using `standardize`
-/

public meta section
namespace OAI.NumberTheory.RankCircuits.NSA

open Lean Meta Elab Tactic

private def bindShadow (g : MVarId) (name tmp : Name) : MetaM MVarId :=
  g.withContext do
    let h ← getFVarFromUserName tmp
    let t ← instantiateMVars (← inferType h)
    let some (_,x,_) := t.eq? | throwError "Expected equality, got {t}"
    let g ← g.clear h.fvarId!
    if let .fvar id := x then
      if (← id.getUserName).eraseMacroScopes == `capture then
        return ← g.rename id name
    return (← (← g.define name (← inferType x) x).intro name).2

private def run (g : MVarId) (aliases : Array (Name × Expr)) (hyps : Array FVarId) :
    MetaM MVarId := g.withContext do
  let mut g := g
  let mut hs := #[]
  let mut names := #[]
  for (name,x) in aliases do
    if ← isProof x then
      let (h,g') ← g.note name x
      g := g'
      hs := hs.push h
    else
      let tmp ← mkFreshUserName `tmp
      let (h,g') ← g.note tmp (← mkEqRefl x)
      g := g'
      hs := hs.push h
      names := names.push (name,tmp)
  g ← TransferMeta.runStandardize g (hs ++ hyps) false
  for (name,tmp) in names do
    g ← bindShadow g name tmp
  return g

/-- Like `standardize`, also allowing naming shadows of additional terms.
`std_named [x := ..., y := ...] with h₁ h₂`, final with optional.

Each right-hand side elaborated standalone (no earlier aliases); should
be proof or internal data. Proofs add named hypotheses (like `with`).
Internal data: renames a `capture` variable if applicable; otherwise
introduces the name as a let alias. -/
scoped syntax (name := stdNamed) "std_named " "[" (ident " := " term),* "]"
    (" with" (ppSpace colGt ident)+)? : tactic

@[tactic stdNamed] def evalStdNamed : Tactic := fun stx => withMainContext do
  let aliases ← stx[2].getSepArgs.mapM fun a => do
    let x ← instantiateMVars (← elabTermEnsuringType a[2] none)
    if x.hasExprMVar then throwError "unresolved metavariables: {x}"
    pure (a[0].getId,x)
  let hs ← if stx[4].getNumArgs == 0 then pure #[] else
    stx[4][1].getArgs.mapM getFVarId
  liftMetaTactic fun g => return [← run g aliases hs]

end OAI.NumberTheory.RankCircuits.NSA
