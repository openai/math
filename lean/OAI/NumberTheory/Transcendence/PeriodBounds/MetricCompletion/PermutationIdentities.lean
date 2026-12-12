module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.PermutationTrace
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.PointedUltralimit
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.DoublingSystem

/-!
# Checking pure permutation gate identities

Front-end to `hatch!` (see D.HatchTrace), for a wider input syntax.
Targeted at nested gate structures, e.g. circuits of Reels over Condensers
over Deck taking structural gates and pointwise-permutation gates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Lean Meta Elab Tactic
open OAI.NumberTheory.Transcendence.Schanuel.Circuit

meta section

partial def focusHatch (g : Expr) : MetaM Expr := withIncRecDepth do
  let g ← whnfCore g
  if g.isAppOf ``AdmissibleGate.perm then return g
  let nargs : Option Nat :=
    match g.getAppFn.constName? with
    | some ``GateSystem.seq | some ``GateSystem.par => some 2
    | some ``GateSystem.invG => some 1
    | some ``GateSystem.idG | some ``GateSystem.leftG | some ``GateSystem.rightG
    | some ``GateSystem.swapG | some ``GateSystem.assocG => some 0
    | _ => none
  if let some n := nargs then
    let args := g.getAppArgs
    let some r := args[0]? | throwError "expected a gate"
    if (← whnf r).isAppOf ``Safe then
      return mkAppN (g.getBoundedAppFn n) (← (args.extract (args.size - n)).mapM focusHatch)
  let some g ← unfoldDefinition? g
    | throwError "could not uncover hatch circuit: {g}"
  focusHatch g

/-- Unfold towards the Safe permutation circuit syntax. -/
scoped elab &"focus_hatch" : tactic => liftMetaTactic1 fun m => m.withContext do
  let some (_, g, h) := (← instantiateMVars (← m.getType)).eq?
    | throwError "expected gate equality"
  let t ← mkEq (← focusHatch g) (← focusHatch h)
  check t
  m.change t

/-- At gate equality (Reel), reduce to hatch equality at all indices, unfold,
and run hatch!. Names a Reel level and a WireLimit index. Use also at a
WireLimit gate equality with just one name. Intended syntax as above; gate
terms should have no metavars and projection/head reductions should lead to
the evident GateSystem syntax over Safe. -/
scoped macro &"sea_gate " "(" i:ident ", " j:ident ")" : tactic =>
  `(tactic| (apply Reel.Arrow.ext; intro $i:ident; apply WireLimit.Arrow.ext;
                 intro $j:ident; focus_hatch; hatch!))
scoped macro &"sea_gate " j:ident : tactic =>
  `(tactic| (apply WireLimit.Arrow.ext; intro $j:ident; focus_hatch; hatch!))

end

end OAI.NumberTheory.Transcendence.PeriodBounds
