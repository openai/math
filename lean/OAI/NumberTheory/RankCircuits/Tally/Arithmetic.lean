module

public import OAI.NumberTheory.RankCircuits.Tally.Pre
public import OAI.NumberTheory.RankCircuits.Tally.NSA
public import OAI.NumberTheory.RankCircuits.Cash.NSA

public meta section

namespace OAI.NumberTheory.RankCircuits.Tally

open Lean Meta Elab Tactic
open Parser.Tactic (optConfig)

/-- `cash` with tally-preprocessing of inputs and target.
Options also `-products` (don't distribute summands), `-sort`, `-square`,
`+side` (return side conditions), `+prob` (assume unit mass). -/
scoped syntax (name := tallyCash) &"tally_cash" optConfig (ppSpace &"only")?
  (" [" term,* "]")? (colGt " unfold" " [" ident,* "]")? (colGt &" over " term:max)? : tactic

/-- `trop` with tally-preprocessing of inputs and target.
Additional options as in `tally_cash`. -/
scoped syntax (name := tallyTrop) &"tally_trop" optConfig
  (ppSpace &"over" ppSpace term:max)? (ppSpace &"only")? (" [" term,* "]")?
  (colGt " unfold" " [" ident,* "]")? : tactic

/-- `rtrop` with tally-preprocessing of inputs and target.
Additional options as in `tally_cash`. -/
scoped syntax (name := tallyRTrop) &"tally_rtrop" optConfig
  (ppSpace &"only")? (" [" term,* "]")? (colGt " unfold" " [" ident,* "]")? : tactic

namespace Engine.Pre

structure CashConfig extends Cash.Config, Options where

structure TropConfig extends toTropic : Tropic.Config, Options where

declare_config_elab elabCash CashConfig
declare_config_elab elabTrop TropConfig

@[tactic tallyCash]
def evalCash : Tactic
  | `(tactic| tally_cash $cfg:optConfig $[only%$o]? $[[$args,*]]?
              $[unfold [$us,*]]? $[over $k]?) =>
    withMainContext do
      let g ← getMainGoal
      let cfg ← elabCash cfg
      let k ← k.mapM elabField
      let us ← Cash.resolveUnfold (us.map (·.getElems) |>.getD #[])
      let solver : Solver := fun goal input =>
        Cash.proveMeta goal cfg.toConfig input false (us.insert ``moderateRes) k
      finish g solver cfg.toOptions { zetaDelta := cfg.zeta, «unfold» := us }
        (args.map (·.getElems) |>.getD #[]) o.isNone
  | _ => throwUnsupportedSyntax

def runTrop (cfg : Syntax) (hook : Tropic.Parse.Hook) (k : Option Term) (auto : Bool)
    (args : Array Term) (unfoldIds : Array Ident) : TacticM Unit :=
  withMainContext do
    let g ← getMainGoal
    let cfg ← elabTrop cfg
    let k ← k.mapM elabField
    let us ← Cash.resolveUnfold unfoldIds
    let solver : Solver := fun goal input =>
      withNewMCtxDepth <| Tropic.proveMeta hook cfg.toTropic false goal k input
    finish g solver cfg.toOptions { zetaDelta := cfg.zetaDelta, «unfold» := us } args auto

@[tactic tallyTrop]
def evalTrop : Tactic
  | `(tactic| tally_trop $cfg:optConfig $[over $k]? $[only%$o]? $[[$args,*]]? $[unfold [$us,*]]?) =>
    runTrop cfg {} k o.isNone
      (args.map (·.getElems) |>.getD #[]) (us.map (·.getElems) |>.getD #[])
  | _ => throwUnsupportedSyntax

@[tactic tallyRTrop]
def evalRTrop : Tactic
  | `(tactic| tally_rtrop $cfg:optConfig $[only%$o]? $[[$args,*]]? $[unfold [$us,*]]?) => do
    runTrop cfg NSA.RTrop.hook (some (← `(NSA.Hy Real))) o.isNone
      (args.map (·.getElems) |>.getD #[]) (us.map (·.getElems) |>.getD #[])
  | _ => throwUnsupportedSyntax

end Engine.Pre
end OAI.NumberTheory.RankCircuits.Tally
