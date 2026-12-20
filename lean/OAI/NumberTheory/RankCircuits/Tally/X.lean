module

public import OAI.NumberTheory.RankCircuits.Tally.Arithmetic
public import OAI.NumberTheory.RankCircuits.Cash.L.NSA
public import OAI.NumberTheory.RankCircuits.XTrop.Residue

public meta section

namespace OAI.NumberTheory.RankCircuits.Tally

open Lean Meta Elab Tactic
open Parser.Tactic (optConfig)

/-- `lcash` with tally-preprocessing of inputs and target.
Options also `-products` (don't distribute summands), `-sort`, `-square`,
`+side` (return side conditions), `+prob` (assume unit mass). -/
scoped syntax (name := tallyLCash) &"tally_lcash" optConfig (ppSpace &"only")?
  (" [" term,* "]")? (colGt " unfold" " [" ident,* "]")? (colGt &" over " term:max)? : tactic

/-- `xtrop` with tally-preprocessing of inputs and target.
Additional options as in `tally_lcash`. -/
scoped syntax (name := tallyXTrop) &"tally_xtrop" optConfig
  (ppSpace &"over" ppSpace term:max)? (ppSpace &"only")? (" [" term,* "]")?
  (colGt " unfold" " [" ident,* "]")? : tactic

/-- `xrtrop` with tally-preprocessing of inputs and target.
Additional options as in `tally_lcash`. -/
scoped syntax (name := tallyXRTrop) &"tally_xrtrop" optConfig
  (ppSpace &"only")? (" [" term,* "]")? (colGt " unfold" " [" ident,* "]")? : tactic

namespace Engine.Pre

structure LCashConfig extends Cash.L.Config, Options where

structure XTropConfig extends toXTropic : Tropic.X.Config, Options where

declare_config_elab elabLCash LCashConfig
declare_config_elab elabXTrop XTropConfig

@[tactic tallyLCash]
def evalLCash : Tactic
  | `(tactic| tally_lcash $cfg:optConfig $[only%$o]? $[[$args,*]]?
              $[unfold [$us,*]]? $[over $k]?) =>
    withMainContext do
      let g ← getMainGoal
      let cfg ← elabLCash cfg
      let k ← k.mapM elabField
      let us ← Cash.resolveUnfold (us.map (·.getElems) |>.getD #[])
      let solver : Solver := fun goal input =>
        Cash.L.proveMeta goal cfg.toConfig input false (us.insert ``moderateRes) k
      finish g solver cfg.toOptions { zetaDelta := cfg.zeta, «unfold» := us }
        (args.map (·.getElems) |>.getD #[]) o.isNone
  | _ => throwUnsupportedSyntax

def runXTrop (cfg : Syntax) (hook : Tropic.X.Hook) (k : Option Term) (auto : Bool)
    (args : Array Term) (unfoldIds : Array Ident) : TacticM Unit :=
  withMainContext do
    let g ← getMainGoal
    let cfg ← elabXTrop cfg
    let k ← k.mapM elabField
    let us ← Cash.resolveUnfold unfoldIds
    let solver : Solver := fun goal input =>
      withNewMCtxDepth <| Tropic.X.proveMeta hook cfg.toXTropic false goal k input us
    finish g solver cfg.toOptions { zetaDelta := cfg.zetaDelta, «unfold» := us } args auto

@[tactic tallyXTrop]
def evalXTrop : Tactic
  | `(tactic| tally_xtrop $cfg:optConfig $[over $k]? $[only%$o]? $[[$args,*]]? $[unfold [$us,*]]?) =>
    runXTrop cfg {} k o.isNone
      (args.map (·.getElems) |>.getD #[]) (us.map (·.getElems) |>.getD #[])
  | _ => throwUnsupportedSyntax

@[tactic tallyXRTrop]
def evalXRTrop : Tactic
  | `(tactic| tally_xrtrop $cfg:optConfig $[only%$o]? $[[$args,*]]? $[unfold [$us,*]]?) => do
    runXTrop cfg NSA.XRTrop.hook (some (← `(NSA.Hy Real))) o.isNone
      (args.map (·.getElems) |>.getD #[]) (us.map (·.getElems) |>.getD #[])
  | _ => throwUnsupportedSyntax

end Engine.Pre
end OAI.NumberTheory.RankCircuits.Tally
