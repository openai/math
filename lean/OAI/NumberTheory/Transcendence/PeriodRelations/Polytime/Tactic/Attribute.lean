module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Tactic.Rules
public meta import Lean.ScopedEnvExtension

/-! # `[pt_rule]`: (adapted from OAI.NumberTheory.Transcendence.Eff.Attr) rule database for pt -/

public meta section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Tactic

open Lean Meta

initialize
  registerTraceClass `PT
  registerTraceClass `PTMatch

initialize ruleExt : SimpleScopedEnvExtension Entry RuleTree ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := addRules
  }

def getRules : MetaM RuleTree :=
  return ruleExt.getState (← getEnv)

private def compileDecl (name : Name) (localAttr : Bool) (priority : Nat) : MetaM Entry := do
  let info ← getAsyncConstInfo name
  let sig := info.sig.get
  let rules ← compileRules
    { origin := .attributeRule name localAttr, priority, levels := sig.levelParams }
    sig.type (mkConst name (sig.levelParams.map Level.param))
  if rules.isEmpty then
    throwError "no indexable pt conclusions"
  return rules

private def addEffect (name : Name) (stx : Syntax) (kind : AttributeKind) : AttrM Unit := do
  let localAttr := kind == .local
  if !localAttr && ((← getEnv).getModuleIdxFor? name).isSome then
    throwAttrDeclInImportedModule `pt_rule name
  ensureAttrDeclIsPublic `pt_rule name kind
  let prio ← Attribute.Builtin.getPrio stx
  let exporting := !localAttr || (← getEnv).isExporting
  let rules ← withExporting (isExporting := exporting) <|
    (compileDecl name localAttr prio).run'
  ruleExt.add rules kind

initialize
  registerBuiltinAttribute {
    name := `pt_rule
    descr := "Rule for pt"
    applicationTime := .afterCompilation
    add := addEffect
  }

end OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Tactic
