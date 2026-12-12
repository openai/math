module

public import OAI.NumberTheory.Transcendence.Deep.Frob.Assembly
public import OAI.NumberTheory.Transcendence.Deep.Frob.RelayEval
public import OAI.NumberTheory.Transcendence.Deep.Frob.Purity

/-! Assembly of the absolute crystalline consequence package and its
integrality companion. -/

public section
namespace OAI.NumberTheory.Transcendence.Deep.PP

open Crys Weil LogFam Geo

theorem assemblyStep_absolute
    [Tray.Poincare.{0}] [PM.Primitive.{0, 0}]
    [AdicSpec] [EvalFacts] [DRComparison] [CPurity] :
    ModelAbsolute :=
  fun pp _ => ⟨comparisonOp, Integral.absolute (Relay.integral pp) comparisonOp_multiplicative,
    comparisonOp_multiplicative⟩

theorem assemblyStep_honest [Tray.Poincare.{0}] [PM.Primitive.{0, 0}] :
    ModelHonest :=
  fun pp _ => Relay.honest pp

end OAI.NumberTheory.Transcendence.Deep.PP
