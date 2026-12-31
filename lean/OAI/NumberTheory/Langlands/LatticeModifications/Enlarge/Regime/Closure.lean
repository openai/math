module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Regime.Origin
import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Regime.ComponentProof
import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Regime.EscapeProof
import OAI.NumberTheory.Langlands.Law.CoreClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CompassAPI.CompassClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RichAPI.RichClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodModelClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitRetAPI.LimitRetClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralEchoAPI.NeutralClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.SpecAPI.Deliver
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI.DiagonalClosure

/-! # Closures (escaped passive regime) -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Regime

open ArithmeticIntersections Arith

public theorem ComponentAPI.proved : ComponentAPI := by
  exact @prove_component LimitsAPI.proved DiagonalAPI.proved

public theorem EscapeAPI.proved : EscapeAPI := by
  exact @prove_escape Law.portCriterion CompassAPI.proved RichAPI.proved GoodModelAPI.proved
    LimitRetAPI.proved NeutralEchoAPI.proved Map.SpecAPI.proved

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Regime
