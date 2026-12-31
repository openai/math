module

public import OAI.NumberTheory.Langlands.LatticeModifications.Airport
import OAI.NumberTheory.Langlands.LatticeModifications.AirportProof.AirportAssemble
import OAI.NumberTheory.Langlands.Low.RoadClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.WindowLaw.WindowClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalAPI.ReversalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopeTensor.EvalProfileTensor
import OAI.ArithmeticGeometry.Langlands.WindowDescentAPI.WindowClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PortableRepairAPI.RepairClosure
import OAI.NumberTheory.Langlands.Serre.AbelClosure
import OAI.NumberTheory.Langlands.LawProof
import OAI.NumberTheory.Langlands.WindowProof
import OAI.NumberTheory.Langlands.RepeatRealizationProof

/-! Activate airports. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open ArithmeticGeometry.Langlands

open ArithmeticIntersections Arith

theorem airportAPI [GenericKit.{0}] : AirportAPI := by
  let := Low.road
  let := Ocarina.WindowLaw.proved
  let := ReversalAPI.proved
  let := EvalSimplex.proved
  let : ∀ R : Arith, SlopeTensor R := fun _ => SlopeTensor.proved _
  let := WindowDescentAPI.proved
  let := PortableRepairAPI.proved
  let := repeatRealizationKit.{0}
  exact AirportProof.assemble

end OAI.NumberTheory.Langlands.LatticeModifications
