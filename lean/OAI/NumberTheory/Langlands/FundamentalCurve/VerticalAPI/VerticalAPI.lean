module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalVerticalAPI
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.FundamentalCurve.VerticalProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedUniqueAPI.UniqueClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RelClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLifts.LiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TestClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.DanceFloorAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.SeatedAPI.SeatedAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.ActionAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.SetupPricesAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.PennantAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.ParadeAPI.ParadeAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.ParadeLiftAPI.ParadeLiftAPI

/-! # Renewal closure: VerticalAPI -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open ED

public theorem VerticalAPI.proof [Division] [Division.Laws] [PencilExtension.{0}] : VerticalAPI := by
  let := BasedUniqueAPI.proved
  let := RelAPI.proof
  let := BasedLifts.proved
  let := BasedTestAPI.proved
  let := DanceFloorAPI.proof
  let := SeatedAPI.proof
  let := heightAPI
  let := SetupPricesAPI.proof
  let := PennantAPI.proof
  let := ParadeAPI.proof
  let := ParadeLiftAPI.proof
  exact VerticalAPI.complete

end OAI.NumberTheory.Langlands.FundamentalCurve
