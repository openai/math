module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.HeightConclusion.TowerConclusion
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.HeightSetup.TowerConclusionProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.HeightClosureTowerSetup
import OAI.NumberTheory.Langlands.FundamentalCurve.ActionAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Resolutions.ResolutionClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLifts.LiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedUniqueAPI.UniqueClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TestClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections

open ED

public theorem heightConclusion [Division] [Division.Laws] [PencilExtension.{0}]
    {B : Base} [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid] :
    T.HeightConclusion := by
  let := Arith.BasedTestAPI.proved
  let := heightAPI
  let := Arith.Resolutions.proved
  let := Arith.BasedLifts.proved
  let := Arith.BasedUniqueAPI.proved
  exact T.heightSetup_proved.conclusion

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
