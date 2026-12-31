module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HeightHeightSlot
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.FundamentalCurve.HeightSlotProof
import OAI.NumberTheory.Langlands.FundamentalCurve.ActionAPI
import OAI.NumberTheory.Langlands.ED.Mix.HeightClosureKernelAPI
import OAI.NumberTheory.Langlands.ED.Mix.ExactKernelAPI.ExactKernelProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI.Optimizers
import OAI.NumberTheory.Langlands.FundamentalCurve.SlotJetAPI

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

open ED

public theorem heightSlotAPI [Division] [Division.Laws] [PencilExtension.{0}] :
    HeightSlotAPI := by
  let := heightAPI
  let := Mix.kernelAPI
  let := Mix.ExactKernelAPI.proved
  let := OptimizationAPI.proved
  let := SlotJetAPI.proved
  exact HeightSlotAPI.of_kernel

end OAI.NumberTheory.Langlands.FundamentalCurve
