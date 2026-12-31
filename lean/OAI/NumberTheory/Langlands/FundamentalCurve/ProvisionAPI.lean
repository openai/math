module

public import OAI.NumberTheory.Langlands.Provision
import OAI.NumberTheory.Langlands.FundamentalCurve.Fair.AtSlotProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleOptimization
import OAI.NumberTheory.Langlands.FundamentalCurve.SetupPricesAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.SlotMoverAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup
import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI.Optimizers
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReflectionClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Resolutions.ResolutionClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RegularResolutionAPI.RegularClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLifts.LiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TestClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedUniqueAPI.UniqueClosure

/-! # Renewal closure: ProvisionAPI -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

public theorem ProvisionAPI.proof : ProvisionAPI := by
  let := SetupPricesAPI.proof
  let := SlotMoverAPI.proved
  let := Jet.SetupAPI.proved
  let := OptimizationAPI.proved
  let := ReflectionAPI.proved
  let := Resolutions.proved
  let := RegularResolutionAPI.proved
  let := BasedLifts.proved
  let := BasedTestAPI.proved
  let := BasedUniqueAPI.proved
  refine ⟨?_⟩
  intro G _ _ _ _ _ L R P t _ l m h c f
  let := h.ambient
  have opt : m.sample.OptimizerLaws := h.setup.good.optimizerLaws
  have v : (m.horiz c).Good c := opt.D_regular.horiz_good c f
  exact {
    toFair := h
    form := f
    optimizer := opt
    regular := opt.D_regular
    horiz := v
    compatible :=
      letI := v.coherent
      ReflectionAPI.compatible v.strong
    translate := opt.D_scales.translate v.toValid
    prices := h.prices
    setup := h.setup
    facts := h.slotFacts f
    hor := h.hor f
    stage := h.stageSlots f
    ok := h.ok f
    gok := h.gok f
    jet := h.hasJet f
    mover := h.hasMover f }

end OAI.NumberTheory.Langlands.FundamentalCurve
