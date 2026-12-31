module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.ExtendedDegreeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.LabelAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee.ApogeeFacts
import OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee.LampNatural

/-! # Assembly for the slot transform, including pre-EC completion -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee

open ArithmeticIntersections Arith

public theorem proves [TransformAPI] [KernelAPI] [OptimizationAPI] [Jet.ExtendedDegreeAPI]
    [BasedLifts] [BasedTestAPI] [BasedUniqueAPI] [Resolutions] [TapeMap.LabelAPI] : API where
  apogee h := facts ⟨h.toSetup.extendedDegreeLaws h.full,h.slots.ambient,h,h.covered⟩
  natural hm car _ _ _ _ _ _ _ _ _ h h' v _ he _ _ a b :=
    square car h h' (TapeMap.LabelAPI.map hm h.tape h.label).kernel
      h.slots.ambient.valid.infinite v he a b

end OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee
