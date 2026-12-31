module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pins.Banner
import OAI.Probability.Langlands.Amal.TensorLawAPI.LawClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Pins.Raise
import OAI.NumberTheory.Langlands.AmpBuild
import OAI.ArithmeticGeometry.Langlands.ReampClosure
import OAI.NumberTheory.Langlands.Slots.SlotsPack
import OAI.Logic.Langlands.RealizationClosure
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.Transverse.Closure
import OAI.CategoryTheory.Langlands.DenseClosure
import OAI.NumberTheory.Langlands.WireRealizationProof

/-! From supply to colored stock. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pins

open ArithmeticGeometry.Langlands CategoryTheory.Langlands

attribute [local instance]
  tensorRealization hasWireRealizations Transverse.approxAPI
  Slots.kit reamp ampSolo

public theorem BannerAPI.proved : BannerAPI := by
  exact bannerAPI_of

end OAI.NumberTheory.Langlands.LatticeModifications.Pins
