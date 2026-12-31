module

public import OAI.NumberTheory.Langlands.Mix
import OAI.ArithmeticGeometry.Langlands.MixProof
import OAI.NumberTheory.Langlands.LatticeModifications.ScaleProof

/-! Unconditional closure signatures. -/

public section

namespace OAI.NumberTheory.Langlands

open ArithmeticGeometry.Langlands

theorem mixAPI.{u} [GenericKit.{u}] : MixAPI.{u} := by
  exact MixProof.api

theorem LatticeModifications.scaleScoreAPI : ScaleScoreAPI := by
  exact ScaleProof.api

end OAI.NumberTheory.Langlands
