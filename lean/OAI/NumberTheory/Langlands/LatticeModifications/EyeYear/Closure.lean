module

public import OAI.NumberTheory.Langlands.LatticeModifications.EyeYear.Table
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.OreClosure
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.EyeYear.AtlasProof
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.HoodClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.IrisClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.SpectrumClosure
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.XP.ServiceClosure

/-! # Wiring: Atlas -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.EyeYear

attribute [local instance]
  PIT.openWater
  PIT.harborCore
  DayLaw.proved
  haveCastLaw
  haveCanvasLaw
  Oriel.whAPI
  Oriel.spectrum
  XP.haveService
  Oriel.monocleAPI
  Oriel.hoodAPI
  Oriel.oreLaw

theorem atlas : Atlas := by
  exact EyeYear.atlasProof

end OAI.NumberTheory.Langlands.LatticeModifications.EyeYear
