module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.RimLaw.Rim
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Orb.Beam
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.IrisClosure
import OAI.NumberTheory.Langlands.LatticeModifications.ClosePack
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.LatticeModifications.XP.ServiceClosure
import OAI.NumberTheory.Langlands.Probe.Closure

/-! # Wiring: RimLaw -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

attribute [local instance]
  havePackLaw
  Oriel.monocleAPI
  Oriel.irisAPI
  XP.haveService
  Lab.BookLaw.proved
  sealLaw
  Price.InitialAPI.proved

theorem rimLaw : RimLaw := by
  exact Pair.Illum.Orb.rimLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
