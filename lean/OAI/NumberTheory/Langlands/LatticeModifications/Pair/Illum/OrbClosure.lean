module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.OrbAPI
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.CoreLaw.CoreClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Orb.Beam
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.IrisClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.GridAPI.PlateClosure
import OAI.NumberTheory.Langlands.LatticeModifications.ClosePack
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.LatticeModifications.XP.ServiceClosure
import OAI.NumberTheory.Langlands.Probe.Closure

/-! # Wiring: OrbAPI -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

attribute [local instance]
  Pair.Illum.CoreLaw.proved
  Pair.GridAPI.proved
  havePackLaw
  Oriel.monocleAPI
  Oriel.irisAPI
  XP.haveService
  Lab.BookLaw.proved
  sealLaw
  Price.InitialAPI.proved

theorem orbAPI : OrbAPI := by
  exact Pair.Illum.Orb.orbAPI

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
