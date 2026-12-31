module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Bureau
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Tiling
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.OreClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.SkatingProof
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.WhProof
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.DialLaw.CloseDial
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.CacheClosure
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.Flight.SkyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.HoodClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.IrisClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Recoil
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Rim
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.TileProof
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.ClosePack
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.RFClosure
import OAI.NumberTheory.Langlands.LatticeModifications.XP.ServiceClosure
import OAI.NumberTheory.Langlands.Probe.Closure

/-! # Wiring: WhAPI, BureauAPI, TileAPI -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

attribute [local instance]
  DayLaw.proved
  PIT.Forge.DialLaw.proved
  XP.haveService
  haveCastLaw
  haveCanvasLaw
  Oriel.irisAPI
  Oriel.hoodAPI
  Oriel.monocleAPI
  havePackLaw
  Flight.SkyAPI.proved
  sealLaw
  PIT.openWater
  Hold.api
  Oriel.oreLaw
  PIT.harborCore
  Test.rfLaw

theorem whAPI : WhAPI := by
  exact Oriel.whProof

theorem bureauAPI : BureauAPI := by
  let := Oriel.whAPI
  exact Oriel.bureauProof

theorem tileAPI : TileAPI := by
  let := Oriel.skatingProof
  let := Oriel.recoilProof
  let := Oriel.whAPI
  exact Oriel.tileProof

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
