module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.PayAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.VigilAPI
import OAI.NumberTheory.Langlands.LatticeModifications.VigilAPI.Fuse
import OAI.NumberTheory.Langlands.DG.DeepClose
import OAI.NumberTheory.Langlands.LatticeModifications.Test.PowerSupplyClosure
import OAI.NumberTheory.Langlands.Probe.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.ClosePush
import OAI.NumberTheory.Langlands.LatticeModifications.Test.PricingClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseMint
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.AngleClose
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.BerthClose
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.ServiceClose
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose

namespace OAI.NumberTheory.Langlands.LatticeModifications

attribute [local instance]
  DG.roofLaw
  Test.powerSupply
  haveCanvasLaw
  haveCastLaw
  havePushLaw
  Test.tariffLaw
  haveCoinLaw
  Teller.Close.angle
  Teller.Close.berth
  Teller.Close.deposit
  Price.InitialAPI.proved
  Lab.BookLaw.proved
  sealLaw

public theorem VigilAPI.done : VigilAPI := by
  exact VigilAPI.fuse.1

public theorem Wall.Counter.PayAPI.done : Wall.Counter.PayAPI := by
  exact VigilAPI.fuse.2

end OAI.NumberTheory.Langlands.LatticeModifications
