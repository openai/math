module

public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Boarding
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.SweepLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Ride.RideShelf
import OAI.NumberTheory.Langlands.LatticeModifications.BoxesClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseBox.ShelfClosure

/-! # Bases from saturation -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Worth

variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {F : Type} [Field F] [NumberField F]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes} {H : Fleet R p}
  {S : FieldSetup F}

theorem haveBases (rig : H.Rigorous) (sweep : H.SweepLaw.{0})
    (dim : 0 < S.clock.totalDim) (hs : S.Strong p) (l : S.Scope p) :
    Bases H l := by
  exact fun d => d.base (rig.boxLaw sweep) (CloseBox.shelfLaw rig sweep dim hs l)

end OAI.NumberTheory.Langlands.LatticeModifications.Worth
