module

public import OAI.NumberTheory.Langlands.LatticeModifications.Third.Saturation
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.LatticeModifications.Perennial
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.SweepLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Third.Economy
import OAI.NumberTheory.Langlands.LatticeModifications.BoxesClosure
import OAI.NumberTheory.Langlands.LatticeModifications.FleetRank
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.VitalClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.TollBridgeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.RadiantClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Reservoir
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.CitrusClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseBox.ShelfClosure

/-! Activation as in `../Closure/SonataClosure`, `../Closure/WinningsClosure`. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Third

public theorem economy [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
    {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes} {f : Fleet R p}
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    (rig : f.Rigorous) (sweep : f.SweepLaw.{0}) (hs : S.Strong p) (l : S.Scope p) :
    Saturation f l FieldSetup.Scope.Quake.InSeason := by
  open scoped AG.Concrete Concrete in
    intro _ _ _ _ _ j
    have : Wall.Reservoir.wellspring.full.NeBot := Wall.Reservoir.wellspring_neBot
    obtain ⟨r, fits, rad⟩ := (Wall.Reservoir.wellspring.fits.and Closure.radiant).exists
    let := Campaign.warrantLaw_supply.{0,0}
    exact saturation (fun e => rig.rankLaw e.has) (rig.radio sweep l)
      (Closure.vital rig sweep hs l)
      (Closure.citrus_basic r fits.toFlows) rad (CloseBox.shelfLaw₀ rig sweep hs l) j

end OAI.NumberTheory.Langlands.LatticeModifications.Third
