module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kettle.Fridge
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.SweepLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.Velocity
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Resolution

import OAI.NumberTheory.Langlands.LatticeModifications.Kettle.Winter
import OAI.NumberTheory.Langlands.LatticeModifications.Kettle.Snow
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.RawTile
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quorum
import OAI.NumberTheory.Langlands.LatticeModifications.CloseBox.ShelfClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.VitalClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.TollBridgeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BakeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Canteen.RecipeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.CitrusClosure
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rate
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Reservoir
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Bed
import OAI.NumberTheory.Langlands.AG.Concrete.HeightBaseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SealPump
import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.OrbitClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.CourtyardClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure

import OAI.NumberTheory.Langlands.LatticeModifications.Closure.RadiantClosure

/-!
## Closure for Kettle

Physical activations through the toll and wake APIs.
Geometry through census and calibrated crown APIs.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Closure

open Kettle
open Link Campaign Wall AG
open scoped AG.Concrete LatticeModifications.Concrete
attribute [local instance] Shape.rateAPI_closed Shape.bedAPI_closed
attribute [local instance] Canteen.recipeLaw bakeAPI pumpAPI
attribute [local instance_reducible] Roster.duo

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    [GenericKit.{0}] [vel : VelocityKit.{0}] [Serre.Available.{0}]
    {N : LabelKit} {R : RateAtlas N} {f : Fleet R p}

include vel

theorem fridge (rig : f.Rigorous) (sw : f.SweepLaw.{0})
    (hs : S.Strong p) (l : S.Scope p) : Fridge f l := by
  intro L h fan
  have := Reservoir.wellspring_neBot
  have := haveLocale
  obtain ⟨r, fit, rc⟩ := (Reservoir.wellspring.fits.and radiant).exists
  have : WarrantLaw.{0,0} := Campaign.warrantLaw_supply
  have ice : IceLaw f l r.citrus :=
    winter (vital rig sw hs l) (CloseBox.shelfLawDivided rig sw h.panels hs l) rc
  have cold : Cold f h :=
    cold (citrus_basic r fit.toFlows) r.flowsInto_citrus fit
      (l.trace_average _) ice h

  exact dessert cold (l.trace_average _) (h.shape.plain_via_court) fan

end OAI.NumberTheory.Langlands.LatticeModifications.Closure
