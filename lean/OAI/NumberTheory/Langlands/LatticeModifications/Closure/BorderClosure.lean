module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ingress.Border
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.SweepLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Resolution
public import OAI.NumberTheory.Langlands.LatticeModifications.Emblem
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Citrus
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Wellspring
import OAI.NumberTheory.Langlands.LatticeModifications.Ingress.StillWater
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.GateClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.RadiantClosure
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.VitalClosure
import OAI.NumberTheory.Langlands.LatticeModifications.FleetRank
import OAI.NumberTheory.Langlands.BT.CAT

/-! Border at the generic reservoir. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Closure

open Filter Wall Reservoir
open scoped AG.Concrete Concrete

public theorem still :
    ∀ᶠ r in wellspring.full,
      ∀ {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
        (l : S.Scope p), Ingress.Still (r.citrus.emblem l) := by
  have := haveLocale
  filter_upwards [radiant] with r h F _ _ S p l
  exact Ingress.still h.toShines l

public theorem border :
    ∀ᶠ r in wellspring.full,
      ∀ [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
        {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
        {K : LabelKit} {R : RateAtlas K} {H : Fleet R p},
        H.Rigorous → H.SweepLaw.{0} → S.Strong p → ∀ l : S.Scope p,
          Ingress.Border (r.citrus.emblem l) H := by
  filter_upwards [gate, still] with r hg hs _ _ _ F _ _ S p K R H rig sw str l
  exact Ingress.border (hg l) (hs l) (fun m => rig.rankLaw m) (vital rig sw str l)

end OAI.NumberTheory.Langlands.LatticeModifications.Closure
