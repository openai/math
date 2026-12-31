module
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Airwaves
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna.Resort
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Beacon.Lockstep
public import OAI.NumberTheory.Langlands.LatticeModifications.Physical
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Clean
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Advert
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Hostess
public import OAI.NumberTheory.Langlands.BT.AptAPI

import OAI.NumberTheory.Langlands.LatticeModifications.Point.Iceberg
import OAI.NumberTheory.Langlands.LatticeModifications.FleetRank

/-!
# Using beacon alternating-profit on an actual antenna
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Atrium

open Point ArithmeticIntersections Arith

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
variable [VelocityKit.{0}]
variable (W : Atrium S) [W.Physical] [W.Clean]
  (hd : 0 < S.clock.totalDim)

include hd

public theorem Green.lockstep {I} {o : Beacon W.bg I} {l} (h : W.Green o l) :
    Nonempty (o.Lockstep l) := by
  cases h with
  | mk p e hp l =>
    exact ⟨{
      strong := hp
      hd := hd
      fleet := W.fleet p
      gears := rfl
      tuner := rfl
      rigorous := W.rigorous p
      sweep := W.sweep p
      member := fun i => W.member p (e i)
    }⟩

variable [Serre.Available.{0}] [BT.AptAPI.{0}]

public theorem transmit
    (income : ∀ {I} {o : Beacon W.bg I} {l}, W.Green o l → o.Income l)
    (host : ∀ {I} {o : Beacon W.bg I} {l}, W.Green o l → o.Hostess l)
    (route : ∀ {hub f t} {a a' : Antenna S W.bg hub f t},
      a.o.Lockstep a.l → a'.o.Lockstep a'.l → a.Matched a' →
      a.o.Hostess a.l → a.Season a') :
    Airwaves W.Green where
  income := income
  ranks h i := by
    obtain ⟨s⟩ := Green.lockstep W hd h
    exact s.rigorous.rankLaw (s.member i).has
  sub h := (host h).sub
  traffic h k pair := by
    obtain ⟨s⟩ := Green.lockstep W hd h
    obtain ⟨r⟩ := Green.lockstep W hd k
    refine (route s r pair (host h)).profit (route r s ?_ (host k))
    exact ⟨pair.span.symm,pair.mask.symm,pair.yaw.symm,pair.face.symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Atrium
