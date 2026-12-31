module

public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch.Spring
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.SweepLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Resolution
import OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch.BiteClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.SweepLaw.CyclonesClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Listen
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.BoxChordClosure
import OAI.NumberTheory.Langlands.LatticeModifications.MatchProof

/-!
# Spring lower bound in rigorous sweeping fleets
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {K : LabelKit} {R : RateAtlas K} {H : Fleet R p} {L : Patch l}

theorem springs (rig : H.Rigorous) (sw : H.SweepLaw.{0})
    (hs : S.Strong p)
    (h : L.Fit) : L.Spring H := by
  have := Capsule.beaconAPI.{0}
  have := Wall.matchAPI
  exact spring Wall.Scene.boxChordAPITheorem (sw.cyclones _) h (awake_real rig sw hs h)

end OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch
