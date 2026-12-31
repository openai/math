module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bay.Stock
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.SweepLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Resolution
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.BendClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Bay.Harbor
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.BoxChordClosure
import OAI.NumberTheory.Langlands.Serre.AbelClosure
import OAI.NumberTheory.Langlands.LatticeModifications.MatchProof
import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Listen
import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.SweepLaw.CyclonesClosure
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.ShellProof.ShellClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Worth.BasesClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch.BiteClosure

/-!
Supplying lower/arc economics for a rigorous fleet with sweep law.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Bay

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {q : Nat.Primes}
  [GenericKit.{0}] [VelocityKit.{0}]
  {K : LabelKit} {R : RateAtlas K}
  {H : Fleet R q}

theorem stock (rig : H.Rigorous) (sweep : H.SweepLaw.{0})
    (hd : 0 < S.clock.totalDim) (hs : S.Strong q) (l : S.Scope q) :
    Stock H l := by
  have := Wall.matchAPI
  have := Capsule.beaconAPI.{0}
  have := haveTrajectory
  have := ShellProof.shellAPI
  have box := Wall.Scene.boxChordAPITheorem
  have bas := Worth.haveBases rig sweep hd hs l
  have snacks : Snacks H l := fun _ => Link.Patch.awake rig sweep hd hs
  exact harbor box (sweep.cyclones l) Wall.Scene.bendAPI bas snacks

end OAI.NumberTheory.Langlands.LatticeModifications.Bay
