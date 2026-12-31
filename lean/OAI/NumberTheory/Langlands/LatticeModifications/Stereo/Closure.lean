module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Movie
import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.StepProof
import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.BeaconProof
import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.ElevatorProof
import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Screening
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.WovenClosure

/-!
Closure of Movie (depends on Woven ChartKit).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stereo

variable [Serre.Available.{0}] [GenericKit.{0}] [VelocityKit.{0}]
  {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {g : Foundry B S}

theorem movie (s : g.Shop) : Movie s := by
  have := Dust.chartKit
  exact ⟨stepLamp s, beacon (stepLamp s), elevator s, slide (stepLamp s)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Stereo
