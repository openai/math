module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Clip
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.StereoBeacon
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Elevator

/-!
Era-sticker laws.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stereo

variable [Serre.Available.{0}] [GenericKit.{0}] [VelocityKit.{0}]
  {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {g : Foundry B S}

structure Movie (s : g.Shop) : Prop where
  lamp : StepLamp s
  beacon : Beacon s
  elevator : Elevator s
  slide : Slide s

end OAI.NumberTheory.Langlands.LatticeModifications.Stereo
