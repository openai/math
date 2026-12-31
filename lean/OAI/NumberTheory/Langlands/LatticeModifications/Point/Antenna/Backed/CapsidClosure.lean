module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Capsid
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Close.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.NegativeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Campus.Close.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna.Airspace
import OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna.TorchActivation

/-! Closure of the projector APIs. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna

open Terrain Supply

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {b : Col} {f : Face} {t : Tuner}
  [GenericKit.{0}] [VelocityKit.{0}] {a a' : Antenna S B b f t}

attribute [local instance]
  haveTrajectory haveLocale Campus.Close.feedbackKit Rates.Close.agencyAPI Rates.negativeAPI

theorem Backed.soundWaves (ha : a.Backed) : a.SoundWaves := by
  exact a.sound_cond ha

theorem Backed.torchMasks (ha : a.Backed) (ha' : a'.Backed)
    (m : a.Matched a') : a.TorchMasks a' := by
  exact a.torchMasks_cond a' ha ha' m

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna
