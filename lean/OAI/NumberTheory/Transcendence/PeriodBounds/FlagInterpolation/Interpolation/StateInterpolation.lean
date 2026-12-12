module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.OrientationSeparation
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.DiskAssignment
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.OrbitMeasurements


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.TransverseCharts

/--
Theorem 5.3: Disk interpolation property of the flag-state assignment on every
sufficiently large finite band, for transverse holomorphic flags.
Inputs as in FlagInterpolation, in particular `Scene`.
-/
class Bill : Prop extends Arena.Facts where
  slides [Digit] {Ω} {B : LimitStates.Batch Ω} [B.VanishingBatch] [∀ i, (B.arena i).Spry]
      {t} {S : Station B t} {P σ} (h : S.Pitched P σ) (m : Vec.Matches P)
      {ξ} (gen : Generic S.K S.N S.W ξ) :
    (S.assignedFlags ξ).Slides S.K S.N

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.TransverseCharts
