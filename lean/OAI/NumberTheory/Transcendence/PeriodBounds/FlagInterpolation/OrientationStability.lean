module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.ScaleSplitting

/-!
# Perturbation of the orientations

For **whole** face and **dormant** projection.
Using the `ApproximateFlagImage` hypothesis to cover perturbations measured in
orthogonal projection metric, either coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Station

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter Matrix LimitStates
open scoped Alphabet

variable [Digit] [Arena.Facts] {Ω : Type} {B : Batch Ω} {t : Therm}
    (S : Station B t) (I : Type) [Fintype I] [DecidableEq I]

structure TiltedLaw (C : ℝ) : Prop where
  whole (s) {F G : Tape _ I} (hf : Fits S.N F) (hg : Fits S.N G)
    (ξ) (h : ApproximateFlagImage S.K ξ C 0 F G 1) :
    S.face s F ≤ S.face s G
  dormant (s) {F G : Tape _ I} (hf : Fits S.N F) (hg : Fits S.N G)
    {ξ} (ha : S.Calm ξ.a)
    (h : ApproximateFlagImage S.K ξ C 2 F G 1) :
    S.face s F ⊓ S.veil I ξ.a ≤ S.face s G

class OrientationPerturbation : Prop extends Arena.Facts where
  fog [Digit] {Ω : Type} {B : Batch Ω} [B.VanishingBatch] {t : Therm}
    {S : Station B t} {P σ} (h : S.Pitched P σ)
    (I : Type) [Fintype I] [DecidableEq I] :
    S.TiltedLaw I (nonnegativeSpeed σ)

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Station
