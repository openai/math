module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CuspCorrection


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Metric
open scoped Topology NNReal UpperHalfPlane Real

universe u

class CuspReferenceCosts : Prop where
  reference {X : Type u} [MetricSpace X] [Space X] [WSpace X] [CompleteSpace X]
      [DiskSpace X] [PureSpace X] [Nonempty X] {D : Type}
      {R : LevelThreeModel} {r : Roof R.p} {s : LevelThreeCuspData R r}
      {gate : ℍ → X ≃ᵢ X} {P : D → X} {H A A' B : ℝ}
      (data : CuspCorrectionData s gate P H A A' B) (d : D) :
    ∃ u : r.cap.X → X, Lip u ∧
      (∀ τ, inCore H τ → u (r.cap.ι (r.q τ)) = gate τ (data.Q d)) ∧
      (∀ i, EqOn (u ∘ s.c i) (data.tail i d) (ball 0 (cuspRadius (s.w i) H))) ∧
      (∀ i, WHolo (u ∘ s.c i) (ball 0 (cuspRadius (s.w i) H))) ∧
      cost u ≤ ENNReal.ofReal (((A' + 2*A)^2 * π^2 + 4*A^2) * ∑ i, (s.w i : ℝ))

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
