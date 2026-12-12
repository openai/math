module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.ChordRegularity

/-!
# Passing unary and binary comparisons to the closed cost

Statements, for *Arithmetic estimates*. E.g., for products apply Wrap to
a fee-additive pairing, and for gates apply Bound both ways.
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

class Bound.{u,v} : Prop where
  map
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
      {Y : Type v} [MetricSpace Y] [WSpace Y] [Space Y]
      [CompleteSpace Y] [Nonempty Y] [DiskSpace Y] [PureSpace Y]
      (p : X → Y) (hl : LocallyLipschitz p)
      (hm : ∀ {ι : Type} [Finite ι] {P : ι → Port S}, Legal P →
        ∀ (a : ι → X), fee P (p ∘ a) ≤ fee P a)
      {f : S → X} (hf : Hold f) :
      cost (p ∘ f) ≤ cost f

class Wrap.{u,v,w} : Prop where
  pair
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
      {Y : Type v} [MetricSpace Y] [WSpace Y] [Space Y]
      [CompleteSpace Y] [Nonempty Y] [DiskSpace Y] [PureSpace Y]
      {Z : Type w} [MetricSpace Z] [WSpace Z] [Space Z]
      [CompleteSpace Z] [Nonempty Z] [DiskSpace Z] [PureSpace Z]
      (p : X → Y → Z) (hl : LocallyLipschitz (Function.uncurry p))
      (hm : ∀ {ι : Type} [Finite ι] {P : ι → Port S}, Legal P →
        ∀ (a : ι → X) (b : ι → Y),
        fee P (fun i => p (a i) (b i)) = fee P a + fee P b)
      {f : S → X} {g : S → Y} (hf : Hold f) (hg : Hold g) :
      cost (fun x => p (f x) (g x)) = cost f + cost g

lemma pair_lip {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    {p : X → Y → Z}
    (h : ∀ x x' y y', dist (p x y) (p x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2) :
    LipschitzWith 2 (Function.uncurry p) := by
  rw [show (2:ℝ≥0) = 1+1 by norm_num]
  refine LipschitzWith.uncurry (fun y => LipschitzWith.of_dist_le_mul fun x x' => ?_)
    (fun x => LipschitzWith.of_dist_le_mul fun y y' => ?_)
  all_goals
    rw [NNReal.coe_one, one_mul]
    exact le_of_sq_le_sq (by simp [h]) dist_nonneg

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
