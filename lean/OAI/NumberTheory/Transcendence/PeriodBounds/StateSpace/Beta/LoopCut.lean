module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.RadialCutoff

/-!
# Circle cutoff

Circle-family version used in connection with *Arithmetic estimates* L10957–62.
See PeriodBounds.SurfaceMetric.RadialInterpolation, PeriodBounds.SurfaceMetric.MonodromyConvexity, PeriodBounds.SurfaceMetric.RadialCutoff, PeriodBounds.SurfaceMetric.Composition.
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Topology
open scoped unitInterval NNReal

universe u

class LoopCut : Prop where
  /-- Radial cutoff of a circle family toward one point, with
  uniform estimates. In particular use with a common fixed point. -/
  spray
      {S U : Type}
      [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
      {p : U → S} {g : ConformalMetric S}
      {X : Type u} [MetricSpace X] [Space X]
      {ρ : deck p →* (X ≃ᵢ X)}
      (hc : Coast g p) (r : Roof p) (hk : r.ψ.ker ≤ ρ.ker)
      (f : U → C(Circle, X))
      (hf : ∀ z, Equivariant ρ (fun x => f x z))
      {d : Depth S} (hs : ∀ z, d.Span g p (fun x => f x z))
      (a : S) (y : X) :
    (∃ b : Depth S, ∀ x, dist (f x) (ContinuousMap.const _ y) ≤ b.bound g (p x)) ∧
    ∃ F, r.Approx g f F ∧
      (∀ n x z, F n (r.cap.ι (r.q x)) z = chord (f x z) y (wick g a n (p x))) ∧
      ∀ n e, e ∉ range r.cap.ι → ∀ᶠ w in 𝓝 e, F n w = ContinuousMap.const _ y

  /-- Approximations after operations. Both postcomposition
  and pairing, so one may also take multiple inputs with the
  same surface and trivializer. -/
  operations
      {S U : Type}
      [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [TopologicalSpace U] [ChartedSpace ℂ U]
      {p : U → S} {g : ConformalMetric S} {r : Roof p}
      {X Y : Type u} [MetricSpace X] [MetricSpace Y]
      {f : U → X} {F : ℕ → r.cap.X → X}
      (ha : r.Approx g f F) :
    (∀ {m : X → Y} {K : Set X} {c : ℝ≥0}, LipschitzOnWith c m K → (∀ n x, F n x ∈ K) →
      r.Approx g (m ∘ f) (fun n => m ∘ F n)) ∧
    ∀ {k : U → Y} {G}, r.Approx g k G →
      r.Approx g (fun x => (f x, k x)) (fun n x => (F n x, G n x))

  /-- A density bound after nonexpansive operations
  (special case of `SurfaceEnergy.dirichlet_mono`). -/
  energy {X Y : Type u} [MetricSpace X] [MetricSpace Y]
      {f : ℂ → X} {k : ℂ → Y} {z : ℂ}
      (hk : HasQAt k (quad (qField k z)) z)
      (hs : ∀ᶠ y in 𝓝 z, dist (f y) (f z) ≤ dist (k y) (k z)) :
    dirichlet 1 f z ≤ dirichlet 1 k z

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
