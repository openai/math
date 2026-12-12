module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.DyadicDensities
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.PrimitiveTotals

/-!
# Panels and energy input
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

universe u

class Pan : Prop where
  area
    {X : Type u} [MetricSpace X] [Space X] [CompleteSpace X] [Nonempty X]
    {f : ℂ → X} (hf : Thick f) {n} (p : Panel n) :
    mapArea f p.piece = mapArea (f ∘ p.map) patch
  energy
    {X : Type u} [MetricSpace X] [Space X] [CompleteSpace X] [Nonempty X]
    {g} (hg : Good g) {f : ℂ → X} (hf : Thick f) (n) :
    ∑ p : Panel n, energy (g ∘ p.map) (f ∘ p.map) patch = energy g f patch

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
