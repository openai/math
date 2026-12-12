module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.LocalDensity
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.PrimitiveTotals

/-!
# Basic energy inputs wanted

For simple plane/triangle calculus. To be derived from MetricVelocity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

open Filter
open scoped Topology

universe u v

class CuspComparison : Prop where
  germ {X : Type u} [MetricSpace X] {f k : ℂ → X} {z} :
    f =ᶠ[𝓝 z] k → qField f z = qField k z
  le {X : Type u} [MetricSpace X] {g : ℂ → Op} {z} :
    (g z).det ≠ 0 → (f : ℂ → X) → mapJac f z ≤ dirichlet g f z
  area {X : Type u} [MetricSpace X] [Space X] [CompleteSpace X] [Nonempty X]
    {f : ℂ → X} (hf : Thick f) : IntegrableOn (mapJac f) patch
  dir {X : Type u} [MetricSpace X] [Space X] [CompleteSpace X] [Nonempty X]
    {g : ℂ → Op} (hg : Good g) {f : ℂ → X} (hf : Thick f) :
    IntegrableOn (dirichlet g f) patch
  bound {g : ℂ → Op} (hg : Good g) (L : ℝ≥0) :
    ∃ C : ℝ, ∀ {X : Type u} [MetricSpace X] [Space X] [CompleteSpace X] [Nonempty X]
      {f : ℂ → X}, LipschitzOnWith L f patch →
      ∀ᵐ z ∂volume.restrict patch, dirichlet g f z ≤ C
  flat {X : Type u} [MetricSpace X] [Space X] [CompleteSpace X] [Nonempty X]
    {s : Set ℂ} {f : ℂ → X} (hs : IsOpen s) (hf : LocallyLipschitzOn s f) :
    LocallyIntegrableOn (dirichlet (fun _ => 1) f) s

structure ScaledEmbedding {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (e : X → Y) (r : ℝ) : Prop where
  pos : 0 < r
  dist_eq (x y : X) : dist x y = r * dist (e x) (e y)

class Scale : Prop where
  jac {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    {e : X → Y} {r : ℝ} (h : ScaledEmbedding e r) (f : ℂ → X) (z) :
    mapJac f z = r ^ 2 * mapJac (e ∘ f) z
  dir {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    {e : X → Y} {r : ℝ} (h : ScaledEmbedding e r) (g) (f : ℂ → X) (z) :
    dirichlet g f z = r ^ 2 * dirichlet g (e ∘ f) z

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
