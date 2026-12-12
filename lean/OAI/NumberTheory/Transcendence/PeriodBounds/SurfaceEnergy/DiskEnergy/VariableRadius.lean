module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.Basic
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.SurfaceFilling


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {I : Type}

def Buffer.{u} (P : I → Port S) (s t : S) (K : ℝ) : Prop :=
  ∀ {X : Type u} [MetricSpace X] [WSpace X] [DiskSpace X]
    {c : X → X → ℝ → ℝ}, Tester c →
    ∀ {a : I → X} {f : S → X}, Filled P a f →
    ∀ {D : ℝ}, 0 ≤ D → (∀ i j, c (a i) (a j) D ≤ 0) →
      c (f s) (f t) (D * K) ≤ 0

def UniformPointComparison.{u} (P : I → Port S) (h : ℝ) (s t : S) (K : ℝ) : Prop :=
  ∀ r : I → ℝ, (∀ i, |r i| ≤ h) → Buffer.{u} (widen P r) s t K

structure RadiusBounds.{u} (P : I → Port S) (h M : ℝ) : Prop where
  wide : 0 < h
  pos : 0 < M
  calm (r : I → ℝ) (hr : ∀ i, |r i| ≤ h) :
    Legal (puff (widen P r) h) ∧ Calm.{u} (widen P r) h M
  tile (t : Tile S) (z : ℂ) (hz : z ∈ t.source) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ w in 𝓝 (z,z), UniformPointComparison.{u} P h (t w.1) (t w.2) (C * dist w.1 w.2)
  translate (g : S → ℂ) (hg : ∀ x ∈ sea P, MeromorphicJets.Coord g x) :
    ∃ d ∈ Ioc 0 h, ∃ C : ℝ, 0 < C ∧
      ∀ᶠ w in 𝓝ˢ (diagonal S), UniformPointComparison.{u} P d w.1 w.2 (C * dist (g w.1) (g w.2))

structure Froth.{u} : Prop where
  exists_radiusBounds {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {I : Type} [Finite I] {P : I → Port S} (hp : Legal P) : ∃ h M, RadiusBounds.{u} P h M
  distance {X : Type u} [MetricSpace X] [WSpace X] :
    Tester (fun (x y : X) t => dist x y - t)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
