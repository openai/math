module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.DirichletIntegral
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.Rescaling

/-!
# Scalar energy (further statements)

In particular a polarized prerequisite from WeakCalculus.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open OAI.Analysis.Harmonic
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

namespace WeakCalculus

/-- Polarization of the Green identity, via a rim circle at
positive depth (the RHS is independent of that depth). -/
class ScalarEnergyLaws : Prop where
  double
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {u : S → ℝ} (hu : Light u) : total (u + u) = 4 * total u
  pairing
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {ι : Type} [Finite ι] {P : ι → Port S} (hp : Legal P)
    {a b : ι → ℝ} {u v : S → ℝ} (hu : Solution P a u) (hv : Light v)
    (hb : ∀ i, EqOn v (fun _ => b i) (P i).disk)
    {s : ℝ} (hs : 0 < s) (h : Legal (puff P s)) :
    total (u + v) - total u - total v =
      -(∑' i, b i * (2 * Real.pi / s * ∫ z, u ((P i).read s z) - a i ∂OAI.Analysis.Harmonic.circleMeasure))

end WeakCalculus

/-- Fees of scalar holes are Dirichlet energy.
Cf. MeshGluing.Glint's RealFillingValue. -/
class ScalarFillingEnergy : Prop where
  total
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {ι : Type} [Finite ι] {P : ι → Port S} (hp : Legal P)
    {a : ι → ℝ} {u : S → ℝ} (h : Filled P a u) :
    WeakCalculus.Solution P a u ∧ fee P a = WeakCalculus.total u

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
