module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryEnergy
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.DensityDescent
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Scalar Dirichlet integral

Toolkit statement for §C. `Light` scalar fields, their energy (`total`),
harmonicity and energy computation for the holes problem. Conventions:
round Dirichlet energy density du² / 2, constant filling inside holes.

`Fine` here is *not* a general weak-derivative convention, but
continuous, classically differentiable a.e., and with the resulting
derivative a weak one, locally square-integrable.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus

open Set Filter MeasureTheory
open scoped Topology

/-- Real Dirichlet density, co-frame metric, relative to plane Lebesgue measure.
Use at points of differentiability and with invertible frame. -/
def den (g : ℂ → Op) (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  ‖(fderiv ℝ u z).comp (g z).inverse‖ ^ 2 / 2 * |(g z).det|

/-- Intended on an open set. -/
structure Fine (u : ℂ → ℝ) (s : Set ℂ) : Prop where
  continuous : ContinuousOn u s
  diff : ∀ᵐ z ∂volume.restrict s, DifferentiableAt ℝ u z
  sq : LocallyIntegrableOn (fun z => ‖fderiv ℝ u z‖ ^ 2) s
  ibp (v : ℂ) (φ : ℂ → ℝ) : ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ s →
    (∫ z, fderiv ℝ u z v * φ z) = - ∫ z, u z * fderiv ℝ φ z v

open SurfaceMetric InnerProductSpace OAI.NumberTheory.Transcendence.Schanuel CAT

section

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

def Light (u : S → ℝ) : Prop :=
  ∀ c : Tile S, Fine (u ∘ c) c.source

/-- Scalar Dirichlet energy. Use for `Light` fields on closed surfaces. -/
def total (u : S → ℝ) : ℝ :=
  letI := borel S
  (paste (dirichlet 1) id u univ).toReal

variable {ι : Type}

structure Solution (P : ι → Port S) (a : ι → ℝ) (u : S → ℝ) : Prop where
  lip : Lip u
  eq (i : ι) : EqOn u (fun _ => a i) (P i).disk
  harmonic (c : Tile S) : HarmonicOnNhd (u ∘ c) (c.source ∩ c ⁻¹' ocean P)

end

/-- Dirichlet energy backing (*Arithmetic estimates* §C, ordinary Dirichlet minimum). -/
class Scalar : Prop where
  fine {s : Set ℂ} (hs : IsOpen s) {u : ℂ → ℝ} (hu : LocallyLipschitzOn s u) : Fine u s
  weak {s : Set ℂ} (hs : IsOpen s) {u : ℂ → ℝ} (hu : Fine u s) :
    LocallyIntegrableOn (fun z => |u z| ^ 2) s ∧
    LocallyIntegrableOn (fderiv ℝ u) s ∧
    ∀ (v : ℂ) (φ : ℂ → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ s →
      Integrable (fun z => fderiv ℝ u z v * φ z) ∧ Integrable (fun z => u z * fderiv ℝ φ z v)
  light {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {u : S → ℝ} :
    Lip u → Light u
  paste_spec {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsSurface S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
    {u : S → ℝ} (hu : Light u) :
    let μ := paste (dirichlet 1) id u
    HasPaste (fun f z => ‖fderiv ℝ f z‖ ^ 2 / 2) id u μ ∧
    μ univ ≠ ⊤ ∧ total u = (μ univ).toReal
  filled {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsSurface S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
    {ι : Type} [Finite ι] {P : ι → Port S} (hP : Legal P)
    {a : ι → ℝ} {u : S → ℝ} (hu : Light u)
    (h : ∀ i, EqOn u (fun _ => a i) (P i).disk) :
    total u = (paste (dirichlet 1) id u (ocean P)).toReal

/-- Green formula for scalar holes. -/
class Green : Prop where
  minimum {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    [CompactSpace S] {ι : Type} [Finite ι] {P : ι → Port S} (hP : Legal P)
    {a : ι → ℝ} {u : S → ℝ} (hu : Solution P a u)
    {v : S → ℝ} (hv : Light v) (h : ∀ i, EqOn v (fun _ => a i) (P i).disk) :
    total u ≤ total v
  balance {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    [CompactSpace S] {ι : Type} [Finite ι] {P : ι → Port S} (hP : Legal P)
    {a : ι → ℝ} {u : S → ℝ} (hu : Solution P a u)
    {s : ℝ} (hs : 0 < s) (h : Legal (puff P s)) :
    ∑' i, (∫ z, u ((P i).read s z) - a i ∂OAI.Analysis.Harmonic.circleMeasure) = 0
  limit {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    [CompactSpace S] {ι : Type} [Finite ι] {P : ι → Port S} (hP : Legal P)
    {a : ι → ℝ} {u : S → ℝ} (hu : Solution P a u)
    {n : ι → Circle → ℝ}
    (hn : ∀ i z, Tendsto (fun s => -a i * ((u ((P i).read s z) - a i) / s))
      (𝓝[>] 0) (𝓝 (n i z))) :
    total u = (∑' i, 2 * Real.pi * ∫ z, n i z ∂OAI.Analysis.Harmonic.circleMeasure) / 2

/-- Resistance bound for separating two continua.
(We state the geometric hypothesis just using intersection with circles.) -/
class CapacityEstimate : Prop where
  bound : ∃ C > (0 : ℝ), ∀ {u : ℂ → ℝ}, LocallyLipschitz u →
    Integrable (fun z => ‖fderiv ℝ u z‖ ^ 2) →
    ∀ {r R : ℝ}, 0 < r → r ≤ R → ∀ {x y : ℂ}, dist x y ≤ R → ∀ {a b : ℝ}, a ≤ b →
    (∀ t ∈ Ioo 0 r, ∃ z ∈ Metric.sphere x t, u z ≤ a) →
    (∀ t ∈ Ioo 0 r, ∃ z ∈ Metric.sphere y t, b ≤ u z) →
    (b - a) ^ 2 ≤ C * (1 + Real.log (R / r)) * ∫ z, ‖fderiv ℝ u z‖ ^ 2

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus
