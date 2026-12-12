module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.ConformalChanges
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.DirichletIntegral
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Ultralimit
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Comparison with a flat

Statement for *Arithmetic estimates*. Ordinary Dirichlet density via WeakCalculus.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T]

namespace FlatEnergy

open WeakCalculus UL
variable {ι d : Type} [Fintype d]

/-- The flat price: sum of scalar fees. -/
def price (P : ι → Port S) (b : ι → EuclideanSpace ℝ d) : ℝ :=
  ∑ j, fee P (fun i => b i j)

/-- Dirichlet integral in orthonormal coordinates.
For holes read competitors as constant on each filled disk.
See also WeakCalculus. -/
def integral (u : S → EuclideanSpace ℝ d) : ℝ :=
  ∑ j, total (fun x => u x j)

/-- The harmonic solution. Coordinatewise Lip. -/
def stone (P : ι → Port S) (b : ι → EuclideanSpace ℝ d) (x : S) : EuclideanSpace ℝ d :=
  WithLp.toLp 2 (fun j => SurfaceEnergy.fill P (fun i => b i j) x)

structure Claim.{u,v} : Prop where
  ordinary
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {ι d : Type} [Finite ι] [Fintype d]
    {P : ι → Port S} (hp : Legal P) (b : ι → EuclideanSpace ℝ d) :
    (∀ j, Solution P (fun i => b i j) (fun x => stone P b x j)) ∧
    integral (stone P b) = price P b ∧
    ∀ u : S → EuclideanSpace ℝ d,
      (∀ j, Light (fun x => u x j)) →
      (∀ i, EqOn u (fun _ => b i) (P i).disk) →
      price P b ≤ integral u
  flat
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {ι d : Type} [Finite ι] [Fintype d]
    {P : ι → Port S} (hp : Legal P)
    {X : Type v} [MetricSpace X] [WSpace X] [Space X] [CompleteSpace X]
    [DiskSpace X] [PureSpace X] {e : EuclideanSpace ℝ d → X}
    (he : Isometry e) (b : ι → EuclideanSpace ℝ d) :
    Filled P (e ∘ b) (e ∘ stone P b) ∧ fee P (e ∘ b) = price P b
  compare
    {K : Type u} (U : Ultrafilter K)
    {ι d : Type} [Finite ι] [Fintype d]
    {T : K → Type} [∀ k, TopologicalSpace (T k)] [∀ k, ChartedSpace ℂ (T k)]
    [∀ k, IsSurface (T k)] [∀ k, CompactSpace (T k)]
    {P : ∀ k, ι → Port (T k)} (hp : ∀ k, Legal (P k))
    {w : ℝ} (hw : 0 < w)
    (hc : ∀ k i, ∃ w' ≥ w, ∃ c, Canal.Belt (P k) i w' c)
    {X : K → Type v}
    [∀ k, MetricSpace (X k)] [∀ k, WSpace (X k)] [∀ k, Space (X k)]
    [∀ k, CompleteSpace (X k)] [∀ k, DiskSpace (X k)] [∀ k, PureSpace (X k)]
    {o : ∀ k, X k} {e : EuclideanSpace ℝ d → UL U o}
    (he : Isometry e)
    {b : ι → EuclideanSpace ℝ d} {a : ∀ k, ι → X k}
    (ha : ∀ i, Lim (fun k => a k i) (e (b i))) :
    Tendsto (fun k => fee (P k) (a k) - price (P k) b) U (𝓝 0)

end FlatEnergy
end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
