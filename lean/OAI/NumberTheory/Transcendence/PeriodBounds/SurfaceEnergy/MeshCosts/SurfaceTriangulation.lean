module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.PrimitiveTotals
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.CostInequalities
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.SmoothTriangles

/-!
# Smooth and triangle costs

*Arithmetic estimates* §C.8–9.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

open Triangulation
open scoped ENNReal
universe u

variable {T S : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
    [TopologicalSpace S] [ChartedSpace ℂ S]

/-- A smooth triangulation subordinate to tiles lifting along q. -/
structure Window (q : T → S) (ι : Type) where
  M : Mesh ι
  tile : ι → Tile S
  up : ι → Tile T
  e : ι → OpenPartialHomeomorph ℂ ℂ
  sub (i) : (tile i).source ⊆ (up i).source
  lift (i) : q ∘ (up i) = tile i
  blue : SmoothFaceCharts univ M tile e

variable {q : T → S} {ι : Type}

def Window.p (w : Window q ι) : ι → ℂ → S := pblue w.tile w.e
def Window.g (w : Window q ι) : Cloth ι := gblue w.e
def Window.leg (w : Window q ι) : ι → ℂ → T := pblue w.up w.e

structure SurfaceComparison {X : Type*} [MetricSpace X] [MeasurableSpace S]
    (w : Window q ι) (B : Form X) (f : T → X) : Prop where
  total : B.bill q f univ = ENNReal.ofReal (shoot B w.M w.g w.leg f)
  j : B.J q f = shoot B w.M w.g w.leg f
  mass (s : Set S) (hs : MeasurableSet s) :
    (B.bill q f s).toReal =
      (∑' i, energy (w.g i) (f ∘ w.leg i) (patch ∩ w.p i ⁻¹' s)) +
      weight B w.M (fun i => f ∘ w.leg i) w.p s

/-- Smooth costs via triangles. -/
class FlagTests : Prop where
  window
    {T S : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
    [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {q : T → S} :
    IsLocalHomeomorph q → Function.Surjective q → Hol q →
      ∃ (ι : Type) (_ : Finite ι), Nonempty (Window q ι)
  props
    {T S : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
    [TopologicalSpace S] [ChartedSpace ℂ S]
    {q : T → S} {ι : Type} (w : Window q ι) :
    w.M.Realizes w.g w.p ∧ Lifts w.p q w.leg
  lip
    {T S : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
    [TopologicalSpace S] [ChartedSpace ℂ S]
    {q : T → S} {ι : Type} [Finite ι] (w : Window q ι)
    {X : Type u} [MetricSpace X] {f : T → X} :
    Lip f → ∃ L, FaceLip L (fun i => f ∘ w.leg i)
  through
    {T S : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
    [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    [MeasurableSpace S] [BorelSpace S]
    {q : T → S} {ι : Type} [Finite ι] (w : Window q ι)
    {X : Type u} [MetricSpace X] [Space X] [CompleteSpace X] [Nonempty X]
    {B : Form X} {f : T → X} {ρ : deck q →* (X ≃ᵢ X)} :
    Reg q → Hol q → (∀ d, B.MapsTo B (ρ d)) → Equivariant ρ f →
    B.Local → Lip f → HasPaste B.cost q f (B.bill q f) → SurfaceComparison w B f
  throughId
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    [MeasurableSpace S] [BorelSpace S]
    {ι : Type} [Finite ι] (w : Window (@id S) ι)
    {X : Type u} [MetricSpace X] [Space X] [CompleteSpace X] [Nonempty X]
    {B : Form X} {f : S → X} :
    B.Local → Lip f → HasPaste B.cost id f (B.bill id f) → SurfaceComparison w B f

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
