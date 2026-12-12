module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.TriangleSurface

/-!
# Smooth triangulation of closed Riemann surfaces

Interface, *Arithmetic estimates* §C7.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation

open SurfaceMetric MetricMesh
open scoped ContDiff

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : Type}

def pblue (t : ι → Tile S) (f : ι → OpenPartialHomeomorph ℂ ℂ) : ι → ℂ → S :=
  fun i z => t i (f i z)

def gblue (f : ι → OpenPartialHomeomorph ℂ ℂ) : Cloth ι :=
  fun i z => fderiv ℝ (f i) z

/-- A smooth triangulation subordinate to a given set of tiles. -/
structure SmoothFaceCharts (U : Set (Tile S)) (M : Mesh ι) (t : ι → Tile S)
    (f : ι → OpenPartialHomeomorph ℂ ℂ) : Prop where
  realizes : M.Realizes (gblue f) (pblue t f)
  neg (i) : M.neg i = false
  mem (i) : t i ∈ U
  patch (i) : MetricMesh.patch ⊆ (f i).source
  target (i) : (f i).target ⊆ (t i).source
  smooth (i) : ContDiffOn ℝ ∞ (f i) (f i).source
  det_pos (i) : ∀ z ∈ (f i).source, 0 < (fderiv ℝ (f i) z).det

/-- Interface to the smooth triangulation theorem. -/
class Blue : Prop where
  get {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    (U : Set (Tile S)) (covers : ∀ x : S, ∃ t ∈ U, x ∈ t.target) :
      ∃ (ι : Type) (_ : Finite ι) (M : Mesh ι) (t : ι → Tile S) (f : ι → OpenPartialHomeomorph ℂ ℂ),
        SmoothFaceCharts U M t f

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation
