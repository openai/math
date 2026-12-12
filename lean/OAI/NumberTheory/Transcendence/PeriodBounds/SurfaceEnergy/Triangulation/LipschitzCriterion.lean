module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.ClosedSurfaces
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryEnergy
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CoordinateCharts
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.CutTransfer

/-!
# Lipschitz criterion for blue triangulations

Backing *Arithmetic estimates* §C7. Compare ordinary smooth coordinates with the
triangle coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation

open Filter Set Metric MetricMesh SurfaceMetric Topology
open scoped ContDiff NNReal

variable {S ι : Type} [TopologicalSpace S] {M : Mesh ι}

lemma Dissection.of_mesh [Finite ι] [T2Space S] {p : ι → ℂ → S}
    {g : S → S → ℂ} {n : ι → Bool}
    (h : M.Presents p) (hm : ∀ i, Probe g patch (sgn (n i)) (p i)) :
    Dissection g n p := by
  refine ⟨fun i => ⟨h.continuous i, ?_, fun z hz => ?_⟩,
    fun i j hne => ?_, h.surj⟩
  · exact (h.chart i).isOpenEmbedding_restrict
  · obtain ⟨f, hf, hf'⟩ := (hm i).model z hz
    exact ⟨f, hf, hf'.smooth, hf'.pos⟩
  · apply disjoint_left.mpr
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, he⟩
    exact hne (h.eq_of_mem_interior hz (interior_subset hw) he.symm).1

variable [ChartedSpace ℂ S]
variable [IsSurface S]

def seaGauge (x : S) : S → ℂ := (Tile.here x).symm

lemma tile_probe (c : Tile S) {K} (h : K ⊆ c.source) : Probe seaGauge K 1 c :=
  ⟨c.continuousOn.mono h, fun z hz =>
    ⟨_, .rfl, signed_change c (Tile.here (c z)) (h hz) (Tile.mem_here _)⟩⟩

variable {U : Set (Tile S)} {t : ι → Tile S} {e : ι → OpenPartialHomeomorph ℂ ℂ}

namespace SmoothFaceCharts

lemma dissection [Finite ι] (h : SmoothFaceCharts U M t e) :
    Dissection seaGauge M.neg (pblue t e) := by
  have := h.realizes.toPresents.compact
  have := ChartedSpace.locallyConnectedSpace ℂ S
  exact ((CutCalibration.of_prerequisites.{0}).info (tile_cutting Tile.mem_here)
    (piece_univ S)).tri (h.smoothTri Tile.mem_here)

theorem lip_iff [Finite ι] {X : Type*} [PseudoMetricSpace X]
    (h : SmoothFaceCharts U M t e) (f : S → X) :
    Lip f ↔ ∃ L, FaceLip L (fun i => f ∘ pblue t e i) := by
  constructor
  · intro hf
    have h' (i) : ∃ L, LipschitzOnWith L (f ∘ pblue t e i) MetricMesh.patch := by
      have hc := (h.smooth i).mono (h.patch i)
      obtain ⟨C, hC⟩ := hc.exists_lipschitzOnWith (by simp) convex_patch isCompact_patch
      obtain ⟨D, hD⟩ := ((hf (t i)).mono (h.lands i).image_subset).exists_lipschitzOnWith_of_compact
        (isCompact_patch.image_of_continuousOn hc.continuousOn)
      exact ⟨_, hD.comp hC (mapsTo_image ..)⟩
    choose L hL using h'
    obtain ⟨C, hC⟩ := Finite.exists_le L
    exact ⟨C, fun i => (hL i).weaken (hC i)⟩
  · rintro ⟨L, hL⟩ c z hz
    obtain ⟨r, hr, hs⟩ := nhds_basis_closedBall.mem_iff.mp (c.open_source.mem_nhds hz)
    obtain ⟨C, hC⟩ := (h.dissection.probe_lip (X := X) (tile_probe c hs)
      (isCompact_closedBall ..) (convex_closedBall ..)).exists
    exact ⟨_, _, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds z hr), hC hL⟩

end SmoothFaceCharts
end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation
