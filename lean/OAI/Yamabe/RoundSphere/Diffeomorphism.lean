module

public import OAI.Yamabe.RoundSphere.Spherical
public import OAI.Yamabe.Rn.Coordinates
public import OAI.Yamabe.Manifolds.AtlasMathlib
public import OAI.Yamabe.FourSphere
import OAI.Yamabe.RoundSphere.InverseChart

namespace OAI

/-! Bridge the hypothesis of a hypothetical diffeomorphism to `DiffeomorphicSphere`. -/

public section

open Yamabe
open scoped Manifold ContDiff

namespace Yamabe.RoundSphere

open Manifolds

theorem compatibleCharts_sphere : CompatibleCharts (𝓡 4) Sphere4 := by
  refine ⟨fun p => ⟨topo_mathPatch _ p, ?_, ?_⟩⟩
  · obtain ⟨f, hf, h⟩ := InverseChart.chart_smooth_extension p
    intro x hx
    have hx' : x ∈ (chartAt Coord4 p).source := hx.1
    rw [InverseChart.chart_source] at hx'
    obtain ⟨s, hs, hfs⟩ := h x hx'
    change SmoothWithin ⊤ (chartAt Coord4 p) _ _
    rw [← show f ∘ Subtype.val = _ from funext hf]
    exact ((SmoothAt.of_contDiffOn hfs hs).comp (smooth_subtype_val x)).smoothWithin
  · change SmoothOn ⊤ (chartAt Coord4 p).symm _
    exact (smooth_subtype_iff.mpr (Smooth.of_contDiff (InverseChart.chart_smooth p))).smoothOn

variable {X : Type} [TopologicalSpace X] [Space X]

theorem diffeomorphicSphere_of_diffeomorphism [ChartedSpace Coord4 X] [CompatibleCharts (𝓡 4) X]
    (φ : X ≃ₘ⟮𝓡 4, 𝓡 4⟯ Sphere4) : DiffeomorphicSphere X := by
  have := compatibleCharts_sphere
  exact ⟨φ.toHomeomorph, Smooth.of_contMDiff φ.contMDiff, Smooth.of_contMDiff φ.symm.contMDiff⟩

theorem exotic_of_not_spherical [Model X (Rn 4)] [Unparameterized X] [RegularModel X ⊤]
    [Boundaryless X] :
    Nonempty (X ≃ₜ Sphere4) → ¬DiffeomorphicSphere X →
    ∃ _ : ChartedSpace Coord4 X, ExoticFourSphere X := by
  intro h hs
  let c := (Rn.vec 4).toContinuousLinearEquiv
  let : ChartedSpace Coord4 X := charted X c
  have : CompatibleCharts (𝓡 4) X := charted_match X c
  exact ⟨inferInstance, charted_isManifold X c, h, fun ⟨φ⟩ => hs (diffeomorphicSphere_of_diffeomorphism φ)⟩

end Yamabe.RoundSphere

end

end OAI
