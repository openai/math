module
public import OAI.Yamabe.Localization.FrontierAvoidance
import OAI.Yamabe.Localization.LimitPair
import OAI.Yamabe.Localization.LayerRestriction
import OAI.Yamabe.TorusCap.Boundary.TemporalGaugeIdentities

namespace OAI

/-! # Uniform frontier confinement -/

set_option autoImplicit false
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 4096

public noncomputable section
namespace Yamabe.Localization.Seam

open Frontier
open Monopole Filter Topology Manifolds TorusCap TorusCap.Boundary.Collar TorusCap.Boundary.TemporalGauge

theorem eventually_clearFrontier (K : Set TorusAngles) (hK : IsCompact K) (L : ℝ) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ ε > 0, ∃ δ > 0, UniformTraceImprovement K L ρ ε δ := by
  have wide : 1/8 < (Layer.tube .neg).width := by rw [Layer.width]; norm_num
  filter_upwards [better (Layer.collarCompatible .neg) rfl wide (Layer.covers .neg) hK L] with ρ h
  intro ε he
  obtain ⟨δ,hδ,b⟩ := h ε he
  refine ⟨δ,hδ,?_⟩
  intro X t B q ready side width p tx φ θ h u v x y label mem sx sol dx sy solC dy edges sample

  obtain ⟨w,sw,solW,dw,cut⟩ := Layer.restrict ready side width sx sol dx
  have size_eq : tubeSize (Layer.tube .neg) 1 θ w = tubeSize t B θ x := by
    unfold tubeSize
    rw [side]
    exact size_congr (cut.mono (slab_subset_domain wide))
  have edgesW : BoundaryConditions tx φ θ h u v ρ (Layer.tube .neg) 1 w
      (DiskBundle.tube p) (DiskBundle.framedSpinBundle p φ) (Gauge.configuration y) := by
    refine ⟨edges.test, edges.parameterRange, edges.exteriorTrace.trans ?_, edges.capTrace,
      size_eq.trans_le edges.exteriorSize, edges.capSize⟩
    funext y
    simp only [configurationPointwiseTrace, configurationLocal, Function.comp_apply, cut ((Layer.tube .neg).centralSlice_domain y)]

  rw [← size_eq]
  exact b p tx φ label ⟨θ,h,u,v,w,y⟩
    ⟨mem,sw,solW,dw,sy,solC,dy,edgesW,sample⟩

end Yamabe.Localization.Seam

end
end OAI
