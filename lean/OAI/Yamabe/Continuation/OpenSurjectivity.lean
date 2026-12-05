module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

namespace OAI

/-!
# Surjective bounded operators form an open set

This consequence of the Banach open mapping theorem is immediate
using the nonlinear surjectivity lemma of the inverse function theorem.
-/

open Filter Set Topology Function

namespace Yamabe.Continuation

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- Surjectivity is open on bounded linear operators between Banach spaces. -/
public theorem isOpen_surjective : IsOpen {L : E →L[𝕜] F | Surjective L} := by
  rw [isOpen_iff_mem_nhds]
  intro L hL
  have hr : L.range = ⊤ := LinearMap.range_eq_top.mpr hL
  let K := L.nonlinearRightInverseOfSurjective hr
  have hpos : 0 < K.nnnorm := L.nonlinearRightInverseOfSurjective_nnnorm_pos hr
  have hbd : ∀ᶠ M in 𝓝 L, ‖M - L‖₊ < K.nnnorm⁻¹ :=
    (continuous_id.sub continuous_const).nnnorm.continuousAt.eventually
      (gt_mem_nhds <| by simpa using inv_pos.mpr hpos)
  filter_upwards [hbd] with M hM
  have ha : ApproximatesLinearOn M L univ ‖M - L‖₊ := by
    intro x _ y _
    rw [← map_sub]
    exact (M - L).le_opNorm _
  have hm : M '' univ ∈ 𝓝 0 := by
    simpa using ha.image_mem_nhds K (x := 0) univ_mem (.inr hM)
  intro y
  have hy : Tendsto (fun c : 𝕜 => c • y) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun c : 𝕜 => c) (𝓝[≠] 0) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
    simpa using this.smul_const y
  obtain ⟨c, ⟨x, _, hx⟩, hc⟩ := ((hy.eventually hm).and self_mem_nhdsWithin).exists
  exact ⟨c⁻¹ • x, by rw [map_smul, hx, inv_smul_smul₀ (show c ≠ 0 from hc)]⟩

end Yamabe.Continuation

end OAI
