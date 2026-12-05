module

public import OAI.Yamabe.RoundSphere.RadialSegments
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Analysis.Convex.Contractible

namespace OAI

set_option autoImplicit false

public section

open Set Topology

namespace Yamabe.RoundSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem isSimplyConnected_punctured (hd : 3 ≤ Module.finrank ℝ E) :
    IsSimplyConnected ({0}ᶜ : Set E) := by
  have : ContractibleSpace (Ioi (0 : ℝ)) :=
    (convex_Ioi _).contractibleSpace (exists_gt _)
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit (Ioi (0 : ℝ))
  apply (homeomorphSphereProd E 1 zero_lt_one).toHomotopyEquiv.simplyConnectedSpace_iff.mpr
  apply ((ContinuousMap.HomotopyEquiv.refl _).prodCongr e).simplyConnectedSpace_iff.mpr
  apply (Homeomorph.prodUnique _ _).toHomotopyEquiv.simplyConnectedSpace_iff.mpr
  exact sphere_simplyConnected hd

theorem punctured_range {X : Type*} [TopologicalSpace X]
    {e : E → X} (hd : 3 ≤ Module.finrank ℝ E) (he : IsEmbedding e) :
    IsSimplyConnected (range e ∩ {e 0}ᶜ) ∧
    LocallyPathConnectedSpace ↥(range e ∩ {e 0}ᶜ) := by
  have hh : e ⁻¹' {e 0} = {0} := Set.ext fun x ↦ he.injective.eq_iff
  rw [← image_preimage_eq_range_inter, preimage_compl, hh]
  refine ⟨he.isSimplyConnected_image.mpr (isSimplyConnected_punctured hd), ?_⟩
  have : LocallyPathConnectedSpace ↥({0}ᶜ : Set E) :=
    isOpen_compl_singleton.locallyPathConnectedSpace
  exact (he.homeomorphImage _).isQuotientMap.locallyPathConnectedSpace

end Yamabe.RoundSphere

end

end OAI
