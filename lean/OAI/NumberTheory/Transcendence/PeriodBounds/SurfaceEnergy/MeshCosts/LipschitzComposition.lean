module

public import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Local Lipschitz composition
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open Set Filter
open scoped NNReal

lemma ll_comp {X Y Z : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    [PseudoEMetricSpace Z] {s : Set X} {t : Set Y} {f : X → Y} {g : Y → Z}
    (hg : LocallyLipschitzOn t g) (hf : LocallyLipschitzOn s f) (h : MapsTo f s t) :
    LocallyLipschitzOn s (g ∘ f) := by
  intro x hx
  obtain ⟨_,_,hv,hg⟩ := hg (h hx)
  have hn := (hf.continuousOn x hx).tendsto_nhdsWithin h hv
  obtain ⟨_,_,hu,hf⟩ := hf hx
  exact ⟨_,_, inter_mem hu hn, hg.comp (hf.mono inter_subset_left) (fun _ hy => hy.2)⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
