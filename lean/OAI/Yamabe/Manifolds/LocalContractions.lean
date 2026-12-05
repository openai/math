module

public import OAI.Yamabe.Manifolds.Boundary
public import Mathlib.Topology.Homotopy.LocallyContractible
import OAI.Yamabe.Manifolds.SmoothPaths
import OAI.Yamabe.Manifolds.Space.Basic

namespace OAI

/-!
A manifold with half-manifold charts is strongly locally contractible.
-/

set_option autoImplicit false

namespace Yamabe.Manifolds
open Set Filter ContinuousMap

public theorem HasBoundaryCharts.stronglyLocallyContractibleSpace
    (X : Type*) [TopologicalSpace X] [Space X]
    {E : Type*} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ∞) [HasBoundaryCharts X n] :
    StronglyLocallyContractibleSpace X where
  contractible_basis x := by
    rw [hasBasis_self]
    intro s hs
    have hx : BoundaryChartAt n x := HasBoundaryCharts.chart x
    obtain ⟨u, hu, hxu, hus, γ, hγ, h0, h1, hm, -⟩ := hx.exists_contract hs
    refine ⟨u, hu.mem_nhds hxu, ?_, hus⟩
    rw [contractible_iff_id_nullhomotopic]
    refine ⟨⟨x, hxu⟩, Homotopic.symm ⟨?_⟩⟩
    exact
      { toFun := fun p => ⟨γ (p.2, p.1), hm ⟨p.2.property, trivial⟩⟩
        continuous_toFun := (hγ.continuousOn.comp_continuous
          (continuous_snd.subtype_val.prodMk continuous_fst.subtype_val)
          (fun p => ⟨p.2.property, trivial⟩)).subtype_mk _
        map_zero_left := fun y => Subtype.ext (h0 y y.property)
        map_one_left := fun y => Subtype.ext (h1 y y.property) }

end Yamabe.Manifolds

end OAI
