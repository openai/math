module

public import OAI.NumberTheory.Langlands.HilbRep.KFinite
public import OAI.NumberTheory.Langlands.HilbRep.SmoothAction
import OAI.NumberTheory.Langlands.CompactLieBasic

/-! Infinitesimal action preserves K-finiteness. -/

namespace OAI.NumberTheory.Langlands.HilbRep
open LieAlg

public theorem KFinite.dρ {G : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G]
    {π : HilbRep G} {K : Subgroup G} {v : π.Smooth}
    (h : π.KFinite K v) (X : LieAlg G) : π.KFinite K (π.dρ X v) := by
  let f := π.sVal.toLinearMap
  let W := ((π.res K).cyclic v).comap f
  have hw : W.FG := by
    rw [← Submodule.fg_map_iff f (fun _ _ => Smooth.ext)]
    exact ((π.res K).mem_finitePart.mp h).of_le (Submodule.map_comap_le _ _)
  let b := Module.finBasis ℝ (LieAlg G)
  refine (π.res K).mem_finitePart_of_mem ((Submodule.fg_iSup _
    (fun i => hw.map (π.dρ (b i)).toLinearMap)).map f) (fun g => ?_)
  refine ⟨π.dρ (Ad g.val X) (π.sρ g.val v), ?_, ?_⟩
  · rw [π.dρ_basis b]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_of_tower_mem _ _
      (Submodule.mem_iSup_of_mem i ⟨_, (π.res K).ρ_mem_cyclic g v, rfl⟩)
  · rw [π.dρ_sρ, Ad_inv, LieEquiv.symm_apply_apply]
    rfl

end OAI.NumberTheory.Langlands.HilbRep
