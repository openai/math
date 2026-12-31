module

public import OAI.NumberTheory.Langlands.LocalBasic
import OAI.NumberTheory.Langlands.LocalWeil.Topology

/-!
# Properness of local maps
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open WeilDegree _root_.Topology _root_.NumberField

private lemma degree_proper (W : Type*) [Group W] [TopologicalSpace W] [WeilDegree W] :
    IsProperMap (fun w : W => Multiplicative.ofAdd (deg w)) := by
  rw [isProperMap_iff_isClosedMap_and_compact_fibers]
  refine ⟨continuous_deg, fun _ _ => isClosed_discrete _, fun n => ?_⟩
  obtain ⟨w, hw⟩ := deg_surjective (W := W) n.toAdd
  convert (compact_ker (W := W)).image (continuous_const.mul continuous_id :
    Continuous fun x => w * x) using 1
  ext x
  constructor
  · intro (hx : deg x = n.toAdd)
    exact ⟨w⁻¹ * x, show deg _ = 0 by simp [hw, hx], mul_inv_cancel_left w x⟩
  · rintro ⟨y, (hy : deg y = 0), rfl⟩
    change deg (w * y) = n.toAdd
    rw [deg_mul, hw, hy, add_zero]

namespace Prolong

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K] [FullLocal K] [FullLocalBasic K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
variable {K}

section
variable {v : FinPlace F} (P : Prolong K ι v)

lemma proj_isProperMap : IsProperMap P.proj := by
  apply isProperMap_of_comp_of_t2 (map_continuous P.proj) (map_continuous (LocalWeil.degree _))
  simpa only [Function.comp_def, degree_proj] using degree_proper P.W

lemma locFin_isProperMap : IsProperMap P.locFin := by
  apply isProperMap_of_comp_of_t2 (map_continuous P.locFin) continuous_fst
  simp only [Function.comp_def, time_locFin]
  exact (LocalWeil.isProperMap_ntime _).comp (P.proj_isProperMap.comp isProperMap_fst_of_compactSpace)

lemma locW_isClosedEmbedding : IsClosedEmbedding P.locW := by
  have h : IsProperMap P.locW := by
    apply isProperMap_of_comp_of_t2 (map_continuous P.locW) continuous_fst
    simp only [Function.comp_def, locW_apply, time_locFin]
    exact (LocalWeil.isProperMap_ntime _).comp P.proj_isProperMap
  exact IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
    ⟨h.continuous, P.locW_injective, h.isClosedMap⟩

end

section
variable {v : InfinitePlace F} (P : Prolong K ι v)

lemma locInf_isClosedEmbedding : IsClosedEmbedding P.locInf := by
  have h : IsProperMap P.locInf := by
    apply isProperMap_of_comp_of_t2 (map_continuous P.locInf) continuous_fst
    simp only [Function.comp_def, time_locInf]
    exact LocalWeil.isProperMap_ntime _
  exact IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
    ⟨h.continuous, P.locInf_injective, h.isClosedMap⟩

end

end Prolong
end OAI.NumberTheory.Langlands
