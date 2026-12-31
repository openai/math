module

public import OAI.NumberTheory.Langlands.Ram.ExtensionLaws
import OAI.NumberTheory.Langlands.Ram.HerbrandMeasure
import OAI.NumberTheory.Langlands.Ram.ExtensionSize
import OAI.NumberTheory.Langlands.Ram.Subgroup
import OAI.NumberTheory.Langlands.ClosureHom.ClosureContinuous

/-!
# Closing the Herbrand extension interface
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Ram

open Analysis.Langlands Langlands

open Filter
open scoped Topology


theorem extensionLaws : ExtensionLaws where
  law := by
    intro K _ _ _ L _ _ _ f hf
    let := normedAlgebraOfIsometry f.base (f.base.isometry_of_continuous_local hf)
    have he : (0 : ℝ) < ramIndex K L := by exact_mod_cast ramIndex_pos K L
    have eq : extensionIndex f = upperSize K L := funext (relIndex_upper f hf)
    constructor
    · exact comap_upper f hf
    · rw [eq,upperSize_zero]
    · rw [eq]
      exact map_volume_phi_pos K L
    · rw [eq,integral_exterior,psi_zero, zero_add, sub_zero, mul_div_cancel₀ _ he.ne',
        eq_sub_iff_add_eq]
      exact_mod_cast (diffExp_add_one K L).symm

end OAI.NumberTheory.Langlands.Ram
