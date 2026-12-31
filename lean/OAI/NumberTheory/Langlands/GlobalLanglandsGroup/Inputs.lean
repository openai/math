module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PicardFrob.Frob
public import OAI.NumberTheory.Langlands.Picard
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroupLevel
import OAI.NumberTheory.Langlands.HeckeCharacterProduct
import OAI.NumberTheory.Langlands.QuotientSeparation

/-! # Elementary inputs to the forward direction -/

public section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]

theorem smallKernels : SmallKernels K := ⟨LieQuotient.exists_kernel_subset⟩

theorem picardFrob [Stabilizers K] [HasPicard K] [PicardFinite K] :
    PicardFrob K where
  eventually ι χ := by
    filter_upwards [χ.eventually_unramified_finite] with v h f hf
    have hp : picard K ι f ∈ picard K ι '' frobs K ι v := ⟨_, hf, rfl⟩
    rw [PicardFinite.image_frobs] at hp
    obtain ⟨a, ha, e⟩ := hp
    change ordInt a.val = 1 at ha
    rw [← e, ← HeckeChar.localComponent_apply]
    refine h.eq_of_norm_eq ?_
    rw [← ord_eq_ord, ← coe_ordInt a.ne_zero, ← coe_ordInt (uniformizer v.Comp).ne_zero,
      ha, ordInt_uniformizer]

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
