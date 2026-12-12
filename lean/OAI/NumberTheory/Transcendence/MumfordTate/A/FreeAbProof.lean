module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.FreeAbAPI
import OAI.NumberTheory.Transcendence.Eff.Finsupp
import OAI.NumberTheory.Transcendence.Eff.Arithmetic

/-!
# Effective operations on free abelian groups

All via the sparse representation of Finsupp.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

open FreeAbelianGroup

private lemma inj_FreeAb_toFin {α : Type} : Function.Injective (toFinsupp (X := α)) :=
  (equivFinsupp α).injective

theorem FreeAbAPI.assemblyStep : FreeAbAPI where
  ops := by
    eff_intro α _
    eff_split
    · eff_split
      · eff_change getE (toFinsupp (X := α) 0)
        rw [map_zero]; eff
      · eff_intro x y
        eff_change getE (toFinsupp (x+y))
        rw [map_add]; eff
    · eff_intro x
      eff_change getE (toFinsupp (-x))
      rw [map_neg]; eff
  generator := by
    eff_intro α _ x
    eff_change getE (toFinsupp (of x))
    rw [toFinsupp_of]; eff
  mapGen := by
    eff_intro α _ M _ _ f _ _ x
    rw [← Finsupp.toFreeAbelianGroup_toFinsupp x, ← AddMonoidHom.comp_apply]
    eff_have : getE (f.comp Finsupp.toFreeAbelianGroup)
    · eff_apply Vector.sparse_lift
      · eff
      · eff_intro i n
        rw [AddMonoidHom.comp_apply, Finsupp.toFreeAbelianGroup_single, map_zsmul]
        eff
    eff
  enum := by
    eff_intro α _ _
    eff_apply can_enum_surj (α →₀ ℤ) (FreeAbelianGroup α) Finsupp.toFreeAbelianGroup
      (equivFinsupp α).symm.surjective <;> eff
  eq := by
    eff_intro α _ _ x y
    rw [← inj_FreeAb_toFin.eq_iff]
    eff
  dec := by
    eff_intro α _ _ x y
    rw [← inj_FreeAb_toFin.eq_iff]
    eff
  coeff := by
    eff_intro α _ _ x y
    eff_change getE (toFinsupp y x)
    eff
  support := by unfold FreeAbelianGroup.support; eff

end OAI.NumberTheory.Transcendence.Effective
