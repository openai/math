module

public import OAI.NumberTheory.Langlands.InertiaAction
import OAI.NumberTheory.Langlands.ResidueGalSurjective
import OAI.NumberTheory.Langlands.LocalFieldFundamentalIdentity

/-!
# Order and index of finite inertia
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Ram

variable (K L : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  [Algebra K L] [NormSMulClass K L]
  [IsGalois K L]

lemma index_inertia : (inertia K L).index = resDegree K L := by
  rw [inertia_eq_ker]
  let f := (residueGal K L).toMonoidHom
  have hf : Function.Surjective f := residueGal_surjective K L
  change f.ker.index = _
  rw [Subgroup.index_ker, f.range_eq_top.mpr hf, Subgroup.card_top,
    IsGalois.card_aut_eq_finrank, resDegree_eq_finrank]

lemma card_inertia : Nat.card (inertia K L) = ramIndex K L := by
  have := LocalFld.finiteDimensional K L
  apply Nat.eq_of_mul_eq_mul_right (resDegree_pos K L)
  rw [ramIndex_mul_resDegree, ← index_inertia, Subgroup.card_mul_index,
    IsGalois.card_aut_eq_finrank]

end OAI.NumberTheory.Langlands.Ram
