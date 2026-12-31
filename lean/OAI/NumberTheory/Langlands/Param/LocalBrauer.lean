module

public import OAI.NumberTheory.Langlands.Param.IndDefs
public import OAI.NumberTheory.Langlands.LocalChar
public import OAI.NumberTheory.Langlands.LocalReciprocity.Reciprocity
import OAI.NumberTheory.Langlands.LocalCharMap
import OAI.NumberTheory.Langlands.LocalWeil.LocalWeilSubgroup
import OAI.NumberTheory.Langlands.FiniteTime
import OAI.NumberTheory.Langlands.LocalWeil.Degree
import OAI.NumberTheory.Langlands.Param.TimeBrauer

/-!
# Brauer uniqueness criterion for local parameters
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

/-- Additive invariants of Weil parameters are determined by the value on 1 and on inductions
of differences χ − 1 from finite extensions, χ any continuous character. -/
theorem local_brauer_ext [LocalReciprocity]
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {A : Type*} [AddCommGroup A]
    (u v : Param (LocalWeil K) →+ A)
    (h1 : u 1 = v 1)
    (h : ∀ {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
      (f : ClosureHom K L) (hf : Continuous f.base) (χ : LocalChar L),
      u (χ.toParam.ind (LocalWeil.map f hf)) -
          u ((1 : Param (LocalWeil L)).ind (LocalWeil.map f hf)) =
        v (χ.toParam.ind (LocalWeil.map f hf)) -
          v ((1 : Param (LocalWeil L)).ind (LocalWeil.map f hf))) :
    u = v := by
  refine sub_eq_zero.mp (AddMonoidHom.ext (time_brauer_zero (u - v) (sub_eq_zero.mpr h1) ?_))
  intro S _ hS
  obtain ⟨L, _, _, _, f, hf, hr⟩ := LocalWeil.exists_range_map S hS
  refine ⟨LocalWeil L, inferInstance, inferInstance, LocalWeil.map f hf,
    ⟨LocalWeil.isOpenEmbedding_map f hf, inferInstance⟩, hr, ?_⟩
  intro P hp
  obtain ⟨χ, rfl⟩ := P.dim_eq_one_iff_localChar.mp hp
  exact sub_eq_sub_iff_sub_eq_sub.mp (h f hf χ)

end OAI.NumberTheory.Langlands.Param
