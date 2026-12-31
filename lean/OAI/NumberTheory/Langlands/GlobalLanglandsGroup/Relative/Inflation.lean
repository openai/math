module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Relative.Levels
public import OAI.NumberTheory.Langlands.UnitaryDefs
import OAI.NumberTheory.Langlands.ParamRestriction
import OAI.NumberTheory.Langlands.Param.Unitary
import OAI.NumberTheory.Langlands.FRep.NoSmall
import OAI.NumberTheory.Langlands.FRep.UnitaryCriterion

/-!
# The inflation convention for relative Weil representations
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Relative

open GW Function Topology

variable {F : Type} [Field F] [NumberField F] (i : ClosureHom ℚ F)

/-- This, applied also at `T = U ⊓ V`, gives equivalence with
identification after passage to a joint level. -/
theorem inflation_eq_iff {U V : Cut F}
    (X : Param (Rel i U)) (Y : Param (Rel i V))
    (T : Cut F) (h : T ≤ U) (h' : T ≤ V) :
    X.comp (proj i U) = Y.comp (proj i V) ↔ X.comp (down i h) = Y.comp (down i h') := by
  have eq (U) (h : T ≤ U) : proj i U = (down i h).comp (proj i T) :=
    DFunLike.ext _ _ fun z => (down_proj i h z).symm
  rw [eq U h, eq V h', ← Param.comp_comp, ← Param.comp_comp]
  exact (Param.comp_injective_of_denseRange _ (proj_surjective i T).denseRange).eq_iff

theorem inflation_properties (U : Cut F) (X : Param (Rel i U)) :
    (X.comp (proj i U)).dim = X.dim ∧
    ((X.comp (proj i U)).Simple ↔ X.Simple) ∧
    ((X.comp (proj i U)).Unitary ↔ X.Unitary) := by
  have hs := proj_surjective i U
  refine ⟨X.dim_comp _, X.simple_comp_of_denseRange _ hs.denseRange, ?_, fun h => h.comp _⟩
  intro hu
  have hc := (X.rep_comp_of_denseRange _ hs.denseRange).unitary.mp hu
  refine (FRep.UNITARY_iff _).mpr ⟨X.isContinuous_rep, fun x f => ?_⟩
  obtain ⟨C, h⟩ := hc.bounded x f
  exact ⟨C, hs.forall.mpr h⟩

theorem exists_inflation [GlobalWeilLaws] (X : Param (GW i)) :
    ∃ U, ∃ Y : Param (Rel i U), Y.comp (proj i U) = X := by
  obtain ⟨S, hS, hs⟩ := X.isContinuous_rep.exists_small
  obtain ⟨U, hU⟩ := small i hS
  refine ⟨U, (Param.exists_comp_iff _ (QuotientGroup.isQuotientMap_mk _) X).mpr ?_⟩
  exact fun z hz => hs _ hU ((QuotientGroup.eq_one_iff z).mp hz)

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Relative
