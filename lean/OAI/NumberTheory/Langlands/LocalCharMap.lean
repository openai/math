module

public import OAI.NumberTheory.Langlands.LocalChar
public import OAI.NumberTheory.Langlands.LocalReciprocity.Reciprocity
public import OAI.NumberTheory.Langlands.Param.IndDefs
public import OAI.NumberTheory.Langlands.UnitaryDefs
import OAI.NumberTheory.Langlands.Param.IndMore
import OAI.NumberTheory.Langlands.Param.Unitary

/-!
# Local characters and Weil parameters under local reciprocity
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open GroupTheory.Langlands Langlands

open Langlands.Param Langlands.LocalWeil Langlands.LocalReciprocity

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
  {L : Type} [NontriviallyNormedField L] [LocalFld L]

@[simp] theorem LocalChar.detUnit_toParam (χ : LocalChar K) :
    χ.toParam.detUnit = χ.comp (classGeom K) :=
  detUnit_lineUnit _

theorem LocalChar.unitary_toParam_of_isUnitary {χ : LocalChar K} (hχ : χ.IsUnitary) :
    χ.toParam.Unitary :=
  (unitary_lineUnit _).mpr fun _ => hχ _

variable [LocalReciprocity]

theorem LocalChar.toParam_injective : Function.Injective (toParam (K := K)) := by
  intro χ ξ h
  have he := congr_arg Param.detUnit h
  rw [detUnit_toParam, detUnit_toParam] at he
  apply ContinuousMonoidHom.ext
  intro x
  obtain ⟨w,rfl⟩ := (isTopAb_classGeom K).surjective x
  exact DFunLike.congr_fun he w

theorem LocalChar.unitary_toParam (χ : LocalChar K) : χ.toParam.Unitary ↔ χ.IsUnitary := by
  refine ⟨fun h x => ?_, unitary_toParam_of_isUnitary⟩
  obtain ⟨w,rfl⟩ := (isTopAb_classGeom K).surjective x
  exact (unitary_lineUnit _).mp h w

theorem Param.exists_detUnit (P : Param (LocalWeil K)) :
    ∃ χ : LocalChar K, P.detUnit = χ.comp (classGeom K) := by
  exact ⟨(isTopAb_classGeom K).lift P.detUnit,
    ContinuousMonoidHom.ext fun w => ((isTopAb_classGeom K).lift_apply P.detUnit w).symm⟩

theorem Param.dim_eq_one_iff_localChar (P : Param (LocalWeil K)) :
    P.dim = 1 ↔ ∃ χ : LocalChar K, P = χ.toParam := by
  constructor
  · intro h
    obtain ⟨χ,hχ⟩ := P.exists_detUnit
    refine ⟨χ, (eq_lineUnit_of_dim_eq_one h).trans ?_⟩
    rw [hχ]
    rfl
  · rintro ⟨χ,rfl⟩
    exact χ.dim_toParam

variable (f : ClosureHom K L) (hf : Continuous f.base)

theorem LocalChar.comp_toParam (χ : LocalChar K) (ξ : LocalChar L)
    (h : ∀ x, ξ x = χ (f.base.normUnits x)) :
    χ.toParam.comp (LocalWeil.map f hf) = ξ.toParam := by
  ext w
  rw [char_comp, char_toParam, char_toParam, classGeom_map, h]

/-- Determinant of induction, in terms of reciprocity. -/
theorem Param.det_ind_map (P : Param (LocalWeil L)) (χ : LocalChar L)
    (h : P.detUnit = χ.comp (classGeom L)) (w : LocalWeil K) :
    (P.ind (LocalWeil.map f hf)).det w =
      ((1 : Param (LocalWeil L)).ind (LocalWeil.map f hf)).det w ^ P.dim *
        (χ (Units.map f.base.toMonoidHom (classGeom K w)) : ℂ) := by
  have hi : GoodInd (LocalWeil.map f hf) := ⟨isOpenEmbedding_map f hf, inferInstance⟩
  rw [det_ind _ hi, h, ← ver_classGeom f hf]
  exact congr_arg (fun z : ℂˣ => _ * (z : ℂ)) (map_ver _ _ χ.toMonoidHom _).symm

theorem LocalChar.det_ind_toParam (χ : LocalChar L) (w : LocalWeil K) :
    (χ.toParam.ind (LocalWeil.map f hf)).det w =
      ((1 : Param (LocalWeil L)).ind (LocalWeil.map f hf)).det w *
        (χ (Units.map f.base.toMonoidHom (classGeom K w)) : ℂ) := by
  rw [det_ind_map f hf _ χ χ.detUnit_toParam, dim_toParam, pow_one]

end OAI.NumberTheory.Langlands
