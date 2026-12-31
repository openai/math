module

public import OAI.NumberTheory.Langlands.HeckeChar.GlobalNormPow
import OAI.NumberTheory.Langlands.HeckeUnitary
import OAI.NumberTheory.Langlands.NormOneIdeleClassCompactness

/-!
# Unitary normalization of Hecke characters
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeChar

open Analysis.Langlands Langlands

variable {F : Type} [Field F] [NumberField F]
variable (χ : HeckeChar F)

theorem norm_apply (x : IdeleClass F) :
    ‖(χ x : ℂ)‖ = (IdeleClass.modulus F x : ℝ) ^ χ.exponent := by
  obtain ⟨⟨u,t⟩, rfl⟩ := (IdeleClass.splitEquiv F).surjective x
  have hu : ‖(χ u : ℂ)‖ = 1 := by
    let incl : IdeleClass.modOne F →ₜ* IdeleClass F :=
      ⟨(IdeleClass.modOne F).subtype, continuous_subtype_val⟩
    exact isUnitary_of_compact (χ.comp incl) u
  rw [IdeleClass.modulus_splitEquiv, IdeleClass.splitEquiv_apply]
  simp [hu, apply_split, norm_cpowHom, re_param]

theorem norm_onIdele (x : Idele F) :
    ‖(χ.onIdele x : ℂ)‖ = (Idele.modulus F x : ℝ) ^ χ.exponent := by
  rw [onIdele_apply, norm_apply, IdeleClass.modulus_mk]

@[simp] theorem exponent_localComponent (v : Place F) :
    (χ.localComponent v).exponent = χ.exponent :=
  LocalChar.exponent_eq fun x ↦ by rw [localComponent_apply, norm_apply, IdeleClass.modulus_single]; rfl

theorem unitaryPart_localComponent (v : Place F) :
    (χ.localComponent v).unitaryPart = χ.unitaryPart.localComponent v := by
  simp [unitaryPart, LocalChar.unitaryPart]

theorem isUnitary_iff : χ.IsUnitary ↔ χ.exponent = 0 := by
  constructor
  · let v : Place F := Classical.ofNonempty
    rw [← exponent_localComponent χ v, ← LocalChar.isUnitary_iff]
    exact (·.localComponent v)
  · intro h x; simp [norm_apply, h]

@[simp] theorem localComponent_isUnitary_iff (v : Place F) :
    (χ.localComponent v).IsUnitary ↔ χ.IsUnitary := by
  rw [LocalChar.isUnitary_iff, isUnitary_iff, exponent_localComponent]

theorem isUnitary_of_param_eq_zero (h : χ.param = 0) : χ.IsUnitary := by
  simp [isUnitary_iff, exponent, h]

theorem isUnitary_of_isOfFinOrder (h : IsOfFinOrder χ) : χ.IsUnitary :=
  χ.isUnitary_of_param_eq_zero (param_eq_zero_of_isOfFinOrder h)

theorem unitaryPart_isUnitary : χ.unitaryPart.IsUnitary := by
  simp [isUnitary_iff, unitaryPart]

theorem isUnitary_normPow (s : ℂ) : (normPow F s).IsUnitary ↔ s.re = 0 := by
  simp [isUnitary_iff]

end OAI.NumberTheory.Langlands.HeckeChar
