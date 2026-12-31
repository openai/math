module

public import OAI.NumberTheory.Langlands.WDSize
import Mathlib.NumberTheory.NumberField.House

/-!
# Norm inequalities and integrality
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

variable {k : Type*} [Field k] [CharZero k]
  {x : k} {r s : ℝ}

theorem HasAllNorm.nonneg (h : HasAllNorm x r) : 0 ≤ r := h.le.nonneg

theorem HasAllNorm.le_of (h : HasAllNorm x r) (h' : AllNormLe x s) : r ≤ s := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ _ (minpoly.degree_pos h.1.isIntegral).ne'
  exact (h.2 z hz).symm.le.trans (h'.2 z hz)


theorem AllNormLe.pos (h : AllNormLe x r) (hx : x ≠ 0) : 0 < r := by
  let F := IntermediateField.adjoin ℚ ({x} : Set k)
  let X : F := ⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩
  have : FiniteDimensional ℚ F := IntermediateField.adjoin.finiteDimensional h.1.isIntegral
  let σ : F →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hn : X ≠ 0 := fun e => hx (congrArg Subtype.val e)
  have hX : AllNormLe X r := (allNormLe_map_iff F.val).mp h
  exact lt_of_lt_of_le (norm_pos_iff.mpr ((map_ne_zero σ).mpr hn)) (hX.map σ).norm_le

theorem AllNormLe.one_le (h : AllNormLe x r) (hint : IsIntegral ℤ x) (hx : x ≠ 0) : 1 ≤ r := by
  let F := IntermediateField.adjoin ℚ ({x} : Set k)
  have : FiniteDimensional ℚ F := IntermediateField.adjoin.finiteDimensional h.1.isIntegral
  have := NumberField.of_module_finite ℚ F
  let X : F := ⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩
  let i := F.val.toRingHom.toIntAlgHom
  let a : NumberField.RingOfIntegers F := ⟨X, (isIntegral_algHom_iff i i.injective).mp hint⟩
  have hn : a ≠ 0 := fun e => hx (congrArg (fun y => y.val.val) e)
  obtain ⟨σ, hσ⟩ := NumberField.exists_conjugate_one_le_norm hn
  have hX : AllNormLe X r := (allNormLe_map_iff F.val).mp h
  exact hσ.trans (hX.map σ).norm_le

theorem HasAllNorm.pos (h : HasAllNorm x r) (hx : x ≠ 0) : 0 < r :=
  h.le.pos hx

theorem HasAllNorm.one_le (h : HasAllNorm x r) (hint : IsIntegral ℤ x) (hx : x ≠ 0) : 1 ≤ r :=
  h.le.one_le hint hx

theorem hasAllNorm_of_le (hx : x ≠ 0) (h : AllNormLe x r) (hi : AllNormLe x⁻¹ r⁻¹) :
    HasAllNorm x r := by
  let F := IntermediateField.adjoin ℚ ({x} : Set k)
  let X : F := ⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩
  have : FiniteDimensional ℚ F := IntermediateField.adjoin.finiteDimensional h.1.isIntegral
  have hX : AllNormLe X r := (allNormLe_map_iff F.val).mp h
  have hiX : AllNormLe X⁻¹ r⁻¹ := (allNormLe_map_iff F.val).mp hi
  suffices h' : HasAllNorm X r from h'.map F.val
  rw [hasAllNorm_iff]
  intro σ
  have hn : X ≠ 0 := fun e => hx (congrArg Subtype.val e)
  refine le_antisymm (hX.map σ).norm_le ?_
  rw [← inv_le_inv₀ (norm_pos_iff.mpr ((map_ne_zero σ).mpr hn)) (h.pos hx),
    ← norm_inv, ← map_inv₀]
  exact (hiX.map σ).norm_le

theorem HasAllNorm.div {y : k} (h : HasAllNorm x r) (h' : HasAllNorm y s) :
    HasAllNorm (x / y) (r / s) := by
  simpa only [div_eq_mul_inv] using h.mul h'.inv

end OAI.NumberTheory.Langlands
