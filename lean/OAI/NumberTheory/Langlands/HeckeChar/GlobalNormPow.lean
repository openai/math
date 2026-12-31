module

public import OAI.NumberTheory.Langlands.HeckeChar.GlobalExponent
public import OAI.NumberTheory.Langlands.LocalChar.Exponent
import OAI.NumberTheory.Langlands.ProductFormula

/-!
# Global norm powers
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeChar

open Analysis.Langlands

open scoped NNReal

variable {F : Type} [Field F] [NumberField F]
variable (χ η : HeckeChar F)

theorem param_eq_zero_iff : χ.param = 0 ↔ ∀ x : ℝ≥0ˣ, χ (IdeleClass.split F x) = 1 := by
  rw [← cpowHom_injective.eq_iff, cpowHom_param, cpowHom_zero, ContinuousMonoidHom.ext_iff]
  rfl

theorem param_eq_zero_iff_sectionTime :
    χ.param = 0 ↔ ∀ t : Multiplicative ℝ, χ (IdeleClass.sectionTime F t) = 1 := by
  rw [param_eq_zero_iff, negLogEquiv.symm.surjective.forall]
  simp only [IdeleClass.sectionTime_apply]

theorem param_eq_zero_iff_archScalar :
    χ.param = 0 ↔ ∀ x : ℝ≥0ˣ, χ (IdeleClass.archScalar F x) = 1 := by
  rw [param_eq_zero_iff]
  constructor
  · intro h x
    rw [IdeleClass.archScalar_eq_split, h]
  · intro h x
    rw [IdeleClass.split_apply, h]

@[simp] theorem param_normPow (s : ℂ) : (normPow F s).param = s := by
  apply cpowHom_injective
  ext x
  rw [cpowHom_param, normPow]
  simp

theorem normPow_injective : Function.Injective (normPow F) :=
  (Function.LeftInverse.injective (g := param) (param_normPow (F := F)))

@[simp] theorem exponent_normPow (s : ℂ) : (normPow F s).exponent = s.re := by
  simp [exponent]

@[simp] theorem localComponent_normPow (s : ℂ) (v : Place F) :
    (normPow F s).localComponent v = LocalChar.normPow _ s := by
  ext x
  rw [localComponent_apply, coe_normPow, IdeleClass.modulus_single]
  rfl

theorem isNormPow_iff : χ.IsNormPow ↔ χ = normPow F χ.param := by
  constructor
  · rintro ⟨s, rfl⟩; rw [param_normPow]
  · exact (⟨_, ·⟩)

theorem isNormPow_iff_modOne : χ.IsNormPow ↔ IdeleClass.modOne F ≤ χ.ker := by
  constructor
  · rintro ⟨s, rfl⟩ x hx
    change cpowHom _ (IdeleClass.modulus F _) = 1
    rw [(IdeleClass.mem_modOne F _).mp hx, map_one]
  · rw [isNormPow_iff]
    intro h
    apply ContinuousMonoidHom.ext
    intro x
    obtain ⟨⟨u,t⟩, rfl⟩ := (IdeleClass.splitEquiv F).surjective x
    change _ = cpowHom _ (IdeleClass.modulus F _)
    rw [IdeleClass.modulus_splitEquiv, IdeleClass.splitEquiv_apply]
    simp [apply_split, show χ u = 1 from h u.2]

@[simp] theorem isNormPow_one : IsNormPow (F := F) 1 := by simp [isNormPow_iff]

variable {χ η}

theorem IsNormPow.mul (h : χ.IsNormPow) (g : η.IsNormPow) : (χ * η).IsNormPow := by
  rcases h with ⟨s, rfl⟩
  rcases g with ⟨t, rfl⟩
  exact ⟨_, (normPow_add ..).symm⟩

theorem IsNormPow.inv (h : χ.IsNormPow) : χ⁻¹.IsNormPow := by
  rcases h with ⟨s, rfl⟩
  exact ⟨_, (normPow_neg ..).symm⟩

theorem IsNormPow.div (h : χ.IsNormPow) (g : η.IsNormPow) : (χ / η).IsNormPow := by
  rw [div_eq_mul_inv]; exact h.mul g.inv

@[simp] theorem isNormPow_inv : χ⁻¹.IsNormPow ↔ χ.IsNormPow :=
  ⟨fun h ↦ by simpa using h.inv, .inv⟩

@[simp] theorem param_pow (n : ℕ) : (χ ^ n).param = n * χ.param := by
  induction n with
  | zero => simp
  | succ n h => simp [pow_succ, h, add_mul]

@[simp] theorem param_zpow (n : ℤ) : (χ ^ n).param = n * χ.param := by
  cases n <;> simp
  ring

theorem param_eq_zero_of_isOfFinOrder (h : IsOfFinOrder χ) : χ.param = 0 := by
  obtain ⟨n, hn, he⟩ := h.exists_pow_eq_one
  have := congrArg param he
  simpa [Nat.ne_of_gt hn] using this

end OAI.NumberTheory.Langlands.HeckeChar
