module

public import OAI.NumberTheory.Langlands.LocalChar.Exponent
public import OAI.NumberTheory.Langlands.ContinuousMonoidHom.ContinuousMonoidHomApply

/-! Unramified characters. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LocalChar

variable {K : Type} [NontriviallyNormedField K]

/-- A character trivial on elements of norm one. -/
def Unramified (χ : LocalChar K) : Prop :=
  ∀ x : Kˣ, ‖(x : K)‖ = 1 → χ x = 1

variable {χ η : LocalChar K}

@[simp] theorem unramified_one : Unramified (K := K) 1 := fun _ _ ↦ rfl

theorem Unramified.mul (h : χ.Unramified) (g : η.Unramified) : (χ * η).Unramified :=
  fun x hx ↦ by rw [ContinuousMonoidHom.mul_apply, h x hx, g x hx, mul_one]

theorem Unramified.inv (h : χ.Unramified) : χ⁻¹.Unramified :=
  fun x hx ↦ by rw [ContinuousMonoidHom.inv_apply, h x hx, inv_one]

theorem Unramified.div (h : χ.Unramified) (g : η.Unramified) : (χ / η).Unramified := by
  rw [div_eq_mul_inv]; exact h.mul g.inv

theorem Unramified.pow (h : χ.Unramified) (n : ℕ) : (χ ^ n).Unramified :=
  fun x hx ↦ by rw [ContinuousMonoidHom.pow_apply, h x hx, one_pow]

theorem Unramified.zpow (h : χ.Unramified) (n : ℤ) : (χ ^ n).Unramified :=
  fun x hx ↦ by rw [ContinuousMonoidHom.zpow_apply, h x hx, one_zpow]

@[simp] theorem unramified_inv : χ⁻¹.Unramified ↔ χ.Unramified :=
  ⟨fun h ↦ by rw [← inv_inv χ]; exact h.inv, .inv⟩

theorem unramified_mul_iff_left (g : η.Unramified) :
    (χ * η).Unramified ↔ χ.Unramified :=
  ⟨fun h ↦ by simpa using h.div g, fun h ↦ h.mul g⟩

theorem unramified_mul_iff_right (h : χ.Unramified) :
    (χ * η).Unramified ↔ η.Unramified := by rw [mul_comm χ η, unramified_mul_iff_left h]

theorem Unramified.eq_of_norm_eq (h : χ.Unramified) {x y : Kˣ}
    (e : ‖(x : K)‖ = ‖(y : K)‖) : χ x = χ y := by
  rw [← div_eq_one, ← map_div]
  apply h
  rw [Units.val_div_eq_div_val, norm_div, e, div_self (norm_ne_zero_iff.mpr y.ne_zero)]

variable [LocalFld K]

@[simp] theorem unramified_normPow (s : ℂ) : (normPow K s).Unramified :=
  fun x hx ↦ Units.ext (by simp [coe_normPow, coe_modulus, hx])

@[simp] theorem unramified_mul_normPow (s : ℂ) :
    (χ * normPow K s).Unramified ↔ χ.Unramified :=
  unramified_mul_iff_left (unramified_normPow _)

end OAI.NumberTheory.Langlands.LocalChar
