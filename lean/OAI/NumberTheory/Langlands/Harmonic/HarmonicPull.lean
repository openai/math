module

public import OAI.NumberTheory.Langlands.Harmonic.Basic
public import OAI.NumberTheory.Langlands.TimeGroup.Scale

/-!
# Harmonic pullback

`pull` is the **right** action; it scales norms by the half-exponential
and the symplectic form by the exponential.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

open scoped InnerProductSpace
open TimeGroup

variable {K : Type*} [Group K] [TopologicalSpace K] (H : Harmonic K)

lemma pull_apply (z : TimeGroup K) (x : H) :
    H.pull z x = Real.exp (z.1.toAdd / 2) • H.ρ z⁻¹ x := rfl

@[simp]
lemma pull_one : H.pull 1 = 1 := by simp [pull]

lemma pull_mul (z w : TimeGroup K) : H.pull (z * w) = H.pull w ∘L H.pull z := by
  ext x
  simp [pull, add_div, Real.exp_add, smul_smul]

lemma pull_J (z : TimeGroup K) (x : H) : H.pull z (H.quat.J x) = H.quat.J (H.pull z x) := by
  rw [pull, smul_apply, smul_apply, map_smulₛₗ, Complex.conj_ofReal, commute]

lemma commutes_pull (z : TimeGroup K) :
    H.quat.Commutes ((H.pull z).restrictScalars ℝ) :=
  (H.quat.commutes_iff _).mpr ⟨map_smul (H.pull z) _, H.pull_J z⟩

lemma norm_pull (z : TimeGroup K) (x : H) :
    ‖H.pull z x‖ = Real.exp (z.1.toAdd / 2) * ‖x‖ := by
  rw [pull_apply, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, H.unitary]

lemma inner_pull (z : TimeGroup K) (x y : H) :
    ⟪H.pull z x, H.pull z y⟫_ℂ = scale z * ⟪x, y⟫_ℂ := by
  let u : H →ₗᵢ[ℂ] H := ⟨(H.ρ z⁻¹).toLinearMap, H.unitary _⟩
  have hu : ⟪H.ρ z⁻¹ x, H.ρ z⁻¹ y⟫_ℂ = ⟪x, y⟫_ℂ := u.inner_map_map ..
  rw [pull, smul_apply, smul_apply, inner_smul_left, Complex.conj_ofReal, inner_smul_right,
    hu, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_halves, scale]

attribute [local instance] InnerProductSpace.complexToReal

lemma real_inner_pull (z : TimeGroup K) (x y : H) :
    ⟪H.pull z x, H.pull z y⟫_ℝ = scale z * ⟪x, y⟫_ℝ := by
  change (⟪H.pull z x, H.pull z y⟫_ℂ).re = _ * (⟪x, y⟫_ℂ).re
  simp [inner_pull]

lemma omega_pull (z : TimeGroup K) (x y : H) :
    H.quat.omega (H.pull z x) (H.pull z y) = scale z * H.quat.omega x y := by
  rw [QuatStr.omega_apply, ← pull_J, inner_pull, QuatStr.omega_apply]

lemma continuous_pull [IsTopologicalGroup K] (x : H) :
    Continuous fun z => H.pull z x := by
  simp_rw [pull_apply]
  have he : Continuous fun z : TimeGroup K => Real.exp (z.1.toAdd / 2) := by fun_prop
  exact he.smul ((H.continuous_ρ x).comp continuous_inv)

end OAI.NumberTheory.Langlands.Harmonic
