module

public import OAI.NumberTheory.Langlands.GM.Lie
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Kernel and local logarithm facts for matrix exponential.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM

open Matrix
variable {ι J J' : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  [Fintype J'] [DecidableEq J']
local notation "A" => Matrix ι ι ℂ
local notation "B" => Matrix J J ℂ

open NormedSpace Filter Topology
open scoped Matrix.Norms.Operator


private def slopeExp (X : A) : A := ∫ t in (0 : ℝ)..1, exp (t • X)

private theorem slope_mul (X : A) : slopeExp X * X = exp X - 1 := by
  let r := (ContinuousLinearMap.mul ℝ A).flip X
  have hc : Continuous fun t : ℝ => exp (t • X) :=
    exp_continuous.comp (continuous_id.smul continuous_const)
  change r (∫ t in (0 : ℝ)..1, exp (t • X)) = _
  rw [← r.intervalIntegral_comp_comm (hc.intervalIntegrable ..),
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f' := fun t => r (exp (t • X)))
      (f := fun t => exp (t • X)) (fun t _ => hasDerivAt_exp_smul_const X t)
      ((r.continuous.comp hc).intervalIntegrable ..),
    one_smul, zero_smul, exp_zero]

lemma exp_fixed {X : A} {v : ι → ℂ} (h : X *ᵥ v = 0) : exp X *ᵥ v = v := by
  have : (exp X - 1) *ᵥ v = 0 := by rw [← slope_mul, ← mulVec_mulVec, h, mulVec_zero]
  rwa [sub_mulVec, one_mulVec, sub_eq_zero] at this

theorem eventually_of_exp_fixed :
    ∀ᶠ (X : A) in 𝓝 0, ∀ v, exp X *ᵥ v = v → X *ᵥ v = 0 := by
  have hc : Continuous (slopeExp (ι := ι)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun X : A => fun t => exp (t • X))
      (exp_continuous.comp (continuous_snd.smul continuous_fst)) _ _
  have hu : ∀ᶠ (X : A) in 𝓝 0, IsUnit (slopeExp X) := by
    apply (Units.isOpen.preimage hc).mem_nhds
    simp [slopeExp]
  filter_upwards [hu] with X h v hv
  have hh : h.unit.val *ᵥ (X *ᵥ v) = 0 := by
    rw [h.unit_spec, mulVec_mulVec, slope_mul, sub_mulVec, one_mulVec, hv, sub_self]
  have hh' := congrArg (fun w => h.unit⁻¹.val *ᵥ w) hh
  rwa [mulVec_mulVec, Units.inv_mul, one_mulVec, mulVec_zero] at hh'

theorem of_exp_fixed {X : A} {v : ι → ℂ} (h : ∀ z : ℂ, exp (z • X) *ᵥ v = v) :
    X *ᵥ v = 0 := by
  have ht : Tendsto (fun z : ℂ => z • X) (𝓝[≠] 0) (𝓝 0) :=
    zero_smul ℂ X ▸ (continuous_id.smul continuous_const).continuousAt.mono_left nhdsWithin_le_nhds
  obtain ⟨z,hz,hX⟩ := (eventually_mem_nhdsWithin.and (ht.eventually eventually_of_exp_fixed)).exists
  have hh := hX v (h z)
  rw [smul_mulVec, smul_eq_zero] at hh
  exact hh.resolve_left hz

theorem eventually_exists_uexp {P : A → Prop} (h : ∀ᶠ X in 𝓝 0, P X) :
    ∀ᶠ g in 𝓝 (1 : Aˣ), ∃ X, P X ∧ uexp X = g := by
  have hd : HasStrictFDerivAt exp (ContinuousLinearEquiv.refl ℂ A).toContinuousLinearMap 0 :=
    hasStrictFDerivAt_exp_zero
  have hm : ∀ᶠ Y : A in 𝓝 1, ∃ X, P X ∧ exp X = Y := by
    erw [← exp_zero, ← hd.map_nhds_eq_of_equiv]
    exact h.mono fun X hX => ⟨X,hX,rfl⟩
  filter_upwards [((Units.continuous_val (M := A)).tendsto 1).eventually hm] with g hg
  obtain ⟨X,hX,e⟩ := hg
  exact ⟨X,hX,Units.ext e⟩
