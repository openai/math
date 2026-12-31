module

public import OAI.NumberTheory.Langlands.ProfileFiber
public import OAI.NumberTheory.Langlands.Profile.Crossing
import OAI.NumberTheory.Langlands.Profile.InteractionLemmas
import OAI.NumberTheory.Langlands.Profile.Conv
import OAI.NumberTheory.Langlands.Profile.Translate

/-! Fiber masses and interactions. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Profile

open _root_.MeasureTheory Set _root_.Topology TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {X : Type*} [TopologicalSpace X] [T2Space X] [MulAction (TimeGroup G) X] [ContinuousSMul (TimeGroup G) X]
  (A B : Profile G) (x y : X)

lemma mass_crossing : (A.crossing B).mass = A.moment * B.mass := by
  have : A.crossing B = A.adjoint.convolve B := coe_injective (interaction_eq_mulConv A B)
  rw [this, mass_convolve, adjoint, mass_check, moment_eq_mass_weight]

lemma crossing_right (z : TimeGroup G) :
    A.crossing (B.right z) = (A.crossing B).right z := by
  ext
  simp [crossing_apply,interaction,mul_assoc]

lemma fiber_crossing :
    (A.crossing B).fiber x y = ∫ a, (A.weight 1) a * B.fiber x (a • y) ∂kappa G := by
  by_cases hy : y ∈ MulAction.orbit (TimeGroup G) x
  · obtain ⟨z,rfl⟩ := hy
    dsimp
    rw [fiber_smul]
    simp_rw [crossing_apply,interaction]
    rw [integral_integral_swap]
    · apply integral_congr_ae
      refine .of_forall fun a => ?_
      dsimp
      rw [integral_const_mul, ← mul_smul, fiber_smul, one_mul,
        mul_comm (A a) (scale a)]
      simp_rw [mul_assoc,scale]
    · rw [integrable_prod_iff]
      · refine ⟨.of_forall (fun d => integrable_interaction_row A B (z * d)), ?_⟩
        have hn (a b) : ‖A a * scale a * B b‖ = A a * scale a * B b :=
          Real.norm_of_nonneg (mul_nonneg (mul_nonneg (A.nonneg _) (scale_pos _).le) (B.nonneg _))
        simp_rw [Function.uncurry, hn]
        exact (A.crossing B).integrable_coset _ z
      · apply Measurable.aestronglyMeasurable
        unfold Function.uncurry
        exact ((A.measurable.comp measurable_snd).mul
          (continuous_scale.measurable.comp measurable_snd)).mul
          (B.measurable.comp (by fun_prop))
  · have hn (a : TimeGroup G) : B.fiber x (a • y) = 0 := by
      apply fiber_off
      rintro ⟨z,hz⟩
      exact hy ⟨a⁻¹*z, by change z • x = _ at hz; simp [mul_smul,hz]⟩
    simp [fiber_off _ _ _ hy,hn]

variable [MeasurableSpace X] [BorelSpace X] [T2Space G]

lemma fiber_integral_mul {p : ℝ} (hp : HasPeriod (stab G x) p)
    {μ : Measure X} [IsProbabilityMeasure μ] [SMulInvariantMeasure (TimeGroup G) X μ]
    (hae : ∀ᵐ y ∂μ, y ∈ MulAction.orbit (TimeGroup G) x)
    {f : X → ℝ} (hf : Measurable f) (hn : 0 ≤ f) :
    ∫ y, A.fiber x y * f y ∂μ = ∫ a, A a * f (a • x) ∂kappa G := by
  have h₁ : Measurable (fun y => A.fiber x y * f y) := (A.fiber_measurable x).mul hf
  have h₂ : Measurable (fun a => A a * f (a • x)) := A.measurable.mul (hf.comp (by fun_prop))
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun y => mul_nonneg (A.fiber_nonneg _ _) (hn _))
          h₁.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (.of_forall fun y => mul_nonneg (A.nonneg _) (hn _))
          h₂.aestronglyMeasurable,
      hp.orbit_disintegration x hae h₁.ennreal_ofReal h₂.ennreal_ofReal]
  intro z
  rw [ENNReal.ofReal_mul (A.fiber_nonneg ..), ofReal_fiber]
  simp_rw [ENNReal.ofReal_mul (A.nonneg _), mul_smul, smul_stab]
  rw [lintegral_mul_const]; exact (A.measurable.comp (measurable_const.mul measurable_subtype_coe)).ennreal_ofReal

lemma fiber_crossing_integral {p : ℝ} (hp : HasPeriod (stab G y) p)
    {μ : Measure X} [IsProbabilityMeasure μ] [SMulInvariantMeasure (TimeGroup G) X μ]
    (hae : ∀ᵐ z ∂μ, z ∈ MulAction.orbit (TimeGroup G) y) :
    (A.crossing B).fiber x y = ∫ z, (A.weight 1).fiber y z * B.fiber x z ∂μ := by
  rw [fiber_crossing, fiber_integral_mul _ _ hp hae (B.fiber_measurable _) (B.fiber_nonneg _)]

end OAI.NumberTheory.Langlands.Profile
