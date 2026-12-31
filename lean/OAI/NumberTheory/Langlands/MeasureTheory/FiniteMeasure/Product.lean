module
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public section

open Filter Topology TopologicalSpace

namespace OAI.NumberTheory.Langlands.MeasureTheory.FiniteMeasure
open _root_.MeasureTheory _root_.MeasureTheory.FiniteMeasure

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

private lemma nonempty_of_nonzero {μ : FiniteMeasure α} (h : μ ≠ 0) : Nonempty α := by
  by_contra! he
  exact h (by ext s; rw [show s = ∅ by ext x; exact isEmptyElim x]; simp)

theorem prod_eq_mass_normalize [Nonempty α] [Nonempty β]
    (μ : FiniteMeasure α) (ν : FiniteMeasure β) :
    μ.prod ν = (μ.mass * ν.mass) •
      (μ.normalize.prod ν.normalize).toFiniteMeasure := by
  conv_lhs =>
    rw [self_eq_mass_smul_normalize μ, self_eq_mass_smul_normalize ν]
  apply Subtype.ext
  rw [mul_smul]
  simp only [val_eq_toMeasure, toMeasure_prod, toMeasure_smul]
  rw [Measure.prod_smul_left, Measure.prod_smul_right]
  rfl

variable [TopologicalSpace α] [TopologicalSpace β] [SecondCountableTopology α]
    [SecondCountableTopology β] [PseudoMetrizableSpace α] [PseudoMetrizableSpace β]
    [OpensMeasurableSpace α] [OpensMeasurableSpace β]

theorem tendsto_prod {ι : Type*} {l : Filter ι}
    {μ : FiniteMeasure α} {ν : FiniteMeasure β}
    {M : ι → FiniteMeasure α} {N : ι → FiniteMeasure β}
    (hM : Tendsto M l (𝓝 μ)) (hN : Tendsto N l (𝓝 ν)) :
    Tendsto (fun i => (M i).prod (N i)) l (𝓝 (μ.prod ν)) := by
  have h := hM.mass.mul hN.mass
  by_cases h0 : μ.mass * ν.mass = 0
  · rw [show μ.prod ν = 0 from (mass_zero_iff _).mp (by rwa [mass_prod])]
    apply tendsto_zero_of_tendsto_zero_mass
    simpa only [mass_prod, h0] using h
  rw [← Ne, mul_ne_zero_iff, mass_nonzero_iff, mass_nonzero_iff] at h0
  have := nonempty_of_nonzero h0.1
  have := nonempty_of_nonzero h0.2
  simp_rw [prod_eq_mass_normalize]
  apply h.smul
  have hp := ProbabilityMeasure.toFiniteMeasure_continuous.comp (ProbabilityMeasure.continuous_prod
    (α := α) (β := β))
  exact (hp.tendsto _).comp
    ((tendsto_normalize_of_tendsto hM h0.1).prodMk_nhds (tendsto_normalize_of_tendsto hN h0.2))

theorem continuous_prod :
    Continuous (fun m : FiniteMeasure α × FiniteMeasure β => m.1.prod m.2) :=
  continuous_iff_continuousAt.mpr fun _ =>
    tendsto_prod (continuous_fst.tendsto _) (continuous_snd.tendsto _)

end OAI.NumberTheory.Langlands.MeasureTheory.FiniteMeasure
