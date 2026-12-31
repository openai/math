module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.HarmonicHeight
public import OAI.NumberTheory.Langlands.Harmonic.RingMass

/-!
# Scalar mass statements at height realizations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ED HeckeLFunctions

variable [Division] [HaveHeightSpectrum] [HaveHarmonic]
  {B : Base} [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid]

theorem scalar_mass :
    (∀ t, FiniteDimensional ℂ (T.heightRep.flow.lineSpace 0 t)) ∧
    (∀ A : ℝ, ∃ (r : ℝ) (s : Finset ℝ), ↑s ⊆ Set.Icc r (r+1) ∧
      A < ∑ t ∈ s, (T.harmonic.scalarMult t : ℝ)) ∧
    Set.Infinite {t | 0 < T.harmonic.scalarMult t} ∧
    ¬FiniteDimensional ℂ T.heightRep.field := by
  obtain ⟨h₁,h₂,h₃⟩ := T.harmonic.ring_mass
  exact ⟨h₁,h₂,h₃,T.harmonic.infinite_field⟩

theorem infinite_height : ¬FiniteDimensional ℂ T.harmonic := by
  intro h
  have : FiniteDimensional ℂ T.heightRep := h
  exact T.scalar_mass.2.2.2 (by infer_instance)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
