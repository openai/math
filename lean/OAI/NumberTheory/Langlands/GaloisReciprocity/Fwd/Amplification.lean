module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Amplify
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimePlaces.PlacesValid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Weave

/-! Discharge amplification via passive tensoring. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open Set _root_.MeasureTheory

theorem haveAmplification
    (bases : ∀ A : Base, A.Valid → A.R.NeutralTensor ∧ A.P.Valid ∧
      ∀ d : ℝ, 0 < d → ∃ D : A.R.Bundle, D.Neutral ∧ D.rank = d) :
    HaveAmplification := by
  intro A v L U d T σ pd valid width mult proj
  obtain ⟨tn,p,r⟩ := bases A v
  obtain ⟨D,n,rfl⟩ := r d pd
  have pu := p.mono (subset_univ U)
  have := windowUp
  refine ⟨fun i => (T i).passive D, ⟨fun i => (valid i).passive pu n pd, width,
    fun i => (SlotTape.mult_passive ..).trans (mult i), ?_⟩, fun i => ⟨?_, ?_, ?_⟩⟩
  · intro j k h
    obtain ⟨f,g⟩ := proj h
    exact ⟨_, g.passive D⟩
  · exact (valid i).law_lensPair_passive pu pd
  · intro _ _ _ h
    exact h.up n
  · intro _ _ _ _ _ _ h
    exact h.passive n

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
