module

public import OAI.NumberTheory.Langlands.Profile.Interaction
import OAI.NumberTheory.Langlands.Profile.InteractionLemmas
import OAI.NumberTheory.Langlands.Profile.Conv

/-! Interaction as a profile. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Profile

open TimeGroup TopologicalSpace

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [SecondCountableTopology G]
  (A B : Profile G)

/-- Cost profile of a crossing. -/
def crossing : Profile G where
  toFun := A.interaction B
  isSignal := by
    rw [interaction_eq_mulConv]
    exact (A.adjoint.convolve B).isSignal
  nonneg := by exact interaction_nonneg A B

lemma crossing_apply (x : TimeGroup G) : A.crossing B x = A.interaction B x := rfl

lemma continuous_interaction : Continuous (A.interaction B) := by
  rw [interaction_eq_mulConv]
  exact continuous_convolve ..

lemma continuous_crossing : Continuous (A.crossing B) :=
  continuous_interaction ..

end OAI.NumberTheory.Langlands.Profile
