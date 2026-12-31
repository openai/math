module

public import OAI.NumberTheory.Langlands.BandPhase

/-!
# Uniform and disjoint folded phase occupations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.PhaseData

variable {G : Type*} (P : PhaseData G)

/-- Same total order at all phase positions along each circle. -/
def Uniform (x : StepProfile G) : Prop :=
  ∀ s t r, P.fold x s r = P.fold x t r

/-- Do not overlap at any phase position (including after folding). -/
def Apart (x y : StepProfile G) : Prop :=
  ∀ s r, P.fold x s r = 0 ∨ P.fold y s r = 0

end OAI.NumberTheory.Langlands.PhaseData
