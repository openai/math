module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Variable
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Slide

/-!
# Year width variation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Variable

open Supply PIT
variable {L : Ac.{0}} [Tensor L]
variable {S : Script} {X : Type}


variable (v : Variable L S X)

abbrev Slide (x y : X) :=
  Bench.Eye.Slide (v.lamp x).eye (v.lamp y).eye

/-- Scalable slides on positive widths. -/
def Grows (a : X → ℝ) : Prop :=
  ∀ x y, 0 < a x → a x ≤ a y → ∃ s : v.Slide x y, s.Valid (a x / a y)

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Variable
