module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.MatrixNorm

/-!
## Vector criterion

Backing for *Arithmetic estimates* A.1. Augments the API in
`Schanuel.ThermalPrice`, `PadicSchanuel.LocalWeights`.

See also Superheat. Includes adaptations as indicated; see source modules also for credits.
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests

open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open scoped Matrix Classical Kronecker

variable {X Y F : Type} [Field F] [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue F]

-- Generalizing VolumeComparison.OperatorBound
/-- Operator norm bound characterized on vectors. -/
lemma test_vec [Fintype X] [Fintype Y] (M : Matrix X Y F) (a : ℝ) :
    OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.EntrywiseNormBound M a ↔ 0 ≤ a ∧ ∀ y, OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.vectorSupNorm (M *ᵥ y) ≤ a * OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.vectorSupNorm y :=
  ⟨fun h => ⟨h.1, h.mulVec⟩, fun h => ⟨h.1, fun i j => by
    simpa using (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.norm_le_vectorSupNorm _ i).trans (h.2 (Pi.single j 1))⟩⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests
