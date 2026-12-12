module

public import OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.FullRegister.Liftable

/-!
# Digital Maxwell lift of the activations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

/-- Auxiliary endpoint for fullTest. -/
class ScalarTest.Lift : Prop where
  fullTest_liftable {ι : Type} {M : DigitScale ι} [StateSpace.Facts] [Microstates.Ready]
    (W : ScalarTest M) (s : Bool) : FullRegister.Liftable (W.fullTest s)

namespace ScalarTest

export ScalarTest.Lift (fullTest_liftable)

end ScalarTest

end OAI.NumberTheory.Transcendence.Schanuel
