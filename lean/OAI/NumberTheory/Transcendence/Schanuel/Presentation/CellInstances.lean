module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellGeometry

/-!
# Fallback instance match for spaces

Instance search for a register with reducible constructor (e.g. product)
can fail due to reduction of a structure projection pointwise.
Here we explicitly suppress discrimination on such a parameter.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace Presentation

open ShiftedLattice

variable {ι : Type} [Sound]

instance (priority := low) originFlex (W : Env ι) (X : Reg ι) :
    IsOrigin (X := no_index (Floor W X)) (origin W X) :=
  inferInstanceAs (IsOrigin (origin W X))

instance (priority := low) spaceFlex (W : Env ι) (X : Reg ι) :
    CAT.Space (Component (X := no_index (Floor W X)) (origin W X)) :=
  inferInstanceAs (CAT.Space (Space W X))

instance (priority := low) completeFlex (W : Env ι) (X : Reg ι) :
    CompleteSpace (Component (X := no_index (Floor W X)) (origin W X)) :=
  inferInstanceAs (CompleteSpace (Space W X))
