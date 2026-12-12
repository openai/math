module

public import OAI.NumberTheory.Transcendence.Geo.SA.EffDefs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! # Semialgebraic coordinates on matrices

On units we use coordinates both of the value and the inverse.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Geo.SACoord

variable {R : Type*} [SACoord R]

instance {m n : Type*} : SACoord (Matrix m n R) :=
  inferInstanceAs (SACoord (m → n → R))

instance [Monoid R] : SACoord Rˣ where
  isCoord f := ∃ g : R × R → ℝ, isCoord g ∧ f = fun u ↦ g (u.val, u.inv)

end Geo.SACoord

namespace Effective.SACode

variable {R : Type} [SACode R]

instance {m n : Type} [ERep m] [ERep n] : SACode (Matrix m n R) :=
  inferInstanceAs (SACode (m → n → R))

instance [Monoid R] : SACode Rˣ where
  vars := vars (R × R)
  rep := inferInstance
  eval u := eval (u.val, u.inv)

end Effective.SACode

end OAI.NumberTheory.Transcendence
