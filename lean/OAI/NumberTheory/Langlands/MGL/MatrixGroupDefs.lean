module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Matrix groups: abbreviation

`MGL n R` abbreviates `GL (Fin n) R`. `MGL` reexports `det`, `scalar`, `map`
from `Matrix.GeneralLinearGroup`; these three thus take a parameter `n` of type
`Type*` (e.g. `MGL.scalar (Fin n)`).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

/-- `GL (Fin n) R`. -/
abbrev MGL (n : ℕ) (R : Type) [Semiring R] := GL (Fin n) R

namespace MGL

export Matrix.GeneralLinearGroup (det scalar map)

end MGL
end OAI.NumberTheory.Langlands
