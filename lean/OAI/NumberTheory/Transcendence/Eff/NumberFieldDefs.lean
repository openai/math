module

public import OAI.NumberTheory.Transcendence.Eff.RealDefs

/-!
# Presenting a number field

The name for a number field here is a list of generators (as algebraic
numbers, with fixed complex embedding). Elements are represented as usual
via `exactC`.

For coefficients, `coeffData` allows either this name or a flag saying to use
qbar.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

def genField (l : List qbar) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ ((Subtype.val : qbar → ℂ) '' {x | x ∈ l})

def nfData (K : IntermediateField ℚ ℂ) : ETask :=
  FIND l, K = genField l

def coeffField (l : Option (List qbar)) : IntermediateField ℚ ℂ :=
  l.elim qbar genField

def coeffData (K : IntermediateField ℚ ℂ) : ETask :=
  FIND l, K = coeffField l

end OAI.NumberTheory.Transcendence.Effective
