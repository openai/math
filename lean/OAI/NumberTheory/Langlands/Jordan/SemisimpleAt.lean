module

public import OAI.NumberTheory.Langlands.Jordan.Defs

/-!
# Semisimplicity at an eigenvalue
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Jordan

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- No nontrivial Jordan block at x. -/
def SemisimpleAt (A : Module.End k V) (x : k) : Prop :=
  A.maxGenEigenspace x = A.eigenspace x

end OAI.NumberTheory.Langlands.Jordan
