module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.GammaDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.AlgorithmDefs

/-!
# Statement of the relation algorithm with Γ-values (Paper 1 thm:A-gamma)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.KZ.Gamma

open Effective Relations
open scoped Classical


/-- Right alternative: rational Gamma argument (numerator and denominator). -/
abbrev Input := PeriodCode ⊕ RatCode

def decode : Input → Option ℂ
  | .inl p => period p
  | .inr r => if nonpole (decodeRat r) then some (gamma (decodeRat r)) else none

set_option synthInstance.maxSize 500 in
/-- Computing all period relations, allowing input of Gamma values
at rational nonpoles as well. -/
def GammaAlgorithm : Prop :=
  Function.Surjective decodeRat ∧ Algorithm decode

end OAI.NumberTheory.Transcendence.KZ.Gamma
