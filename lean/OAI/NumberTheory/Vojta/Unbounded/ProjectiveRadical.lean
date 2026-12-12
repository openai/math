module

public import Mathlib.NumberTheory.Height.NumberField

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded
open NumberField IsDedekindDomain

variable {ι E : Type} [Field E] [NumberField E]

/-- Absolute logarithmic projective height of a tuple. -/
def tupleHeight (a : ι → E) : ℝ :=
  Height.logHeight a / Module.finrank ℚ E

open Classical in
/-- Logarithmic radical: primes where the orders aren't all the same,
counted with log norm / absolute degree. -/
def radical (a : ι → E) : ℝ :=
  ∑ᶠ v : HeightOneSpectrum (𝓞 E),
    if ∀ i j, v.valuation E (a i) = v.valuation E (a j)
    then 0 else Real.log (Ideal.absNorm v.asIdeal) / Module.finrank ℚ E

end OAI.NumberTheory.Vojta.Unbounded
