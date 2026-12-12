module

public import OAI.NumberTheory.Vojta.Statements
public import Mathlib.RingTheory.RamificationInertia.Ramification

@[expose] public section
noncomputable section

open NumberField IsDedekindDomain

namespace OAI.NumberTheory.Vojta.Unbounded

/-- Base-field cost Bᵤ(F). -/
def cost (u : ℝ) (F : Type) [Field F] [NumberField F] : ℝ :=
  (Module.finrank ℚ F : ℝ) ^ u * (1 + normalizedLogDiscriminant F)

/-- Relative ramification T(E/F). -/
def charge (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] : ℝ :=
  (∑ᶠ w : HeightOneSpectrum (𝓞 E),
    ((w.asIdeal.ramificationIdx (𝓞 F) : ℝ) - 1) * Real.log w.asIdeal.absNorm)
    / Module.finrank ℚ E

end OAI.NumberTheory.Vojta.Unbounded
