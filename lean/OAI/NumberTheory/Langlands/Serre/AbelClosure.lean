module

public import OAI.NumberTheory.Langlands.Serre.AbelDefs
import OAI.NumberTheory.Langlands.Serre.Exists
import OAI.NumberTheory.Langlands.Covers.CoverRealize

namespace OAI.NumberTheory.Langlands.Serre

universe u

/-- Unconditional availability of Serre quotients. -/
public instance available : Available.{u} := available_of_realization

end OAI.NumberTheory.Langlands.Serre
