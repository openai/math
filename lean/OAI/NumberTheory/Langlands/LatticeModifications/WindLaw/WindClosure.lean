module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wind
import OAI.NumberTheory.Langlands.LatticeModifications.WindProof

/-! # Activation of WindLaw -/

namespace OAI.NumberTheory.Langlands.LatticeModifications

public theorem WindLaw.proved : WindLaw := by
  exact wind_law

end OAI.NumberTheory.Langlands.LatticeModifications
