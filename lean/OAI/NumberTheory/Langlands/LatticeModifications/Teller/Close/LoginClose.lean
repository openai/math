module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.EntryAPI
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.LoginProof
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ToolsClosure

/-! Closure. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close

public theorem login : PIT.LoginLaw := by
  have := PIT.shadeTools
  exact PIT.loginLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close
