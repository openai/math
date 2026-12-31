module
import OAI.NumberTheory.Langlands.LatticeModifications.Press
import OAI.NumberTheory.Langlands.DG.DeepClose
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Push

/-!
# Closure of tester relief law
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

theorem havePushLaw : Test.PushLaw := by
  let := DG.roofLaw
  exact Test.Relief.law

end OAI.NumberTheory.Langlands.LatticeModifications
