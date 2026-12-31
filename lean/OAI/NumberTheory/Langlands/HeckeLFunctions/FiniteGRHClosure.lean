module

public import OAI.NumberTheory.Langlands.GRH
import OAI.NumberTheory.Langlands.HeckeLFunctions.Finite
import OAI.NumberTheory.Langlands.ArithmeticIntersections.FrobClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArtinClosure
import OAI.NumberTheory.Langlands.FiniteArtinClosure
import OAI.NumberTheory.Langlands.GlobalTateClosure
import OAI.NumberTheory.Langlands.ExplicitResidue

/-!
# Finite-order GRH: closure via Frobenius
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

theorem finiteGRH : FiniteGRH := by
  let := globalTate
  let := EulerData.residueTheory
  let := _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.frobSpectrumTheory
  let := _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.artinComparison
  let := finiteArtinTheory
  exact finiteGRH_of_frob

end OAI.NumberTheory.Langlands.HeckeLFunctions
