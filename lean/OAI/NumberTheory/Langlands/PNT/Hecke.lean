module

public import OAI.NumberTheory.Langlands.HeckePNT
import OAI.NumberTheory.Langlands.PNT.HeckeVP.HeckeRegion
import OAI.NumberTheory.Langlands.GlobalTateClosure
import OAI.Analysis.Langlands.HadamardClosure
import OAI.NumberTheory.Langlands.PNT.ClosureEuler

/-!
# Hecke closure
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.PNT

open Analysis.Langlands

theorem heckePNT : HeckePNT := by
  exact @HeckeVP.law globalTate hadamard eulerPNT

theorem idealTheorem : IdealTheorem := heckePNT.toIdealTheorem

theorem primeTheorem : PrimeTheorem := idealTheorem.toPrimeTheorem

end OAI.NumberTheory.Langlands.PNT
