module

public import OAI.NumberTheory.Langlands.PNT.PNTEuler
import OAI.NumberTheory.Langlands.PNT.EulerEst.Certify
import OAI.Analysis.Langlands.HadamardClosure
import OAI.NumberTheory.Langlands.WeilClosure

/-!
# Euler closure
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.PNT

open Analysis.Langlands

theorem eulerPNT : EulerPNT := by
  exact @EulerEst.euler hadamard weilFormula

end OAI.NumberTheory.Langlands.PNT
