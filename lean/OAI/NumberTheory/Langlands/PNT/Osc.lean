module

public import OAI.NumberTheory.Langlands.PNT.OscPNT.Osc
import OAI.NumberTheory.Langlands.PNT.EulerEst.Certify
import OAI.Analysis.Langlands.HadamardClosure
import OAI.NumberTheory.Langlands.WeilClosure

/-!
# Osc closure
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.PNT

open Analysis.Langlands

theorem oscPNT : OscPNT := by
  exact @EulerEst.osc hadamard weilFormula

end OAI.NumberTheory.Langlands.PNT
