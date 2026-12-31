module

public import OAI.NumberTheory.Langlands.PNT.HeckeBoundary.HeckeBoundary
import OAI.NumberTheory.Langlands.PNT.HeckeVP.HeckeRegion
import OAI.NumberTheory.Langlands.GlobalTateClosure
import OAI.Analysis.Langlands.HadamardClosure

/-!
# HeckeBoundary closure
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.PNT

open Analysis.Langlands

theorem heckeBoundary : HeckeBoundary := by
  exact @HeckeVP.boundary globalTate hadamard

end OAI.NumberTheory.Langlands.PNT
