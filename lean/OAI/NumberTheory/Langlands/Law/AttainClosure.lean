module

public import OAI.NumberTheory.Langlands.Law.Main

import OAI.NumberTheory.Langlands.Law.AttainProof
import OAI.NumberTheory.Langlands.Law.TreeClosure
import OAI.NumberTheory.Langlands.Law.ComparisonClosure
import OAI.NumberTheory.Langlands.Transverse.Closure
import OAI.NumberTheory.Langlands.Serre.AbelClosure

namespace OAI.NumberTheory.Langlands.Law

public instance attainAPI : AttainAPI := by
  have := Transverse.approxAPI
  exact proveAttain

end OAI.NumberTheory.Langlands.Law
