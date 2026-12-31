module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.FixedPrime.Fixed
public import OAI.NumberTheory.Langlands.Period.Closure
import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.SpineClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.ExactLocalCompatibility
import OAI.NumberTheory.Langlands.GaloisReciprocity.ExtraClosure
import OAI.NumberTheory.Langlands.LAG.SimpleEigen

/-! Closure for the fixed-prime CM field statement. -/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.FixedPrime
open scoped Period.Canonical

open scoped LocalWD.Canonical

attribute [local instance]
  backbone _root_.OAI.NumberTheory.Langlands.WeightMonodromy.spine _root_.OAI.NumberTheory.Langlands.WeightMonodromy.exactLocalCompatibility LAG.simpleEigenAPI

theorem cmField : Statement := by
  exact statement

end OAI.NumberTheory.Langlands.GaloisReciprocity.FixedPrime
