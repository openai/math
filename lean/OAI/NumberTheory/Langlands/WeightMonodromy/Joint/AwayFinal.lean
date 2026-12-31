module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Joint.AwayAPI
public import OAI.NumberTheory.Langlands.Period.Closure
import OAI.NumberTheory.Langlands.WeightMonodromy.Joint.AwayClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.AwayFinal
import OAI.NumberTheory.Langlands.WeightMonodromy.PrimeFinal
import OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.FinishFinal
import OAI.NumberTheory.Langlands.Period.Canonical.HTClosure
import OAI.ArithmeticGeometry.Langlands.Geo.Canonical.Closure
import OAI.NumberTheory.Langlands.LocalWD.Canonical.TheoryClosure
import OAI.NumberTheory.Langlands.LAG.CompactClosure

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Joint

open scoped Period.Canonical
open scoped ArithmeticGeometry.Langlands.FF.Canonical ArithmeticGeometry.Langlands.Geo.Canonical LocalWD.Canonical

attribute [local instance]
  awayTheorem goodPrimeTheorem twistedPrimeTheorem LAG.compactAPI

theorem jointNormalization : JointNormalization := by
  exact normalization

theorem jointEstimate : JointEstimate := by
  exact estimate

theorem jointEstimatePoly : JointEstimatePoly := by
  exact estimatePoly Frequency.numberFieldConclusion

theorem symmetricBasics : SymmetricBasics := by
  exact basics

theorem symmetricMoment : SymmetricMoment := by
  exact moment Frequency.numberFieldConclusion

end OAI.NumberTheory.Langlands.WeightMonodromy.Joint
