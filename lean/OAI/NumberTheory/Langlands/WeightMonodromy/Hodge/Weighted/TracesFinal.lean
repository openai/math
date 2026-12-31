module

public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Statement
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Final
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Reduction.CriterionProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Reduction.Converse
import OAI.NumberTheory.Langlands.GoodPrimeTrace
import OAI.NumberTheory.Langlands.WeightMonodromy.AwayFinal
import OAI.NumberTheory.Langlands.PNT.ClosureDensity
import OAI.ArithmeticGeometry.Langlands.WeilHeightClosure
import OAI.ArithmeticGeometry.Langlands.Geo.Canonical.Closure
import OAI.NumberTheory.Langlands.Period.Canonical.HTClosure

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

open ArithmeticGeometry.Langlands

open scoped Period.Canonical

open scoped Geo.Canonical

attribute [local instance]
  weilHeightFacts
  PNT.frobeniusDensity
  Reduction.fees detection goodPrimeTheorem

theorem weightedTraces : WeightedTraces := by
  have recov : Reduction.Recovery := Reduction.converse (by
    intro F _ _ p _ X s g eff i
    obtain ⟨E, h⟩ := (GoodPrimeTheorem.simple g s).integralBound eff i
    exact ⟨E, _, h⟩)
  exact @Reduction.traces _ _ _ recov

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
