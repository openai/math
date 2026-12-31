module

public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.Twisted
public import OAI.NumberTheory.Langlands.WeightMonodromy.PrimeResults
import OAI.NumberTheory.Langlands.LocalWD.Canonical.TheoryClosure
import OAI.ArithmeticGeometry.Langlands.Geo.Canonical.Closure
import OAI.ArithmeticGeometry.Langlands.PurityClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.AwayFinal
import OAI.NumberTheory.Langlands.WeightMonodromy.NormalLaw.Partial
import OAI.NumberTheory.Langlands.WeightMonodromy.NormalLaw.Oscillation
import OAI.NumberTheory.Langlands.WeightMonodromy.NormalLaw.Analytic
import OAI.NumberTheory.Langlands.PNT.Osc
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveBase
import OAI.NumberTheory.Langlands.FundamentalCurve.TowerClosure
import OAI.NumberTheory.Langlands.HeckeLFunctions.EnoughSpectra.EnoughSpectraClosure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.SpineClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Final.PureClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.SpineClosure
import OAI.NumberTheory.Langlands.Period.Canonical.HTClosure

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open ArithmeticGeometry.Langlands FundamentalCurve GaloisReciprocity HeckeLFunctions

open scoped Period.Canonical
open scoped Geo.Canonical LocalWD.Canonical

attribute [local instance]
  goodPrimeTheorem geoWeightPurity
  PNT.oscPNT
  Final.parameterRH Final.pureBridge
  HaveTower.proved EnoughSpectra.proved
  _root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.spine reciprocitySpine

private theorem
    prime_presentations : NormalLaw.Presentations := by
  obtain ⟨B,hB⟩ := HaveBase.valid
  obtain ⟨T,hT⟩ := HaveTower.valid B
  exact NormalLaw.presentations T.K NormalLaw.localInput (NormalLaw.analyticInput T)

theorem twistedPrimeTheorem : TwistedPrimeTheorem := by
  exact NormalLaw.twisted prime_presentations

theorem partialPrimeTheorem : PartialPrimeTheorem := by
  exact NormalLaw.reduction prime_presentations

end OAI.NumberTheory.Langlands.WeightMonodromy
