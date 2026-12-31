module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.FinishStatement
public import OAI.NumberTheory.Langlands.Period.Closure

import OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.Thread
import OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Jaw
import OAI.NumberTheory.Langlands.PNT.Osc
import OAI.NumberTheory.Langlands.PNT.OnLine
import OAI.NumberTheory.Langlands.Period.Canonical.HTClosure
import OAI.ArithmeticGeometry.Langlands.Geo.Canonical.Closure
import OAI.NumberTheory.Langlands.WeightMonodromy.LT.AwayFinal
import OAI.NumberTheory.Langlands.WeightMonodromy.AwayFinal

/-!
Dyadic and cumulative, over ℚ.
-/

public section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Frequency

open scoped Period.Canonical

open scoped ArithmeticGeometry.Langlands.Geo.Canonical

theorem dyadicOverQ : DyadicOverQ := by
  have := goodPrimeTheorem
  have := PNT.oscPNT
  intro p _ X
  exact dyadic_of_D LT.smooth_final Harmonica.reconcile (constant_law PNT.sharpInput) X

end OAI.NumberTheory.Langlands.WeightMonodromy.Frequency
