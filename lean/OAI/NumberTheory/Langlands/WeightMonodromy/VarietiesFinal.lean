module

public import OAI.NumberTheory.Langlands.WeightMonodromy.VarietiesStatement
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Actual.GlobalFinal
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
import OAI.NumberTheory.Langlands.Period.Canonical.HTClosure
import OAI.ArithmeticGeometry.Langlands.Geo.Canonical.Closure
import OAI.NumberTheory.Langlands.LocalWD.Canonical.TheoryClosure
import OAI.ArithmeticGeometry.Langlands.PurityClosure
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ConcreteClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.AwayFinal
import OAI.NumberTheory.Langlands.WeightMonodromy.Main
import OAI.NumberTheory.Langlands.WeightMonodromy.VarietiesTransfer
import OAI.NumberTheory.Langlands.WeightMonodromy.Varieties.Disc
import OAI.NumberTheory.Langlands.NearDisc.NearClosure
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.EarlyClosure

/-!
# Weight-monodromy for smooth proper varieties

Paper VII, `cor:varieties`.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open ArithmeticGeometry.Langlands

open AlgebraicGeometry.Langlands.EtaleTheory
open scoped FF.Canonical Period.Canonical LocalWD.Canonical
open scoped Geo.Canonical

attribute [local instance] etaleCohomology Actual.finiteDimensionality

attribute [local instance]
  Actual.spread Actual.mobile Actual.geometricBC
  Actual.globalGeometric Actual.globalPure
  concrete
  weightMonodromy goodPrimeTheorem geoWeightPurity

public theorem weightForVarieties : WeightForVarieties := by
  have := valuesClosed
  have := NearDisc.api
  have : Varieties.LocalGeometricity := ⟨Actual.localGeo⟩
  have := Varieties.discLaw
  exact Varieties.all

end OAI.NumberTheory.Langlands.WeightMonodromy
