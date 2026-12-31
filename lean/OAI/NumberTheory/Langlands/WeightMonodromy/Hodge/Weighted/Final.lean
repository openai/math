module

public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.ArithmeticTheorem.Arithmetic
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Effectivity
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.TranslatesFar
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Reduction.Breakdown
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Reduction.Marker
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Reduction.Bounds
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Reduction.Ordinary
import OAI.NumberTheory.Langlands.FRep.ScalarSimple
import OAI.ArithmeticGeometry.Langlands.Geo.Canonical.Closure
import OAI.NumberTheory.Langlands.FRep.GlobalDescent
import OAI.NumberTheory.Langlands.FRep.LocalFrob
import OAI.NumberTheory.Langlands.FRep.Geom
import OAI.ArithmeticGeometry.Langlands.MarkerClosure
import OAI.NumberTheory.Langlands.Period.Canonical.HTClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.CoreFinal
import OAI.ArithmeticGeometry.Langlands.WeilHeightClosure

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

open ArithmeticGeometry.Langlands

open scoped Period.Canonical

open scoped Geo.Canonical

attribute [local instance]
  weilHeightFacts
  FRep.indFrobAPI FRep.indGeomAPI markerAPI_closed
  Reduction.fees coreTheorem farTheorem

theorem detection : Reduction.Detection := by
  exact Reduction.marker fun h => h.geometric

attribute [local instance] detection

theorem effectivityTheorem : EffectivityTheorem := by
  exact Reduction.ordinary

attribute [local instance] effectivityTheorem

theorem arithmeticTheorem : ArithmeticTheorem := by
  exact Reduction.arithmetic

theorem rationalEffectivity : RationalEffectivity := by
  exact Reduction.rational_eff (fun _ _ _ h => h.baseChange _)

theorem translatesTheorem : TranslatesTheorem := by
  exact Reduction.rational_translates

theorem translatesFar : TranslatesFar := by
  exact Reduction.rational_far

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
