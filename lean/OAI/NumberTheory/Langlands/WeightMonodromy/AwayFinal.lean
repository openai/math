module

public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
public import OAI.NumberTheory.Langlands.WeightMonodromy.Single
public import OAI.NumberTheory.Langlands.WeightMonodromy.AwayTheorem
public import OAI.NumberTheory.Langlands.AwayWeightsPurity
import OAI.NumberTheory.Langlands.WeightMonodromy.Good.Complete
import OAI.NumberTheory.Langlands.WeightMonodromy.TraceClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Single.Bridge
import OAI.NumberTheory.Langlands.WeightMonodromy.Result.AwayProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Closure
import OAI.NumberTheory.Langlands.WeightMonodromy.JordanClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.LT.AwayFinal
import OAI.NumberTheory.Langlands.WeightMonodromy.RecognitionClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Final
import OAI.NumberTheory.Langlands.WD.SquareCriterionClosure
import OAI.NumberTheory.Langlands.WD.FssCriterionClosure
import OAI.NumberTheory.Langlands.FRep.Geom
import OAI.NumberTheory.Langlands.FRep.LocalFrob
import OAI.ArithmeticGeometry.Langlands.Geo.Canonical.Closure
import OAI.NumberTheory.Langlands.LocalWD.Canonical.TheoryClosure
import OAI.ArithmeticGeometry.Langlands.WeilHeightClosure
import OAI.NumberTheory.Langlands.Period.Canonical.HTClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.LabelClosure

/-!
# Spine inputs from P7 Away
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open ArithmeticGeometry.Langlands

open scoped Period.Canonical LocalWD.Canonical
open scoped Geo.Canonical

attribute [local instance]
  FRep.indFrobAPI FRep.indGeomAPI
  weilHeightFacts
  recognitionTheorem constituentFieldTheorem
  WD.squareCriterion WD.fssCriterion
  edgeJordan

theorem weightTheorem : WeightTheorem := by
  exact Away.Weights.weight

theorem goodPrimeTheorem : GoodPrimeTheorem := by
  have := weightTheorem
  have := traceTheorem
  exact Good.complete LT.detection_final.pole LT.height_final Interp.interpolate

theorem singleAwayTheorem : SingleAwayTheorem := by
  exact Single.conclude

theorem awayTheorem : AwayTheorem := by
  have : GoodPrimeTheorem := goodPrimeTheorem
  have := singleAwayTheorem
  exact Result.away

end OAI.NumberTheory.Langlands.WeightMonodromy
