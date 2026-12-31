module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Army

import OAI.NumberTheory.Langlands.WeightMonodromy.Period.ArmyProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.PierClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.Closure
import OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.PackingClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Final
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Closure
import OAI.NumberTheory.Langlands.PNT.Disc
import OAI.NumberTheory.Langlands.PNT.ClosureSharpChebotarev
import OAI.NumberTheory.Langlands.Panel.Session.SessionClosure
import OAI.NumberTheory.Langlands.Panel.Session.SessionFrameClosure
import OAI.NumberTheory.Langlands.Panel.EvalClosure
import OAI.NumberTheory.Langlands.Panel.PanelBookProof
import OAI.ArithmeticGeometry.Langlands.CutRepClosure
import OAI.Geometry.Langlands.SmoothingClosure

/-! Closing the arithmetic input to period calibration. -/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open ArithmeticGeometry.Langlands Geometry.Langlands

public theorem muster [EN.Env] : MusterAPI := by
  have := PNT.discBound
  have := PNT.sharpChebotarev
  have := Panel.Session.api
  have := Panel.Session.frameAPI
  have := Panel.evalAPI
  have := Panel.bookAPI
  have := cutRepAPI
  have := Sparse.packingAPI
  exact proveMuster smoothingAPI Sight.sight (Sparse.sparse Incidence.incidence) pier

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
