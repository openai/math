module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Cohomology
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Manuscript
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.CurveService.PowerPB

/-!
# Equation existence
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open HeckeLFunctions ED Forms
open scoped ED.Standard Forms.Actual FCScalar

attribute [local instance] HaveCompact.proved HaveLevelScores.proved HaveHarmonic.proved

variable {B : Base} [B.Valid] (T : Tower B) [T.Valid]

theorem written (o P) :
    ((T.choral.book o).album.U P).Written := by
  have := (T.choral.reprise o).plays.omega
  exact Lift.Setup.written ((T.choral.book o).chart P)
    ((T.choral.book o).powerAmple P).abundant
    ((T.choral.power o).plays.curve.power_pb P)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
