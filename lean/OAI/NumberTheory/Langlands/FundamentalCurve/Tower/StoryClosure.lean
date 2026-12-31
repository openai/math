module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Story.Statement
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Cohomology
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Story.Proof

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open HeckeLFunctions ED Forms
open scoped ED.Standard Forms.Actual FCScalar

attribute [local instance] HaveCompact.proved HaveLevelScores.proved HaveHarmonic.proved

variable {B : Base} [B.Valid] (T : Tower B) [T.Valid]

theorem squareStory (o) :
    Kernel.Story.Headline (T.choral.book o).album (Level.full (T := T)).divDegC := by
  have e := T.choral.reprise o
  let := e.plays.divisor
  let := e.plays.omega
  exact Kernel.Story.headline e.plays e.ring

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
