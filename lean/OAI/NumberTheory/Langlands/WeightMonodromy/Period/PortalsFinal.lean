module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Portals
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.WPeriod
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.PortalProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Project.ProjectProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.HermiteStreak
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.ArenaProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.PoleProof
import OAI.ArithmeticGeometry.Langlands.Adic.MotionClosure
import OAI.NumberTheory.Langlands.Tower.GaussClosure
import OAI.NumberTheory.Langlands.Tower.MoveProof

/-!
# Portals closure

Assembly of the adic inputs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open ArithmeticGeometry.Langlands

theorem portals : PortalsAPI PeriodInput := by
  have := Tower.gaussResults
  have := Tower.moveAPI
  have := Adic.monogenic
  exact portalsAPI (arenaAPI poleAPI) streakAPI Project.projects

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
