module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.LiftAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.WelcomeAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Lift
import OAI.NumberTheory.Langlands.Serre.AbelClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.ScopeAPI.ScopeClosure
import OAI.NumberTheory.Langlands.BUP.UltraClosure

/-! Closure for abstract lifting. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

attribute [local instance] BUP.law_closed ScopeAPI.proved

public theorem LiftAPI.proved : LiftAPI := by
  exact liftAPI

public theorem WelcomeAPI.proved : WelcomeAPI := by
  exact welcomeAPI

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
