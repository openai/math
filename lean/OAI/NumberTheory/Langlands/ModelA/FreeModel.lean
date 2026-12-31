module

public import OAI.NumberTheory.Langlands.ModelA.Full
public import OAI.NumberTheory.Langlands.FreeBasic

/-!
# Free system of an additive model
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ModelA

universe u
variable {C : Ac.{u}} (M : ModelA.{u,u} C)

/-- The predicate system of presented predicates in M. -/
def freePP : PP C := M.fullPP.corePP

theorem freePP_free : M.freePP.Free := M.fullPP.corePP_free

/-- Realization reducing to M. -/
def freeModel : M.freePP.Model :=
  M.fullPP.coreClosed.model M.fullModel

end OAI.NumberTheory.Langlands.ModelA
