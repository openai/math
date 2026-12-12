module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Basic

/-! Archimedean reduct of geometric systems. -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate

open Groups

/-- An archimedean system is a subquotient of the restriction
of a geometric system over ℚ. -/
def Liftable (geo : GeoPred) (K : IntermediateField ℚ ℂ) :
    RSys.Pred K (ℂˣ × ℂˣ) :=
  fun _ _ _ X => ∃ (m : FI) (Y : Sys ⊥ m), geo ⊥ Y ∧ X.Subquotient (Y.restrict K RI.hod)

end OAI.NumberTheory.Transcendence.MumfordTate
