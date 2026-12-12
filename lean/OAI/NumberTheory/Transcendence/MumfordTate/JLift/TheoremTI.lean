module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.Theorem
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.StrongTI

/-!
# Adelic lift (thm:J-lift), even with no real places
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift

open Deep

/-- **Adelic lift** (Comparator for thm:J-lift). -/
def TheoremTI : Prop :=
  Theorem ∧ EveryTI (Geometric comparisonPP)

end OAI.NumberTheory.Transcendence.MumfordTate.JLift
