module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.AlgorithmDefs

/-!
# An external format for numbers in the period field
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.KZ.Relations

open Set Filter Topology

/-- Code for a number in the period field: a tuple of periods, and an
expression in that tuple. -/
abbrev PFCode := List PeriodCode × Expr

def decodePF (c : PFCode) : Option ℂ :=
  (c.1.mapM period).bind fun x => eval x c.2

/-- The valid codes represent precisely the numbers in the field. -/
def PFCoverage : Prop :=
  ∀ z, z ∈ periodField ↔ ∃ c, decodePF c = some z

end OAI.NumberTheory.Transcendence.KZ.Relations
