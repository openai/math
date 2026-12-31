module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

/-- Hodge budget rate. With sharp incidence this is the harmonic number. -/
noncomputable def rate (k : ℕ) (sharp : Bool) : ℝ :=
  ∑ i ∈ Finset.range k, 1 / ((i : ℝ) + if sharp then 1 else 1/2)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
