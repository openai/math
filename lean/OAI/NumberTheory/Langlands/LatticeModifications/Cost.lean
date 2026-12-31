module

public import OAI.NumberTheory.Langlands.RankedBasic
public import OAI.NumberTheory.Langlands.Mask.Basic

/-!
# Mass of a mask restriction

In an assembly with costs bounded by an attained measure on masks,
`maskCost Ω K S` gives the mass of the span of `S` (if the kernels
resolve disjoint unions it is a limit of increasing values).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter

/-- Limiting mass read on `S`, for region Ω tested against kernels K. -/
def maskCost {M α : Type*} [GeneralizedBooleanAlgebra M] [Lattice α] [Ranked α]
    (Ω : M) (K : M → α) (S : α) : ℝ :=
  limUnder (atBot : Filter (Finpartition Ω)) fun p => ∑ a ∈ p.parts, gap S (K a)

/-- Numerical criterion for exactness of a complex. -/
structure Saturates (mass output : ℕ → ℝ) : Prop where
  zero : mass 0 ≤ output 0
  succ (i : ℕ) : mass (i+1) ≤ output i + output (i+1)


end OAI.NumberTheory.Langlands.LatticeModifications
