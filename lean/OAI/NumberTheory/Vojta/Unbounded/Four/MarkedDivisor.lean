module

public import OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.Places
public import Mathlib.Order.Preorder.Finsupp
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Line divisor and marks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four

variable {F ι : Type} [Field F] [Algebra K F]

/-- For a tuple of nonzero functions, the divisor with coefficients
`- min_i ord_P x_i`. Its class is the pullback of O(1). -/
def lineDiv [Finite ι] [Nonempty ι] (x : ι → F) : Place F →₀ ℤ :=
  letI := Fintype.ofFinite ι
  Finset.univ.sup' Finset.univ_nonempty fun i => - divs (x i)

/-- Places mapping into one or more of the coordinate hyperplanes. -/
def marks (x : ι → F) : Set (Place F) :=
  {P | ∃ i j, P.ord (x i) ≠ P.ord (x j)}

end OAI.NumberTheory.Vojta.Unbounded.Four
