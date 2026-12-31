module

public import OAI.NumberTheory.Langlands.Prism.Prism
public import OAI.NumberTheory.Langlands.RankedDegree

/-! Reference-adjusted degree via prism charge. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Prism

variable {L : Type*} [CompleteLattice L] [Ranked L]
  {X : Type*} [Lattice X] [Ranked X] [BT X] {o : X}

/-- Adjust the degree by a local reference, with weight n.
The modified object `E` is still a degree, in particular supermodular. -/
def Adjusts (p : Prism L o) (D : Degree L) (n : ℝ) (y : X) (E : Degree L) : Prop :=
  ∀ u, E u = D u + ↑(n * p.J (.ind u) y)
