module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Action
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Chart.LabChart
public import OAI.NumberTheory.Langlands.Price.CompareDefs

/-!
# Central shifts compatible with a price chart
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse
open Lab
open scoped NNRat

variable {C : TriCat} {E ι : Type} [AddCommMonoid E] [Module ℚ≥0 E]
  {L : Lab ι}

/-- Compatibility of the central twists with prices in a chart, shifting the
charge's evaluation argument by a real vector (the price parameter moves
in the opposite direction). -/
structure Slide (A : Action C E) (P : L.Chart C) (v : E → ι → ℝ) : Prop where
  display {z} (hz : z ∈ L.tube) (d : E) :
    (P.price (z - rc (v d))).Display (P.price z) (A.T d)
  smul (p : ℚ≥0) (d : E) : v (p • d) = (p : ℝ) • v d

end OAI.NumberTheory.Langlands.LatticeModifications.Collapse
