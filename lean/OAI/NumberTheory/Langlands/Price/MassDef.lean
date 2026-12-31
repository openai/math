module

public import OAI.NumberTheory.Langlands.PriceDefs
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Mass in a cut stability

Definition only; see `Price.Mass` for results. The definition of
`Price.mass` is kept opaque here for efficiency.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.Price

variable {C : TriCat} (P : Price C)

/-- Mass: total variation of the charge of the lower part, as a function
of the threshold. This amounts to taking the sup of sums of absolute charges
over finite subdivisions, since all phases of an object are bounded and we
can always include two outer thresholds. -/
def mass (X : C) : ℝ :=
  (eVariationOn (fun t => P.Z (P.lower t X)) Set.univ).toReal

/-- No ghost atoms from the right. -/
@[expose] def Regular : Prop :=
  ∀ (X : C) (t : ℝ), ContinuousWithinAt (fun u => P.mass (P.lower u X)) (Set.Ici t) t

end OAI.NumberTheory.Langlands.Price
