module

public import OAI.NumberTheory.Langlands.Tits.TitsDefs

/-!
# Canonical formula for tangent pairing in terms of Busemann increments

Having this definition separate allows using tangent pairing in statements
with minimal imports and typeclass assumptions.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.Tits

/-- Pairing of two directions in the tangent cone at a base point, via a
Busemann derivative. Intended for CAT(0) spaces. -/
def tpair {X : Type*} [MetricSpace X] (ξ η : Tits X) (p : X) : ℝ :=
  -limUnder (𝓝[>] (0 : ℝ)) (fun t => ξ.busemann p (η.ray p t) / t)

end OAI.NumberTheory.Langlands.Tits
