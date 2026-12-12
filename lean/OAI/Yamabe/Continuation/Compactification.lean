module

public import OAI.Yamabe.Continuation.PerturbedEquation
public import OAI.Yamabe.Continuation.MaximumBound
public import OAI.Yamabe.Monopole.FamilyDef
public import OAI.Yamabe.Manifolds.Solder.InducedOrientation
import OAI.Yamabe.Continuation.CanonicalCompactification

/-!
Compactness modulo gauge for the family of stabilized equations.
-/

namespace OAI

public section

namespace Yamabe.Continuation.PerturbedEquations
open Manifolds Sobolev Monopole RoundSphere

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

venue X (Rn 4)
variable [CompactSpace X] [ConnectedSpace X] [Boundaryless X]
variable {P : Bundle X SO4}

/-- Compactness for stabilized paths on a manifold homeomorphic to the sphere.

Assume a smooth path of equations with the same orientation as given by
the basket, and a uniform estimate at local maxima of spinor norm
where the equation with no forcing holds nearby. -/
theorem exists_compactification (r : ChargeRepresentatives P) (q : ℝ → Equation X)
    (hq : Equation.RegularFamily P q)
    (ho : ∀ t, (q t).solderForm.orient = r.θ.orient)
    (hm : UniformMaximumBound P q)
    (m : ℕ) [HighOrder m] :
    Nonempty (Compactification r q m) :=
  CompactificationProof.exists_compactification r q hq ho hm m

end Yamabe.Continuation.PerturbedEquations

end

end OAI
