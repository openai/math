module

public import OAI.Yamabe.Continuation.PerturbedEquation
public import OAI.Yamabe.Continuation.MaximumBound
public import OAI.Yamabe.Monopole.FamilyDef
public import OAI.Yamabe.Manifolds.Solder.InducedOrientation
import OAI.Yamabe.Continuation.CanonicalCompactification

namespace OAI

public section

namespace Yamabe.Continuation.PerturbedEquations
open Manifolds Sobolev Monopole RoundSphere

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8
set_option autoImplicit false

venue X (Rn 4)
variable [CompactSpace X] [ConnectedSpace X] [Boundaryless X]
variable {P : Bundle X SO4}

/-- Compactness for stabilized paths on a manifold diffeomorphic to the sphere.

The equations should mark the same orientation as the chosen sphere coordinates,
and along the path a local maximum estimate is required for the spinor solving
the equation with no forcing. -/
theorem exists_compactification (r : RoundGeometry P) (q : ℝ → Equation X)
    (hq : Equation.RegularFamily P q)
    (ho : ∀ t, (q t).solderForm.orient = r.solderForm.orient)
    (hm : UniformMaximumBound P q)
    (m : ℕ) [HighOrder m] :
    Nonempty (Compactification r q m) :=
  CompactificationProof.exists_compactification r q hq ho hm m

end Yamabe.Continuation.PerturbedEquations

end

end OAI
