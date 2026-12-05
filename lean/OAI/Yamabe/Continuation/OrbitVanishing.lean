module

public import OAI.Yamabe.Continuation.CohomologyEquivalence
public import OAI.Yamabe.Continuation.SphereCover
public import OAI.Yamabe.Continuation.OrbitTopology
import OAI.Yamabe.Continuation.OrbitGysin

namespace OAI

/-!
# Odd vanishing descends along orbit quotients
-/

open TopologicalSpace

namespace Yamabe.Continuation.RationalCohomology.Orbit

/-- For an almost-free continuous action of a group with the specified
spherical cover, evenness of rational Alexander–Spanier cohomology
descends to the orbit space. -/
public theorem AlmostFreeQuotient.even
    {G E B : Type} [Group G] [TopologicalSpace G]
    [TopologicalSpace E] [MetrizableSpace E] [TopologicalSpace B]
    [MulAction G E] [ContinuousSMul G E]
    {p : E → B} (hp : AlmostFreeQuotient G p) (hG : SphericalCover G) (hE : OddVanishes E) :
    OddVanishes B :=
  even_aux hp hG hE

end Yamabe.Continuation.RationalCohomology.Orbit

end OAI
