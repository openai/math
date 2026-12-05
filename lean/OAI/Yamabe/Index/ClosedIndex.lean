module

public import OAI.Yamabe.Fredholm.ClosedEquations
public import OAI.Yamabe.Monopole.BackgroundDefs
public import OAI.Yamabe.RoundSphere.Spherical
public import OAI.Yamabe.Clutching.ChernWeil
public import OAI.Yamabe.Manifolds.Solder.InducedOrientation
public import OAI.Yamabe.Manifolds.MeasuredManifold
import OAI.Yamabe.Index.SphericalFormula

namespace OAI

/-! Index formula on a manifold diffeomorphic to the 4-sphere.
-/

public section

set_option autoImplicit false
set_option maxSynthPendingDepth 8

namespace Yamabe.Index

open scoped Yamabe.NormedInstances
open RoundSphere Clutching Manifolds Monopole Fredholm Gauge

venue X (Rn 4)
variable [CompactSpace X] [Boundaryless X]
  {B : Bundle X SpinGaugeGroup} {q : Equation X}

theorem sphere_index (hs : DiffeomorphicSphere X)
    (hB : B.Regular ⊤) (hq : q.RegularBackground B.rotationBundle) :
    let k := charge q.solderForm.orient B.adjointGaugeBundle
    (monopoleIndex q B : ℝ) = -10 - 2 * k (some 0) - 12 * k (some 1) + 4 * k (some 2) :=
  ChargeFormula.sphere_index hs hB hq

theorem sphere_pair_index (hs : DiffeomorphicSphere X)
    [Fact (B.Regular ⊤)] (hq : q.RegularBackground B.rotationBundle)
    (m : ℕ) [Sobolev.HighOrder m] :
    let k := charge q.solderForm.orient B.adjointGaugeBundle
    ((Degree.linearization (configurationAction B (m + 1)) (monopoleMap B q m) 0).index : ℝ) =
      -10 - 2 * k (some 0) - 12 * k (some 1) + 4 * k (some 2) :=
  ChargeFormula.sphere_pair_index (B := B) hs hq m

end Yamabe.Index

end

end OAI
