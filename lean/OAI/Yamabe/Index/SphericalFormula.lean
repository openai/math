module

public import OAI.Yamabe.Fredholm.ClosedEquations
public import OAI.Yamabe.Monopole.BackgroundDefs
public import OAI.Yamabe.RoundSphere.Spherical
public import OAI.Yamabe.Clutching.ChernWeil
public import OAI.Yamabe.Manifolds.Solder.InducedOrientation
public import OAI.Yamabe.Manifolds.MeasuredManifold
import OAI.Yamabe.Index.GaugeIndex
import OAI.Yamabe.Index.SymbolCharges

namespace OAI

/-! Index formula on a manifold diffeomorphic to the 4-sphere.
-/

public section

set_option autoImplicit false
set_option maxSynthPendingDepth 8

namespace Yamabe.Index.ChargeFormula

open scoped Yamabe.NormedInstances
open RoundSphere Clutching Manifolds Monopole Fredholm Gauge

venue X (Rn 4)
variable [CompactSpace X] [Boundaryless X]
  {B : Bundle X SpinGaugeGroup} {q : Equation X}

theorem sphere_index (hs : DiffeomorphicSphere X)
    (hB : B.Regular ⊤) (hq : q.RegularBackground B.rotationBundle) :
    let k := charge q.solderForm.orient B.adjointGaugeBundle
    (monopoleIndex q B : ℝ) = -10 - 2 * k (some 0) - 12 * k (some 1) + 4 * k (some 2) := by
  rw [index_bridge hB hq]
  exact (formula hs hB (fun x => hq.solder x (Set.mem_univ x))).1

theorem sphere_pair_index (hs : DiffeomorphicSphere X)
    [Fact (B.Regular ⊤)] (hq : q.RegularBackground B.rotationBundle)
    (m : ℕ) [Sobolev.HighOrder m] :
    let k := charge q.solderForm.orient B.adjointGaugeBundle
    ((Degree.linearization (configurationAction B (m + 1)) (monopoleMap B q m) 0).index : ℝ) =
      -10 - 2 * k (some 0) - 12 * k (some 1) + 4 * k (some 2) := by
  have hB : B.Regular ⊤ := Fact.out
  rw [pair_index_bridge hq m]
  exact (formula hs hB (fun x => hq.solder x (Set.mem_univ x))).1

end Yamabe.Index.ChargeFormula

end

end OAI
