module

public import OAI.Yamabe.Continuation.CohomologyEquivalence
public import OAI.Yamabe.RoundSphere.TopologicalSphere
public import OAI.Yamabe.Sobolev.Domain
public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.Gauge.AffineAction
public import OAI.Yamabe.Gauge.Configuration
public import OAI.Yamabe.Gauge.LieGroup
import OAI.Yamabe.Continuation.DoubleFibration
import OAI.Yamabe.Continuation.TripleLoops
import OAI.Yamabe.Continuation.PuncturedGauges
import OAI.Yamabe.Gauge.Slice
import OAI.Yamabe.Manifolds.BumpExistence
import OAI.Yamabe.Manifolds.BundleTangentRegularity

/-!
Vanishing of odd rational cohomology on the quotient of the configuration space over a topological
four-sphere.
-/

namespace OAI

namespace Yamabe.Continuation.RationalCohomology

open Monopole Gauge Manifolds Sobolev
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

sobModel X (Rn 4)

public theorem even_config [CompactSpace X] [Boundaryless X]
    (h : RoundSphere.TopologicalSphere X)
    (P : Bundle X SpinGaugeGroup) [Fact (P.Regular ⊤)]
    (m : ℕ) [HighOrder m] (a : AffineAction (SobolevGaugeGroup P (m + 1)) (ConfigurationSpace P m))
    (ha : a.Regular)
    (hu : IsOpen (freeLocus P m))
    (hs : a.Stable (freeLocus P m))
    (hf : ∀ z ∈ freeLocus P m, a.Free z) :
    OddVanishes ↥(a.orbitProjection '' freeLocus P m) := by
  have hP : P.Regular ⊤ := Fact.out
  have hb : P.configDifferences.Regular ⊤ := ((regular_tangentBundle_of_le (X := X) le_top).hom
    (hP.push SpinGaugeGroup.adGauge)).sum (hP.push SpinGaugeGroup.pos)
  borelize X
  exact oddVanishes_orbitImage_of_diffeomorphicSphere acyclic_loop3 h P.configDifferences hb m (freeLocus P m)
    a ha hu hs (fun z hz => ha.has_slice (hf z hz)) (fun _ hz => hz)
    (fun b => Puncture.gauge_model b h P (m + 1))

end Yamabe.Continuation.RationalCohomology

end OAI
