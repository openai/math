module

public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Manifolds.Solder.InducedOrientation
public import OAI.Yamabe.Continuation.MatterSign
public import OAI.Yamabe.RoundSphere.Spherical
public import OAI.Yamabe.Monopole.BackgroundDefs
public import OAI.Yamabe.Clutching.ChernWeil
import OAI.Yamabe.Continuation.FixedEquations
import OAI.Yamabe.Monopole.StabilizingTuples
import OAI.Yamabe.Gauge.SmoothGauges

namespace OAI

public section

namespace Yamabe.Continuation.PerturbedEquations
open Yamabe Manifolds Gauge Sobolev Monopole RoundSphere Clutching
open scoped Yamabe.NormedInstances

set_option maxSynthPendingDepth 8

venue X (Rn 4)

variable [Boundaryless X] [CompactSpace X] [ConnectedSpace X]
    {P : Bundle X SO4} {B : Bundle X SpinGaugeGroup} [Fact (B.Regular ⊤)] {q : Equation X} {m : ℕ} [HighOrder m]
    (hs : DiffeomorphicSphere X) (hr : B.rotationBundle = P) (hq : q.RegularBackground P)
    (hn : ∀ i : Fin 3, charge q.solderForm.orient B.adjointGaugeBundle (some i) < 0)
    {x : ConfigurationSpace B (m+1)}
include hs hr hq hn

theorem stabAux (hx : x ∈ trilinearLocus B (m+1))
    {g : SobolevGaugeGroup B (m+2)} (hg : (configurationAction B (m+1)).act g x = x) :
    g ∈ Set.range (gaugeCircle B (m+2)) ∧
      (x ∈ freeLocus B (m+1) → g = 1) := by
  have hraw : B.act B g.val (configuration x) = configuration x := by rw [← config_configurationAction_act, hg]
  obtain ⟨⟨z, hz⟩, hfree⟩ :=
    ResolventProbe.config_stabilizer hs Fact.out hr hq hn (sobolevConfig_config x) hx
      (g.hSm (k := 2) (by have := high_order m; omega)) g.rot hraw
  refine ⟨⟨z, ?_⟩, fun h => ?_⟩
  · apply SobolevGaugeGroup.ext; intro y
    rw [gaugeCircle_apply]
    exact congrFun hz.symm y
  · exact SobolevGaugeGroup.ext (congrFun (hfree h.2))

end Yamabe.Continuation.PerturbedEquations

end
end OAI

namespace OAI

public section

namespace Yamabe.Continuation.PerturbedEquations
open Yamabe Manifolds Gauge Sobolev Monopole RoundSphere Clutching
open scoped Yamabe.NormedInstances

set_option maxSynthPendingDepth 8

venue X (Rn 4)

variable [Boundaryless X] [CompactSpace X] [ConnectedSpace X]
    {P : Bundle X SO4} {B : Bundle X SpinGaugeGroup} [Fact (B.Regular ⊤)] {q : Equation X} {m : ℕ} [HighOrder m]
    (hs : DiffeomorphicSphere X) (hr : B.rotationBundle = P) (hq : q.RegularBackground P)
    (hn : ∀ i : Fin 3, charge q.solderForm.orient B.adjointGaugeBundle (some i) < 0)
    {x : ConfigurationSpace B (m+1)}
include hs hr hq hn

theorem trilinearLocus_stab (hx : x ∈ trilinearLocus B (m+1))
    {g : SobolevGaugeGroup B (m+2)} (hg : (configurationAction B (m+1)).act g x = x) :
    g ∈ Set.range (gaugeCircle B (m+2)) :=
  (stabAux hs hr hq hn hx hg).1

theorem freeLocus_free (hx : x ∈ freeLocus B (m+1)) : (configurationAction B (m+1)).Free x :=
  fun _ hg => (stabAux hs hr hq hn hx.1 hg).2 hx

end Yamabe.Continuation.PerturbedEquations

end

end OAI
