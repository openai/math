module
public import OAI.Yamabe.TorusCap.NullHomotopy
public import OAI.Yamabe.Monopole.SpinGauge
public import OAI.Yamabe.Gauge.BoundaryGroup
import OAI.Yamabe.TorusCap.Marking.ReferenceSmooth
import OAI.Yamabe.Manifolds.TorusCharts
import OAI.Yamabe.Manifolds.FiniteProducts

namespace OAI

set_option autoImplicit false

namespace Yamabe.Gauge.GaugeTrace
open Sobolev Monopole TorusCap

variable {m : ℕ} [HighOrder m]

open Manifolds TorusCap.Marking.ReferenceSolution
open scoped LieCharts

public theorem mem_component_iff_gau (g : GaugeTrace m) :
    g ∈ connectedComponent 1 ↔ HomotopicToOne (fun y => g y) := by
  apply gauge_component_iff (j := fun g : GaugeTrace m => fun y => g y)
  · exact fun _ _ h => GaugeTrace.ext (congrFun h)
  · exact continuous_apply
  · intro; rfl
  · exact dense_smooth m
  · intro F sF
    let p : ℝ → GaugeTrace m := fun t =>
      ofSmooth m (fun y => F (t,y)) (sF.comp (smooth_const.prodMk smooth_id))
    refine ⟨p, ?_, fun _ _ => rfl⟩
    exact (smooth_of_uncurry (f := p) sF).continuous

public theorem mem_component_iff (g : GaugeTrace m) :
    g ∈ connectedComponent 1 ↔ HomotopicToOne (fun y => SpinGaugeGroup.gauge (g y)) :=
  (mem_component_iff_gau g).trans (cNull_gauge_iff _).symm

end Yamabe.Gauge.GaugeTrace

end OAI
