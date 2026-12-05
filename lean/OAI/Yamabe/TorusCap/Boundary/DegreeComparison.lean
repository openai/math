module
public import OAI.Yamabe.TorusCap.Boundary.CuttingData
public import OAI.Yamabe.TorusCap.Cigar.TransmissionData
public import OAI.Yamabe.TorusCap.BoundaryGauge.Slice
import OAI.Yamabe.TorusCap.Cigar.TransmissionRows
import OAI.Yamabe.TorusCap.Cigar.TransmissionIdentities
import OAI.Yamabe.TorusCap.CollarGauge.GaugeParallelIdentities
import OAI.Yamabe.TorusCap.Boundary.DegreeComparisonSlice

namespace OAI

/-!
# Closed-to-transmission joint

Specialize the abstract trace-slice comparison.
-/

set_option autoImplicit false

noncomputable section
namespace Yamabe.TorusCap.Boundary.DegreeComparison.SliceComparison
open Cigar

private def traceSlice (t : Yamabe.Monopole.TorusAngles) : Slice (bBoundaryTarget t) (bRow t) where
  center := referenceTrace t
  proj := TangentialTrace.longitudinalProjection t
  small := smallTrace t
  row_eq _ := rfl
  valid := bRow_valid t
  traceGauge_good := traceGaugeAction_good
  conn := by infer_instance
  k_injective := parallelInclusion_injective t
  k_center := parallelInclusion_act_reference t
  k_velocity := parallelInclusion_range_dLie t
  proj_equiv := TangentialTrace.l_equiv t
  center_small := smallTrace_referenceTrace t
  relOpen _ hu := hu.eventually
  star _ hu _ ht := hu.star ht
  transverse _ hu := hu.transverse
  normalize _ hu := hu.fixGauge
  unique _ hu g hg hv := (range_parallelInclusion_iff t _).mpr ⟨hu.unique g hv, hg⟩

public theorem joint
    (t : Yamabe.Monopole.TorusAngles) (ht : t.res = ∅) (c e p : InteriorProblem traceAction)
    (cfg : c.Configurations → e.Configurations × p.Configurations) (gau : c.GaugeGroup → e.GaugeGroup × p.GaugeGroup)
    (U : Set c.Configurations) (V : Set (e.Configurations × p.Configurations))
    (hc : c.IsEquivariantProblem) (he : e.IsEquivariantProblem) (hp : p.IsEquivariantProblem)
    (hm : Cutting.Match c (e.prod p) cfg gau)
    (hcF : ∃ n, Degree.FredholmEquation c.action c.representation c.equation n)
    (htF : (e.prod p).Fredholm (transmissionCondition t) (transmissionRow t 1))
    (hU : Degree.IsolatedLocus c.action c.equation U)
    (hV : (e.prod p).IsIsolatedSolutionLocus (transmissionSubgroup t) (transmissionRow t 1) V)
    (hext : ∀ g, ∃ g' ∈ connectedComponent g, (gau g').2 = 1)
    (hin : ∀ x ∈ U, ∃ g,
      TangentialTrace.longitudinalProjection t (c.traceMap (c.action.act g x) - referenceTrace t) = 0 ∧ cfg (c.action.act g x) ∈ V)
    (hout : ∀ x, c.equation x = 0 → TangentialTrace.longitudinalProjection t (c.traceMap x - referenceTrace t) = 0 →
      cfg x ∈ transmissionSolutions t e p 1 V →
      x ∈ U ∧ smallTrace t (c.traceMap x)) :
    Degree.absDegree? c.action c.representation c.equation U = transmissionDegree? t e p 1 V ∧
      OrientationReflection t e p 1 :=
  (traceSlice t).joint (valid_transmission t 1) (transmission_rows ht)
    cfg gau U V hc he hp hm hcF htF hU hV hext hin hout

end Yamabe.TorusCap.Boundary.DegreeComparison.SliceComparison

end
end OAI

namespace OAI

/-!
# Closed-to-transmission joint

Degree comparison through a partial gauge fixing at the boundary.
-/

set_option autoImplicit false

public section
noncomputable section
namespace Yamabe.TorusCap.Boundary.DegreeComparison
open Cigar

/-- Compare closed and transmission degrees and get orientation reflection.

Here `t` indexes the boundary flat. `c` is the closed problem, `e` the exterior,
`p` the cap; `cfg` and `gau` are restrictions. `U` is the closed **island**
and `V` the transmission **guard**.

* `hm`: compatibility from closing the transmission seam.
* `hext`: any gauge component includes an exterior-supported gauge.
* `hin`: any closed solution has a boundary-Coulomb representative
  restricting into the guard.
* `hout`: such representatives are in the closed island, with small trace. -/
theorem joint
    (t : Yamabe.Monopole.TorusAngles) (ht : t.res = ∅) (c e p : InteriorProblem traceAction)
    (cfg : c.Configurations → e.Configurations × p.Configurations) (gau : c.GaugeGroup → e.GaugeGroup × p.GaugeGroup)
    (U : Set c.Configurations) (V : Set (e.Configurations × p.Configurations))
    (hc : c.IsEquivariantProblem) (he : e.IsEquivariantProblem) (hp : p.IsEquivariantProblem)
    (hm : Cutting.Match c (e.prod p) cfg gau)
    (hcF : ∃ n, Degree.FredholmEquation c.action c.representation c.equation n)
    (htF : (e.prod p).Fredholm (transmissionCondition t) (transmissionRow t 1))
    (hU : Degree.IsolatedLocus c.action c.equation U)
    (hV : (e.prod p).IsIsolatedSolutionLocus (transmissionSubgroup t) (transmissionRow t 1) V)
    (hext : ∀ g, ∃ g' ∈ connectedComponent g, (gau g').2 = 1)
    (hin : ∀ x ∈ U, ∃ g,
      TangentialTrace.longitudinalProjection t (c.traceMap (c.action.act g x) - referenceTrace t) = 0 ∧ cfg (c.action.act g x) ∈ V)
    (hout : ∀ x, c.equation x = 0 → TangentialTrace.longitudinalProjection t (c.traceMap x - referenceTrace t) = 0 →
      cfg x ∈ transmissionSolutions t e p 1 V →
      x ∈ U ∧ smallTrace t (c.traceMap x)) :
    Degree.absDegree? c.action c.representation c.equation U = transmissionDegree? t e p 1 V ∧
      OrientationReflection t e p 1 :=
  SliceComparison.joint t ht c e p cfg gau U V hc he hp hm hcF htF hU hV hext hin hout

end Yamabe.TorusCap.Boundary.DegreeComparison

end

end

end OAI
