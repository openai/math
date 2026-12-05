module
public import OAI.Yamabe.TorusCap.RelativeDegree
import OAI.Yamabe.Gauge.RegularAction
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace OAI

public section
namespace Yamabe.TorusCap
open Yamabe.Gauge Analysis.Hilbert Yamabe.Manifolds Filter Topology
open scoped ContDiff

variable {p q : BoundaryAction}

namespace InteriorProblem

section
variable (i : InteriorProblem p)
variable {D : Type}

theorem equationWithTrace_apply (row : p.TraceSpace → D) (x : i.Configurations) :
    i.equationWithTrace row x = (i.equation x, row (i.traceMap x)) := rfl

theorem equationWithTrace_eq_zero [Zero D] {row : p.TraceSpace → D} {x : i.Configurations} :
    i.equationWithTrace row x = 0 ↔ i.equation x = 0 ∧ row (i.traceMap x) = 0 :=
  Prod.ext_iff

theorem actionF_action {w : BoundarySubgroup p} (g : i.Group w) (x : i.Configurations) :
    (i.constrainedAction w).act g x = i.action.act g.fst x := rfl

theorem representationF_lin {w : BoundarySubgroup p} (r : BoundaryTarget w) (g : i.Group w)
    (y : i.EquationSpace × r.Target) :
    (i.constrainedRepresentation r).lin g y = (i.representation.lin g.fst y.1, r.representation.lin g.snd y.2) := rfl

theorem actionF_velocity (w : BoundarySubgroup p) (x : i.Configurations) :
    (i.constrainedAction w).velocity x = i.action.velocity x ∘L (i.gi w).dLie :=
  AffineAction.pull_velocity ..

theorem actionF_velocity_apply {w : BoundarySubgroup p} (x : i.Configurations) (ξ : Lie (i.Group w)) :
    (i.constrainedAction w).velocity x ξ = i.action.velocity x ξ.1.1 := by
  rw [actionF_velocity, ContinuousLinearMap.comp_apply, gi, LiePullback.dLie_fstG]

theorem dLie_gi {w : BoundarySubgroup p} (ξ : Lie (i.Group w)) :
    (i.gi w).dLie ξ = ξ.1.1 :=
  LiePullback.dLie_fstG ..

theorem dLie_gw {w : BoundarySubgroup p} (ξ : Lie (i.Group w)) :
    (i.gw w).dLie ξ = ξ.1.2 :=
  LiePullback.dLie_sndG ..

end

variable {i : InteriorProblem p} {w : BoundarySubgroup p}

namespace IsEquivariantProblem

variable (hi : i.IsEquivariantProblem)
include hi

theorem surjective_dLie_gw (w : BoundarySubgroup p) : Function.Surjective (i.gw w).dLie :=
  LiePullback.surjective_dLie_sndG _ _ hi.surjective

section
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem contDiff_equationWithTrace {row : p.TraceSpace → D} (hr : ContDiff ℝ ∞ row) :
    ContDiff ℝ ∞ (i.equationWithTrace row) :=
  hi.contDiff_f.prodMk (hr.comp hi.contDiff_tr)

theorem fderiv_equationWithTrace {row : p.TraceSpace → D} (hr : ContDiff ℝ ∞ row) (x : i.Configurations) :
    fderiv ℝ (i.equationWithTrace row) x = (fderiv ℝ i.equation x).prod
      ((fderiv ℝ row (i.traceMap x)) ∘L (fderiv ℝ i.traceMap x)) :=
  ((hi.contDiff_f.differentiable (by simp) x).hasFDerivAt.prodMk
    ((hr.differentiable (by simp) _).hasFDerivAt.comp x
      (hi.contDiff_tr.differentiable (by simp) x).hasFDerivAt)).fderiv

end

theorem equivariant {r : BoundaryTarget w} {row : p.TraceSpace → r.Target} (hv : r.Valid row) :
    Yamabe.Degree.Equivariant (i.constrainedAction w) (i.constrainedRepresentation r) (i.equationWithTrace row) := by
  intro g x
  rw [equationWithTrace_apply, actionF_action, hi.f_action, hi.tr_action, g.cond, hv.equiv]
  rfl

theorem velocity_tr (x : i.Configurations) (ξ : Lie i.GaugeGroup) :
    fderiv ℝ i.traceMap x (i.action.velocity x ξ) = p.action.velocity (i.traceMap x) (i.gaugeTrace.dLie ξ) := by
  -- Differentiate trace covariance along the gauge orbit.
  have h : HasFDerivAt i.traceMap (fderiv ℝ i.traceMap x) (i.action.act (Lie.exp i.GaugeGroup 0) x) := by
    simpa using (hi.contDiff_tr.differentiable (by simp) x).hasFDerivAt
  have hl := h.comp 0 (i.action.hasFDerivAt_velocity x)
  have hr := (p.action.pull i.gaugeTrace).hasFDerivAt_velocity (i.traceMap x)
  rw [AffineAction.pull_velocity] at hr
  have e := hl.unique (hr.congr_of_eventuallyEq (.of_forall fun ξ => hi.tr_action _ _))
  exact DFunLike.congr_fun e ξ

theorem prod {j : InteriorProblem q} (hj : j.IsEquivariantProblem) :
    (i.prod j).IsEquivariantProblem where
  action := hi.action.external hj.action
  representation := hi.representation.external hj.representation
  surjective := by
    change Function.Surjective (i.gaugeTrace.prodMap j.gaugeTrace).dLie
    rw [SmoothGroupHom.dLie_prodMap]
    exact hi.surjective.prodMap hj.surjective
  contDiff_tr := by
    change ContDiff ℝ ∞ (Prod.map i.traceMap j.traceMap)
    exact (hi.contDiff_tr.comp contDiff_fst).prodMk (hj.contDiff_tr.comp contDiff_snd)
  contDiff_f := by
    change ContDiff ℝ ∞ (Prod.map i.equation j.equation)
    exact (hi.contDiff_f.comp contDiff_fst).prodMk (hj.contDiff_f.comp contDiff_snd)
  tr_action _ _ := Prod.ext (hi.tr_action _ _) (hj.tr_action _ _)
  f_action _ _ := Prod.ext (hi.f_action _ _) (hj.f_action _ _)

private theorem actionF_split (w : BoundarySubgroup p) :
    ∃ B : i.Configurations →L[ℝ] Lie (i.Group w),
      IsCompactOperator (B ∘L (i.constrainedAction w).velocity 0 - ContinuousLinearMap.id ℝ (Lie (i.Group w))) := by
  obtain ⟨P, hP⟩ := LiePullback.lieSub_complemented i.gaugeTrace w.traceHom
  obtain ⟨B, hB⟩ := hi.action.split
  let I := ContinuousLinearMap.inl ℝ (Lie i.GaugeGroup) (Lie w.GroupType)
  let J := ContinuousLinearMap.inr ℝ (Lie i.GaugeGroup) (Lie w.GroupType)
  let C := B ∘L i.action.velocity 0 - ContinuousLinearMap.id ℝ (Lie i.GaugeGroup)
  let Z := I ∘L C ∘L (i.gi w).dLie - J ∘L (i.gw w).dLie
  have hZ : IsCompactOperator Z :=
    ((hB.comp_clm (i.gi w).dLie).clm_comp I).sub
      ((isCompactOperator_of_locallyCompactSpace_dom (i.gw w).dLie).clm_comp J)
  refine ⟨P ∘L I ∘L B, ?_⟩
  have he : P ∘L Z =
      (P ∘L I ∘L B) ∘L (i.constrainedAction w).velocity 0 - ContinuousLinearMap.id ℝ (Lie (i.Group w)) := by
    apply ContinuousLinearMap.ext
    intro ξ
    change P (I (B (i.action.velocity 0 ((i.gi w).dLie ξ)) - (i.gi w).dLie ξ) - J ((i.gw w).dLie ξ)) =
      P (I (B ((i.constrainedAction w).velocity 0 ξ))) - ξ
    have hsum : I ξ.1.1 + J ξ.1.2 = ξ.1 := Prod.ext (add_zero _) (zero_add _)
    rw [actionF_velocity_apply, dLie_gi, dLie_gw, map_sub I, sub_sub, hsum, map_sub, hP]
  rw [← he]
  exact hZ.clm_comp P

open scoped LieCharts in
theorem constrainedAction (w : BoundarySubgroup p) : (i.constrainedAction w).Regular where
  compact_derivative := hi.action.compact_derivative.pull _
  proper := by
    intro g x y z hx hy
    obtain ⟨φ, a, hφ, ha⟩ := hi.action.proper (g := fun n => (g n).fst) hx hy
    obtain ⟨b, ψ, hψ, hb⟩ := CompactSpace.tendsto_subseq (fun n => (g (φ n)).snd)
    have ha' : Tendsto (fun n => (g (φ (ψ n))).fst) atTop (𝓝 a) :=
      ha.comp hψ.tendsto_atTop
    have h : i.gaugeTrace a = w.traceHom b := by
      apply tendsto_nhds_unique (i.gaugeTrace.continuous.continuousAt.tendsto.comp ha')
      exact (w.traceHom.continuous.continuousAt.tendsto.comp hb).congr (fun n => (g _).cond.symm)
    exact ⟨φ ∘ ψ, LiePullback.mk a b h, hφ.comp hψ, LiePullback.tendsto_iff.mpr ⟨ha', hb⟩⟩
  bounded_slope := by
    intro R
    obtain ⟨C, hC⟩ := hi.action.bounded_slope R
    exact ⟨C, fun g => hC g.fst⟩
  split := actionF_split hi w
  has_bumps := hi.action.has_bumps

theorem constrainedRepresentation (r : BoundaryTarget w) : (i.constrainedRepresentation r).CompactDerivative :=
  (hi.representation.pull _).prod (r.representation.compactDerivative_of_fin.pull _)

end IsEquivariantProblem
end InteriorProblem
end Yamabe.TorusCap

end

end OAI
