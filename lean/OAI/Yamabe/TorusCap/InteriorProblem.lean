module
public import OAI.Yamabe.Gauge.AffineAction
public import OAI.Analysis.Hilbert.Hilbertizable

/-!
Gauge groups act on interior fields and boundary traces. The boundary subgroup specifies
admissible gauge traces, and the boundary target carries the representation used for the boundary
equation.
-/

namespace OAI

/-!
Middle layer for the relative count. Boundary-value problems are treated as
affine gauge-Fredholm problems. We separate interior data (field, gauge,
equation and trace spaces) from boundary conditions (trace row and subgroup
specifying allowed gauge trace).
-/

public section
@[expose] section
noncomputable section
namespace Yamabe.TorusCap
open Yamabe.Gauge Analysis.Hilbert Yamabe.Manifolds

/-- Boundary: affine action of boundary gauge group on trace space. -/
structure BoundaryAction where
  GaugeGroup : Type
  [TGGroup : Group GaugeGroup]
  [TGTopologicalSpace : TopologicalSpace GaugeGroup]
  [TGSpace : Space GaugeGroup]
  [TGLGroup : LieGroup GaugeGroup]
  TraceSpace : Type
  [TrNormedAddCommGroup : NormedAddCommGroup TraceSpace]
  [TrNormedSpace : NormedSpace ℝ TraceSpace]
  [TrCompleteSpace : CompleteSpace TraceSpace]
  [TrHilbertizable : Hilbertizable TraceSpace]
  action : AffineAction GaugeGroup TraceSpace

attribute [instance] BoundaryAction.TGGroup BoundaryAction.TGTopologicalSpace BoundaryAction.TGSpace BoundaryAction.TGLGroup
attribute [instance] BoundaryAction.TrNormedAddCommGroup BoundaryAction.TrNormedSpace BoundaryAction.TrCompleteSpace BoundaryAction.TrHilbertizable

/-- Interior problem: (affine) action of gauge group on configuration (and
representation on target), equation, and trace maps. -/
structure InteriorProblem (p : BoundaryAction) where
  GaugeGroup : Type
  [GGroup : Group GaugeGroup]
  [GTopologicalSpace : TopologicalSpace GaugeGroup]
  [GSpace : Space GaugeGroup]
  [GLGroup : LieGroup GaugeGroup]
  [GHilbertizable : Hilbertizable (Lie GaugeGroup)]
  Configurations : Type
  [XNormedAddCommGroup : NormedAddCommGroup Configurations]
  [XNormedSpace : NormedSpace ℝ Configurations]
  [XCompleteSpace : CompleteSpace Configurations]
  [XHilbertizable : Hilbertizable Configurations]
  EquationSpace : Type
  [YNormedAddCommGroup : NormedAddCommGroup EquationSpace]
  [YNormedSpace : NormedSpace ℝ EquationSpace]
  [YCompleteSpace : CompleteSpace EquationSpace]
  [YHilbertizable : Hilbertizable EquationSpace]
  action : AffineAction GaugeGroup Configurations
  representation : SmoothRepresentation GaugeGroup EquationSpace
  gaugeTrace : GaugeGroup →G p.GaugeGroup
  traceMap : Configurations → p.TraceSpace
  equation : Configurations → EquationSpace

attribute [instance] InteriorProblem.GGroup InteriorProblem.GTopologicalSpace InteriorProblem.GSpace InteriorProblem.GLGroup InteriorProblem.GHilbertizable
attribute [instance] InteriorProblem.XNormedAddCommGroup InteriorProblem.XNormedSpace InteriorProblem.XCompleteSpace InteriorProblem.XHilbertizable
attribute [instance] InteriorProblem.YNormedAddCommGroup InteriorProblem.YNormedSpace InteriorProblem.YCompleteSpace InteriorProblem.YHilbertizable

/-- Compact Lie group specifying allowed gauge traces (injectivity not needed here). -/
structure BoundarySubgroup (p : BoundaryAction) where
  GroupType : Type
  [KGroup : Group GroupType]
  [KTopologicalSpace : TopologicalSpace GroupType]
  [KSpace : Space GroupType]
  [KLGroup : LieGroup GroupType]
  [KCompactSpace : CompactSpace GroupType]
  [KFiniteDimensional : FiniteDimensional ℝ (Lie GroupType)]
  traceHom : GroupType →G p.GaugeGroup

attribute [instance] BoundarySubgroup.KGroup BoundarySubgroup.KTopologicalSpace BoundarySubgroup.KSpace BoundarySubgroup.KLGroup BoundarySubgroup.KCompactSpace BoundarySubgroup.KFiniteDimensional

variable {p p' : BoundaryAction}

/-- Target data for boundary condition. -/
structure BoundaryTarget (w : BoundarySubgroup p) where
  Target : Type
  [DNormedAddCommGroup : NormedAddCommGroup Target]
  [DNormedSpace : NormedSpace ℝ Target]
  [DCompleteSpace : CompleteSpace Target]
  [DHilbertizable : Hilbertizable Target]
  representation : SmoothRepresentation w.GroupType Target

attribute [instance] BoundaryTarget.DNormedAddCommGroup BoundaryTarget.DNormedSpace BoundaryTarget.DCompleteSpace BoundaryTarget.DHilbertizable

structure IncomingSpace (p : BoundaryAction) where
  Space : Type
  [WNormedAddCommGroup : NormedAddCommGroup Space]
  [WNormedSpace : NormedSpace ℝ Space]
  [WCompleteSpace : CompleteSpace Space]
  [WHilbertizable : Hilbertizable Space]
  traceMap : Space →L[ℝ] p.TraceSpace

attribute [instance] IncomingSpace.WNormedAddCommGroup IncomingSpace.WNormedSpace IncomingSpace.WCompleteSpace IncomingSpace.WHilbertizable

variable (i : InteriorProblem p)
open scoped ContDiff

/-- Good interior in the sense of the gauge theory. No ellipticity,
compactness of solutions, nor analytic/geometric conditions. -/
structure InteriorProblem.IsEquivariantProblem : Prop where
  action : i.action.Regular
  representation : i.representation.CompactDerivative
  surjective : Function.Surjective i.gaugeTrace.dLie
  contDiff_tr : ContDiff ℝ ∞ i.traceMap
  contDiff_f : ContDiff ℝ ∞ i.equation
  tr_action (g : i.GaugeGroup) (x : i.Configurations) : i.traceMap (i.action.act g x) = p.action.act (i.gaugeTrace g) (i.traceMap x)
  f_action (g : i.GaugeGroup) (x : i.Configurations) : i.equation (i.action.act g x) = i.representation.lin g (i.equation x)

variable {w : BoundarySubgroup p}

structure BoundaryTarget.Valid (r : BoundaryTarget w) (row : p.TraceSpace → r.Target) : Prop where
  contDiff : ContDiff ℝ ∞ row
  equiv (g : w.GroupType) (x : p.TraceSpace) : row (p.action.act (w.traceHom g) x) = r.representation.lin g (row x)

/-- Equation with boundary condition appended. -/
def InteriorProblem.equationWithTrace {D : Type} (row : p.TraceSpace → D) :
    i.Configurations → i.EquationSpace × D :=
  fun x => (i.equation x, row (i.traceMap x))

end Yamabe.TorusCap

end

end

end

end OAI
