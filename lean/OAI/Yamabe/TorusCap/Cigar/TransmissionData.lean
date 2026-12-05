module
public import OAI.Yamabe.TorusCap.Cigar.KernelElimination
public import OAI.Yamabe.TorusCap.RelativeDegree
public import OAI.Yamabe.TorusCap.ChamberDegree.RowWeakConditions

namespace OAI

/-! # Transmission family for a cigar filling

For fixed axial reference t and exterior bundle, form an interior gauge problem on the
pair of pieces, exterior and cigar. The boundary conditions interpolating
matching and split are

    l_e = l_c = 0,  n_e = h n_c,  x_e = h² x_c,  p_c = h p_e,  z_c = h z_e.

Here e,c stand for exterior and cigar traces (after centering at the reference),
and (p,n,l,x,z) for the components in the spectral splitting. Gauge transformations
are constrained on the boundary to a common element of the connected centralizer of t.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Topology ContDiff
open Filter
open Yamabe.Manifolds Yamabe.Gauge Yamabe.Monopole

namespace Yamabe.TorusCap.Cigar

variable (t : TorusAngles)

/-- Model incoming modes for the cigar. -/
abbrev incoming : IncomingSpace traceAction where
  Space := IncomingTrace t
  traceMap := incl t

/-- Homogeneous boundary condition for the cigar (zero input). -/
abbrev capBoundaryTarget : BoundaryTarget (parallelSubgroup t) where
  Target := IncomingTrace t
  representation := (TangentialTrace.posRep t).prod ((TangentialTrace.longitudinalRep t).prod (LowModes.transverseRepresentation t))

def capRow (u : TangentialTrace) : IncomingTrace t :=
  proj t (u - referenceTrace t)

/-- Window for transmission. -/
abbrev transmissionSubgroup : BoundarySubgroup (traceAction.prod traceAction) :=
    (parallelSubgroup t).diag

abbrev transmissionCondition : BoundaryTarget (transmissionSubgroup t) :=
  (ChamberDegree.weakBoundaryTarget t).diagProd (capBoundaryTarget t)

def transmissionRow (h : ℝ) (q : TangentialTrace × TangentialTrace) :
    ChamberDegree.WeakBoundaryTarget t × IncomingTrace t :=
  let e := q.1 - referenceTrace t
  let c := q.2 - referenceTrace t
  ((TangentialTrace.negativeProjection t e - h • TangentialTrace.negativeProjection t c, TangentialTrace.longitudinalProjection t e, TangentialTrace.axialProjection t e - h ^ 2 • TangentialTrace.axialProjection t c),
   (TangentialTrace.positiveProjection t c - h • TangentialTrace.positiveProjection t e, TangentialTrace.longitudinalProjection t c, TangentialTrace.transverseProjection t c - h • TangentialTrace.transverseProjection t e))

variable (e c : InteriorProblem traceAction)

abbrev transmissionPositive (h : ℝ) : (e.prod c).Group (transmissionSubgroup t) → Prop :=
  Degree.PreservesOrientation ((e.prod c).constrainedAction (transmissionSubgroup t)) ((e.prod c).constrainedRepresentation (transmissionCondition t))
    ((e.prod c).equationWithTrace (transmissionRow t h))

/-- To test gauge orientability it suffices to test gauges supported on the exterior. -/
def OrientationReflection (h : ℝ) : Prop :=
  (∀ g, ((e.prod c).gi (transmissionSubgroup t) g).2 = 1 → transmissionPositive t e c h g) → ∀ g, transmissionPositive t e c h g

/-- Linear regularity at the reference cigar with zero input. -/
abbrev AcyclicAtReference (z : c.Configurations) : Prop :=
  Nonempty (Acyclic c (capRow t) z)

/-- Local regularity at the reference cigar. -/
structure Regular (z : c.Configurations) : Prop extends KernelElimination c
    (capBoundaryTarget t) (capRow t) z where
  good : c.IsEquivariantProblem

abbrev transmissionSolutions (h : ℝ) (U : Set (e.Configurations × c.Configurations)) :=
  (e.prod c).sol (transmissionRow t h) U

abbrev transmissionDegree? (h : ℝ) (U : Set (e.Configurations × c.Configurations)) :=
  (e.prod c).count? (transmissionCondition t) (transmissionRow t h) U

/-- Hypotheses for the comparison, furnished by localization and cigar regularity. -/
structure TransmissionData (z : c.Configurations) (ue : Set e.Configurations)
    (U : Set (e.Configurations × c.Configurations)) : Prop where
  good : e.IsEquivariantProblem
  regular : Regular t c z
  weak_fredholm : e.Fredholm (ChamberDegree.weakBoundaryTarget t) (ChamberDegree.weakRow t)
  weak_isolatedLocus : e.IsIsolatedSolutionLocus (parallelSubgroup t) (ChamberDegree.weakRow t) ue
  ell : (e.prod c).Elliptic ((ChamberDegree.incoming t).prod (incoming t))
  transmission_open : IsOpen U
  stable : ((e.prod c).constrainedAction (transmissionSubgroup t)).Stable U
  free (h : ℝ) (hh : h ∈ Set.Icc 0 1) :
    ∀ x ∈ transmissionSolutions t e c h U, ((e.prod c).constrainedAction (transmissionSubgroup t)).Free x
  compact (h : ℕ → ℝ) (x : ℕ → e.Configurations × c.Configurations)
      (hh : ∀ n, h n ∈ Set.Icc 0 1) (hx : ∀ n, x n ∈ transmissionSolutions t e c (h n) U) :
    ∃ h' ∈ Set.Icc (0 : ℝ) 1, ∃ x' ∈ transmissionSolutions t e c h' U,
      ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (h ∘ s) atTop (𝓝 h') ∧
        ∃ g : ℕ → (e.prod c).Group (transmissionSubgroup t),
          Tendsto (fun n => ((e.prod c).constrainedAction (transmissionSubgroup t)).act (g n) (x (s n))) atTop (𝓝 x')
  at_reference (x : e.Configurations) : (x,z) ∈ U ↔ x ∈ ue
  cap_unique : ∀ x ∈ transmissionSolutions t e c 0 U, ∃ g : c.GaugeGroup, c.gaugeTrace g = 1 ∧ c.action.act g z = x.2

end Yamabe.TorusCap.Cigar

end

end

end OAI
