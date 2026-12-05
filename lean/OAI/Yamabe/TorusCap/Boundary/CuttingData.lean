module
public import OAI.Yamabe.TorusCap.RelativeDegree

namespace OAI

/-!
# Interface for the cut-open comparison.

We compare a closed problem (already slice-fixed on the seam) and the endpoint of transmission
on the two pieces (where tangential trace matches). The completion includes high derivatives:
this comparison handles all normal-jet jumps, both in closed-solution detection and in matching
determinant signs and absolute degrees.
-/

@[expose] public section
noncomputable section

namespace Yamabe.TorusCap
open Yamabe.Manifolds Yamabe.Gauge Analysis.Hilbert

/-- Restrict group by a cut on gauge components. -/
abbrev InteriorProblem.cut {p : BoundaryAction} (c : InteriorProblem p)
    {G : Type} [_root_.Group G] [TopologicalSpace G] [Space G] [LieGroup G]
    [Hilbertizable (Lie G)] (incl : G →G c.GaugeGroup) : InteriorProblem p where
  GaugeGroup := G
  Configurations := c.Configurations
  EquationSpace := c.EquationSpace
  action := c.action.pull incl
  representation := c.representation.pull incl
  gaugeTrace := c.gaugeTrace.comp incl
  traceMap := c.traceMap
  equation := c.equation

namespace Boundary.Cutting

variable {p : BoundaryAction} {w : BoundarySubgroup p}

/-- The two rows fit a commuting square over diagonal trace inclusion, with
cokernel identified with tangential trace via the difference. -/
def Rows (r : BoundaryTarget w) (s : BoundaryTarget w.diag)
    (b : p.TraceSpace → r.Target) (t : (p.prod p).TraceSpace → s.Target) : Prop :=
  ∃ (ι : r.Target →L[ℝ] s.Target) (d : s.Target →L[ℝ] p.TraceSpace),
    Function.Injective ι ∧
    (∀ k z, ι (r.representation.lin k z) = s.representation.lin k (ι z)) ∧
    (∀ y, d y = 0 ↔ ∃ x, ι x = y) ∧
    (∀ v, ι (b v) = t (v,v)) ∧
    (∀ u v, d (t (u,v)) = u - v)

/-- Conclusions for fixed row pair. -/
structure DegreeComparison (c : InteriorProblem p) (j : InteriorProblem (p.prod p))
    (cfg : c.Configurations → j.Configurations) (gau : c.GaugeGroup → j.GaugeGroup)
    (r : BoundaryTarget w) (s : BoundaryTarget w.diag) (b : p.TraceSpace → r.Target) (t : (p.prod p).TraceSpace → s.Target)
    : Prop where
  positive (g : c.Group w) (h : j.Group w.diag) :
    gau g.fst = h.fst → g.snd = h.snd →
      (c.Positive r b g ↔ j.Positive s t h)
  all_positive : (∀ g, c.Positive r b g) ↔ (∀ h, j.Positive s t h)
  count_eq (K : Set j.Configurations) : j.IsIsolatedSolutionLocus w.diag t K → c.IsIsolatedSolutionLocus w b (cfg ⁻¹' K) →
    c.count? r b (cfg ⁻¹' K) = j.count? s t K

/-- Match between closed and cut-open interior, along restriction on fields and gauges. -/
structure Match (c : InteriorProblem p) (j : InteriorProblem (p.prod p))
    (cfg : c.Configurations → j.Configurations) (gau : c.GaugeGroup → j.GaugeGroup) : Prop where
  tr_configuration (x) : j.traceMap (cfg x) = (c.traceMap x, c.traceMap x)
  tr_gauge (g) : j.gaugeTrace (gau g) = (c.gaugeTrace g, c.gaugeTrace g)
  configuration_act (g x) : cfg (c.action.act g x) = j.action.act (gau g) (cfg x)
  sol (x) : c.equation x = 0 ↔ j.equation (cfg x) = 0
  compare {w : BoundarySubgroup p} (r : BoundaryTarget w) (s : BoundaryTarget w.diag)
      (b : p.TraceSpace → r.Target) (t : (p.prod p).TraceSpace → s.Target) :
    ConnectedSpace w.GroupType → Rows r s b t → r.Valid b → s.Valid t →
    c.IsEquivariantProblem → j.IsEquivariantProblem → c.Fredholm r b → j.Fredholm s t →
    DegreeComparison c j cfg gau r s b t

theorem Match.sol_iff {c : InteriorProblem p} {j : InteriorProblem (p.prod p)}
    {cfg : c.Configurations → j.Configurations} {gau : c.GaugeGroup → j.GaugeGroup} (h : Match c j cfg gau)
    {r : BoundaryTarget w} {s : BoundaryTarget w.diag} {b : p.TraceSpace → r.Target} {t : (p.prod p).TraceSpace → s.Target}
    (rows : Rows r s b t) (x) :
    c.equationWithTrace b x = 0 ↔ j.equationWithTrace t (cfg x) = 0 := by
  obtain ⟨ι,_,inj,_,_,diag,_⟩ := rows
  change (c.equation x,b (c.traceMap x)) = (0,0) ↔ (j.equation (cfg x),t (j.traceMap (cfg x))) = (0,0)
  rw [Prod.mk.injEq, Prod.mk.injEq, h.sol, h.tr_configuration, ← diag,
      ← show ι 0 = 0 from map_zero ι, inj.eq_iff]

end Boundary.Cutting
end Yamabe.TorusCap

end

end

end OAI
