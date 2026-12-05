module

public import OAI.Yamabe.TorusCap.RelativeDegree
public import OAI.Yamabe.TorusCap.ChamberDegree.RowWeakConditions
public import OAI.Yamabe.TorusCap.TraceInterface
public import OAI.Yamabe.TorusCap.Chambers.Basic

namespace OAI

/-!
# Relative-degree tests on an abstract exterior

See also Flag for tests with Borel reduction.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology
open Yamabe.Manifolds Yamabe.Gauge Yamabe.Monopole Yamabe.TorusCap.Chambers

namespace Yamabe.TorusCap.ChamberDegree

/-- Interior problem problem with a guard (isolating open set), depending on axial label. -/
structure ExteriorData where
  i : InteriorProblem traceAction
  U : TorusAngles → Set i.Configurations

namespace ExteriorData

variable (e : ExteriorData)

/-- Envelope of exterior solutions admitted by a test. -/
def Admitted (t : TorusAngles) (x : e.i.Configurations) : Prop :=
  t ∈ alcove ∧ x ∈ e.U t ∧ e.i.equation x = 0 ∧ Supported t (e.i.traceMap x)

/-- Exterior hypotheses in the relative-degree identities.

The compactness and freeness assumption is only on `Supported` traces, not
on general loose solutions or on the whole open set. Gauge group for freeness
may include all parallel boundary gauges in the connected centralizer;
compactness modulo gauges is required even with only diagonal boundary gauges
(which make sense for all axial labels simultaneously).
-/
structure DegreeHypotheses : Prop where
  good : e.i.IsEquivariantProblem
  elliptic (t : TorusAngles) : e.i.Elliptic (incoming t)
  openU : IsOpen {p : alcove × e.i.Configurations | p.2 ∈ e.U p.1}
  stable {t : TorusAngles} (ht : t ∈ alcove) : (e.i.constrainedAction (parallelSubgroup t)).Stable (e.U t)
  free {t : TorusAngles} {x : e.i.Configurations} (hx : e.Admitted t x) : (e.i.constrainedAction (parallelSubgroup t)).Free x
  compact (t : ℕ → TorusAngles) (x : ℕ → e.i.Configurations) (hx : ∀ n, e.Admitted (t n) (x n)) :
    ∃ t' x', e.Admitted t' x' ∧
    ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (t ∘ s) atTop (𝓝 t') ∧
    ∃ g : ℕ → e.i.Group torusSubgroup,
      Tendsto (fun n => (e.i.constrainedAction torusSubgroup).act (g n) (x (s n))) atTop (𝓝 x')

def weakSol (t : TorusAngles) : Set e.i.Configurations :=
  {x | x ∈ e.U t ∧ e.i.equationWithTrace (weakRow t) x = 0}

/-- Relative (absolute) count with the weak row, defined if index zero and orientable.
Used only at labels t without matter resonance (otherwise the zeros need not
form a compact island). -/
def weakDegree (t : TorusAngles) : Option ℕ :=
  e.i.deg? (weakBoundaryTarget t) (weakRow t) (e.weakSol t)

end ExteriorData
end Yamabe.TorusCap.ChamberDegree

end

end

end OAI
