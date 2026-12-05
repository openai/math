module

public import OAI.Yamabe.TorusCap.RelativeDegree
public import OAI.Yamabe.Degree.EquationEmbedding

namespace OAI

/-!
# Gauge problem inclusions and inert caps

The elimination statements use the following hypotheses.
* `Yamabe.Degree.EquationEmbedding.result`: invariance of gauge signs and absolute degrees for
  acyclic extensions.
* `Yamabe.TorusCap.Cigar.KernelElimination.result`: elimination of a regular decoupled cap.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open Function Filter
open scoped Topology ContDiff
open Yamabe.Manifolds Yamabe.Gauge Analysis.Hilbert

namespace Yamabe.TorusCap.Cigar

variable {p : BoundaryAction} {w : BoundarySubgroup p} (c : InteriorProblem p)

/-- A gauge row `r` fixing Dirichlet gauge (`dir`), and augmented
invertibility for an interior linearization. -/
structure Acyclic {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (row : p.TraceSpace → D) (z : c.Configurations) where
  W : Type
  [wNormedAddCommGroup : NormedAddCommGroup W]
  [wNormedSpace : NormedSpace ℝ W]
  [wCompleteSpace : CompleteSpace W]
  r : c.Configurations →L[ℝ] W
  aug : Bijective ((fderiv ℝ (c.equationWithTrace row) z).prod r)
  dir : Bijective ((r ∘L c.action.velocity z).prod c.gaugeTrace.dLie)

attribute [instance] Acyclic.wNormedAddCommGroup Acyclic.wNormedSpace Acyclic.wCompleteSpace

variable (req : BoundaryTarget w) (row : p.TraceSpace → req.Target) (z : c.Configurations)

/-- A regular reference solution, with action preserving it
by extension of allowed boundary gauges. -/
structure KernelElimination : Prop where
  zero : c.equationWithTrace row z = 0
  acyclic : Nonempty (Acyclic c row z)
  action : ∃ ψ : w.GroupType →G c.GaugeGroup, (∀ k, c.gaugeTrace (ψ k) = w.traceHom k) ∧
    ∀ k, c.action.act (ψ k) z = z

/-- Conclusion of inert cap theorem. -/
structure KernelElimination.LocalDegree : Prop where
  /-- Nearby solutions equivalent by Dirichlet gauge. -/
  near : ∀ᶠ y in 𝓝 z, c.equationWithTrace row y = 0 → ∃ g, c.gaugeTrace g = 1 ∧ c.action.act g z = y
  /-- Torus cap can be removed from a decoupled product, if orientability can be
  tested with gauges supported on the exterior. -/
  degree : ∀ (e : InteriorProblem p) (re : BoundaryTarget w) (rowe : p.TraceSpace → re.Target)
      (ue : Set e.Configurations) (u : Set (e.Configurations × c.Configurations)),
    let t := e.prod c
    let rt := re.diagProd req
    let rowt := Prod.map rowe row
    Injective w.traceHom →
    e.IsEquivariantProblem → e.Fredholm re rowe → t.Fredholm rt rowt →
    e.IsIsolatedSolutionLocus w rowe ue → t.IsIsolatedSolutionLocus w.diag rowt u →
    (∀ x, (x,z) ∈ u ↔ x ∈ ue) →
    (∀ x y, (x,y) ∈ t.sol rowt u → ∃ g, c.gaugeTrace g = 1 ∧ c.action.act g z = y) →
    ((∀ g : t.Group w.diag, (t.gi w.diag g).2 = 1 → t.Positive rt rowt g) →
      ∀ g, t.Positive rt rowt g) →
    e.count? re rowe ue = t.count? rt rowt u

end Yamabe.TorusCap.Cigar

end

end

end OAI
