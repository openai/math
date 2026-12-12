module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Dirichlet densities by metric differentiation

*Arithmetic estimates* §C.7. Definitions. We use real Lebesgue area in plane coordinates,
and represent a metric tensor by an invertible coframe `g`, so the metric
is `gᵀ g`. Real integral versions are for the integrable case (on a
compact triangle with Lipschitz map, smooth metric). No orientation enters here.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

variable {X : Type*} [PseudoMetricSpace X]

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two-point metric differential with limiting speed `s`. -/
def HasMDAt (f : E → X) (s : E → ℝ) (x : E) : Prop :=
  ∀ u v : E, Tendsto (fun p : ℝ × E × E =>
    dist (f (x + p.1 • p.2.1)) (f (x + p.1 • p.2.2)) / p.1)
    ((𝓝[>] (0 : ℝ)) ×ˢ 𝓝 (u, v)) (𝓝 (s (u - v)))

/-- Metric differential expressed in terms of squared speed. -/
def HasQAt (f : E → X) (q : E → ℝ) (x : E) : Prop :=
  (∀ u, 0 ≤ q u) ∧ HasMDAt f (fun u => √(q u)) x

end

abbrev Op := ℂ →L[ℝ] ℂ

def quad (a : Op) (u : ℂ) : ℝ := ⟪a u, u⟫_ℝ

open scoped Classical in
/-- Pullback metric tensor in plane coordinates (arbitrary, here zero, in the bad case). -/
def qField (f : ℂ → X) (z : ℂ) : Op :=
  if h : ∃ a : Op, a.IsPositive ∧ HasQAt f (quad a) z then h.choose else 0

def dens (g q : Op) : ℝ :=
  (quad q (g.inverse 1) + quad q (g.inverse Complex.I)) / 2 * |g.det|

/-- Dirichlet density with coframe `g`, relative to Lebesgue measure. -/
def dirichlet (g : ℂ → Op) (f : ℂ → X) (z : ℂ) : ℝ :=
  dens (g z) (qField f z)

/-- Unsigned area density. -/
def mapJac (f : ℂ → X) (z : ℂ) : ℝ :=
  √((qField f z).det)

def energy (g : ℂ → Op) (f : ℂ → X) (s : Set ℂ) : ℝ :=
  ∫ z in s, dirichlet g f z

def mapArea (f : ℂ → X) (s : Set ℂ) : ℝ :=
  ∫ z in s, mapJac f z

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
