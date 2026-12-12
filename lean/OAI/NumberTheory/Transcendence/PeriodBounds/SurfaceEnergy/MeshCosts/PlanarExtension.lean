module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.LocalDensity
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Basic

/-!
# Showing triangle densities come from plane densities

A chapel: a representation by a triangle interior, locally in the plane.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open Filter Set MeasureTheory MetricMesh
open scoped NNReal

open scoped ContDiff

variable {X : Type*} [PseudoMetricSpace X]

/-- Representation on some open set by a Lipschitz triangle. -/
structure Chapel (f : ℂ → X) where
  s : Set ℂ
  isOpen : IsOpen s
  a : ℂ
  lands : MapsTo (· + a) s (interior patch)
  g : ℂ → X
  thick : Thick g
  eqOn : EqOn f (fun z => g (z + a)) s

variable {f : ℂ → X}

def Thick.chapel (h : Thick f) : Chapel f where
  s := interior patch
  isOpen := isOpen_interior
  a := 0
  lands := fun _ hx => by simpa
  g := f
  thick := h
  eqOn := fun _ _ => by simp

/-- Drop with smooth germ naturality, on triangle interiors. -/
structure Fit (B : Form X) : Prop extends Drop B where
  natural {f g} (hf : Thick f) (hg : Thick g)
    {s : Set ℂ} (hs : IsOpen s) (hi : s ⊆ interior patch)
    {e : ℂ → ℂ} (m : MapsTo e s (interior patch))
    (he : ContDiffOn ℝ ∞ e s) (hde : ∀ z ∈ s, (fderiv ℝ e z).det ≠ 0)
    (eq : EqOn f (g ∘ e) s) :
    ∀ᵐ z ∂volume.restrict s, B.beta f z = B.beta g (e z) * (fderiv ℝ e z).det

/-- Agreement in chapels, for arbitrary plane fields. -/
def Roof (B C : Form X) : Prop :=
  ∀ ⦃f⦄ (p : Chapel f), C.beta f =ᵐ[volume.restrict p.s] fun z => B.beta p.g (z + p.a)

universe u

class PlanarExtension : Prop where
  extend
    {X : Type u} [MetricSpace X] [OAI.NumberTheory.Transcendence.Schanuel.CAT.Space X]
    [CompleteSpace X] [Nonempty X]
    {B : Form X} (h : Fit B) :
    ∃ C : Form X, C.Local ∧ ∀ ⦃f⦄, Thick f → C.total f patch = B.total f patch

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
