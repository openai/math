module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.DirichletDensity
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Signed densities for primitives

Raw data + local condition for *Arithmetic estimates* §C.8. Use on opens where the input is
locally Lipschitz; only the density there up to a.e. equality matters.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory
open scoped Topology ContDiff

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

structure Form (X : Type*) where
  /-- Signed density on Lipschitz maps, in plane coordinates. -/
  beta : (ℂ → X) → ℂ → ℝ

namespace Form

variable {X : Type*}

/-- Signed total (in integrable case). -/
def total (B : Form X) (f : ℂ → X) (s : Set ℂ) : ℝ :=
  ∫ z in s, B.beta f z

variable [PseudoMetricSpace X]

/-- Oriented cost density on the plane (standard orientation and conformal structure). -/
def cost (B : Form X) (f : ℂ → X) (z : ℂ) : ℝ :=
  dirichlet (fun _ => 1) f z + B.beta f z

/-- Preservation of the form (intended with isometries). -/
def MapsTo {Y : Type*} (B : Form X) (C : Form Y) (g : X → Y) : Prop :=
  ∀ ⦃s : Set ℂ⦄ ⦃f : ℂ → X⦄, IsOpen s → LocallyLipschitzOn s f →
    ∀ᵐ z ∂volume.restrict s, C.beta (g ∘ f) z = B.beta f z

structure Local (B : Form X) : Prop where
  aemeasurable : ∀ ⦃s : Set ℂ⦄ ⦃f : ℂ → X⦄, IsOpen s → LocallyLipschitzOn s f →
    AEMeasurable (B.beta f) (volume.restrict s)
  le : ∀ ⦃s : Set ℂ⦄ ⦃f : ℂ → X⦄, IsOpen s → LocallyLipschitzOn s f →
    ∀ᵐ z ∂volume.restrict s, |B.beta f z| ≤ mapJac f z
  natural : ∀ ⦃s t : Set ℂ⦄ ⦃f g : ℂ → X⦄ ⦃e : ℂ → ℂ⦄,
    IsOpen s → IsOpen t → Set.MapsTo e s t → ContDiffOn ℝ ∞ e s →
    (∀ z ∈ s, (fderiv ℝ e z).det ≠ 0) → LocallyLipschitzOn t f → Set.EqOn g (f ∘ e) s →
    ∀ᵐ z ∂volume.restrict s, B.beta g z = B.beta f (e z) * (fderiv ℝ e z).det

end Form

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
