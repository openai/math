module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.SignedDensity
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Triangle

/-!
# Pre-forms

Localized densities on the model triangle.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open Filter Set MeasureTheory MetricMesh
open scoped NNReal

/-- Lipschitz field on the model triangle (unspecified constant). -/
def Thick {X : Type*} [PseudoMetricSpace X] (f : ℂ → X) : Prop :=
  ∃ L, LipschitzOnWith L f patch

variable {X : Type*} [PseudoMetricSpace X]

lemma Thick.loc {f : ℂ → X} (h : Thick f) :
    LocallyLipschitzOn (interior patch) f := by
  obtain ⟨_,h⟩ := h
  exact fun _ _ => ⟨_, _, self_mem_nhdsWithin, h.mono interior_subset⟩

lemma Thick.congr {f g : ℂ → X} (h : Thick f) (e : EqOn f g patch) : Thick g := by
  obtain ⟨L,h⟩ := h
  exact ⟨L,fun _ hx _ hy => by rw [← e hx, ← e hy]; exact h hx hy⟩

lemma Thick.comp {f : ℂ → X} (h : Thick f) {p : ℂ → ℂ} (hp : Thick p)
    (m : MapsTo p patch patch) : Thick (f ∘ p) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,hp⟩ := hp
  exact ⟨_,h.comp hp m⟩

/-- Basic local properties on triangles. -/
structure Drop (B : Form X) : Prop where
  integrable {f} : Thick f → IntegrableOn (B.beta f) patch
  le {f} : Thick f → ∀ᵐ z ∂volume.restrict patch, |B.beta f z| ≤ mapJac f z
  germ {f g} : Thick f → Thick g →
    ∀ ⦃s⦄, IsOpen s → s ⊆ interior patch → EqOn f g s →
      B.beta f =ᵐ[volume.restrict s] B.beta g

universe u

class Drops : Prop where
  unique {X : Type u} [PseudoMetricSpace X] {B C : Form X}
    (h : Drop B) (h' : Drop C)
    (ht : ∀ ⦃f⦄, Thick f → B.total f patch = C.total f patch)
    {f} (hf : Thick f) :
    B.beta f =ᵐ[volume.restrict patch] C.beta f

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
