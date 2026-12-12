module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.Basic

/-!
# Higher cohomology

Auxiliary confirmation of "acyclic" in *Arithmetic estimates* §C.3. We use Čech
cohomology vanishings, by definition: cocycles on any open cover
split on refinement. H¹ spelled out in Basic; here H² and higher.
(Unrestricted tuples. See also Geo.Betti.Subdivision: differential
below is a definitional match.)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set
namespace Line.Cech

variable {S ι : Type} {m : ℕ}

abbrev Meet (u : ι → Set S) (i : Fin m → ι) : Set S := {x | ∀ j, x ∈ u (i j)}

def diff (g : (Fin m → ι) → S → ℂ) (i : Fin (m+1) → ι) : S → ℂ :=
  ∑ j : Fin (m+1), (-1 : ℤ) ^ (j : ℕ) • g (i ∘ j.succAbove)

variable [TopologicalSpace S] [ChartedSpace ℂ S]

/-- Split cocycles on a refinement: Čech H^{n+1} vanishing. -/
def Vanishes (L : Line S) (n : ℕ) : Prop :=
  ∀ (ι : Type) (u : ι → Set S), (∀ i, IsOpen (u i)) → (∀ x, ∃ i, x ∈ u i) →
    ∀ g : (Fin (n+2) → ι) → S → ℂ,
      (∀ i, ∀ x ∈ Meet u i, L.Regular (g i) x) →
      (∀ i, EqOn (diff g i) 0 (Meet u i)) →
      ∃ (κ : Type) (p : κ → ι) (v : κ → Set S),
        (∀ a, IsOpen (v a)) ∧
        (∀ x, ∃ a, x ∈ v a) ∧
        (∀ a, v a ⊆ u (p a)) ∧
        ∃ h : (Fin (n+1) → κ) → S → ℂ,
          (∀ a, ∀ x ∈ Meet v a, L.Regular (h a) x) ∧
          ∀ a, EqOn (g (p ∘ a)) (diff h a) (Meet v a)

end Line.Cech

/-- Vanishing of all higher Čech cohomology in degrees ≥2. -/
def Higher : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    (L : Line S) (n : ℕ), Line.Cech.Vanishes L (n+1)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
