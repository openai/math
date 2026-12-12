module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.SurfaceCosts

/-!
§C: symmetry in sampling. Uniform-in-c version of Crew.array (FieldRecovery.Garden).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity
open FieldRecovery SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter
open scoped Topology

/-- Deck symmetric samplings at small spacing and relative size. -/
def SymmetricSampling : Prop :=
  ∀ {S : Type} [MetricSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {H : Subgroup (S ≃ₜ S)}, Crew H → Tame S → ∀ E : Set S, E.Finite →
    ∃ A b : ℝ, 1 ≤ A ∧ 0 < b ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ c ∈ Ioo 0 b,
      ∃ (ι : Type) (_ : Finite ι) (P : ι → Port S), Etch A h c P ∧
        Loaded P ∧ (∀ g ∈ H, Invariant P g) ∧
        (∀ i, Disjoint E ((P i).add (Real.log 16)).disk) ∧
        (∀ i, ∀ x ∈ E, h / A ≤ dist x (P i).center) ∧
        (∀ g ∈ H, ∀ i, ∃ j, (P j).level = (P i).level ∧
          EqOn (g ∘ (P i).tile) (P j).tile (closedBall 0 ((P i).add (Real.log 16)).radius))

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity
