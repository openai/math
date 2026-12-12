module

public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.System
public import OAI.NumberTheory.Transcendence.Schanuel.ThermalSystem.Calibration
public import OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison.ExpressionReflection

/-!
# Existence of a distance comparison

Admissible pairs and calibration data yield a comparison once the expression-level comparison is available.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison

open OAI.NumberTheory.Transcendence.Schanuel
open OAI.NumberTheory.Transcendence.Schanuel.Calibration Pairing

class DistanceComparisonExistence : Prop where
  exists_comparison : ∀ {p : Plan} (f : SelectedScales p), f.Focus → (∀ i s, GHZ.Ready (f.env i s)) →
    ∃ E : StateFamily f,
      (∀ i s, Nonempty (E i s).Kit) ∧
      ∀ w : Waist p, ∃ H : ClosedPairs f w E,
        ∀ (P : OperatorAdmissibility f) (s : p.P) (θ : f.I → Phases),
          ExpressionDistanceComparison P w s θ → DistanceComparison P H s θ

end OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison
