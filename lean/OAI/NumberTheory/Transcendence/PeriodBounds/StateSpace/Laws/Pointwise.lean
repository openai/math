module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Base
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.BitTests

/-!
# Length harmonic even under pointwise localization
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.CAT MeasureTheory
open scoped OAI.NumberTheory.Transcendence.Schanuel

/-- Harmonicity on interiors and a center-boundary relation, neither requiring
uniform localization. No assertion about continuity up to the boundary here. -/
class PointwiseFacts : Prop where
  interior_harmonic [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {s : Set ℂ} {f : ℂ → StateSpace A t ι} (hf : WHolo f s)
      (h : ∀ z ∈ interior s, (f z).Localized) :
    InnerProductSpace.HarmonicOnNhd (fun z => (f z).length) (interior s)
  mean [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {u : C(Circle, StateSpace A t ι)} (hu : ∀ z, (u z).Localized) (hc : (wCenter u).Localized) :
    Integrable (fun z => (u z).length) OAI.Analysis.Harmonic.circleMeasure ∧
    (wCenter u).length = ∫ z, (u z).length ∂OAI.Analysis.Harmonic.circleMeasure

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
