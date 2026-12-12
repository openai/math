module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.Pricing
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.Blend

/-!
# Two finite circuit costs

More pins for *Arithmetic estimates* §D.6 (flow) and E.9 (finite restriction).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open SurfaceMetric SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel Circuit CAT Filter Topology
open scoped unitInterval

open scoped NNReal

class Stamp.Voyage : Prop where
  sail {X : Type 1} [MetricSpace X] [CompleteSpace X] [Nonempty X]
      [WSpace X] [Space X] [DiskSpace X] [PureSpace X]
      (r : Ray X) (s : ℝ≥0) :
    Stamp.Gentle (r.flow s)

open scoped Alphabet in
class CircuitCosts : Prop where
  crop [Digit] {A : Arena} [A.Spry]
      {ι : Type} [Finite ι]
      {T S : Type} [TopologicalSpace T] [TopologicalSpace S] {p : T → S} {Ω : Expo p}
      {ρ : deck p → Matrix ι ι ℤ} (hρ : IsIntegralRep ρ)
      {R J : Region} {f : T → A (Labels (R.all ι))}
      (hf : A.Hosts Ω (hρ.labels R) f)
      (hc : ∀ x, ∃ s : Therm, Arena.Caps s.l s.u (f x))
      (hj : J.all ι ≤ R.all ι) :
    A.Hosts Ω (hρ.labels J) (fun x => DigitBand.crop hj (f x)) ∧
    A.total Ω (fun x => DigitBand.crop hj (f x)) ≤ A.total Ω f

end OAI.NumberTheory.Transcendence.PeriodBounds
