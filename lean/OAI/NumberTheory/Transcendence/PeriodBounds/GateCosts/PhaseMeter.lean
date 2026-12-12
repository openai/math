module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.LiftedGates
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.TemperatureCondition
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.OriginalSpaces
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Measurements

/-!
# Glass: the actual phase meter
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel.Circuit
open scoped Alphabet

section
variable [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]

variable {X Q : Type} [Alphabet X] [Finite Q] [Nonempty Q] [F.Admit Q]

abbrev lens (n : ℕ) (X Q : Type) [Alphabet X] [Finite Q] [Nonempty Q] [F.Admit Q] :=
  (black F n X).pair (white F n Q)

abbrev seat (a : F.A X) (Q : Type) [Finite Q] [Nonempty Q] [F.Admit Q] (u : ℝ) :=
  F.R.embed a ⊠ frost F Q u

/-- Charge for complex exponents p (entries exp(k·p)). -/
def charge (u : ℝ) (a : F.A X) (p : X → Q → ℂ) : ℝ := by
  classical
  letI := Fintype.ofFinite Q
  exact (lens F 0 X Q).fee (seat F a Q u)
    (drive F 0 fun x => OAI.NumberTheory.Transcendence.Schanuel.ComplexGL.wave (fun q => F.k * p x q))

def glass : CuspComparison.Meter F.A where
  fee u a p := letI := F.A.alphabet a; charge F u a p

end

/-- Supporting interface: the actual phase meter meets the CuspComparison specification. -/
class PhaseCostControl : Prop where
  ready : ∃ toll : ℝ → ℝ, (∀ r, 0 ≤ toll r) ∧
    ∀ [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] [F.MatchedTemperature],
      (glass F).Laws F.k toll

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
