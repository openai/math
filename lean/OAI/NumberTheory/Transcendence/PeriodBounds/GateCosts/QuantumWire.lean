module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.RegisterTemperatures
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.Orbit
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.LabelControls

/-!
# Reader

Syntax for F10.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation

variable [OperatorBounds] [Stabilize.{1,1}] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]

/-- Quantum wire (single tap), temperature in arena units. -/
abbrev quantumWire (n : ℕ) (Q : Type) [Finite Q] [Nonempty Q] (v : ℝ) := F.flask n Q v v

variable (n : ℕ) (X Q : Type) [Finite X] [Nonempty X] [Finite Q] [Nonempty Q]

/-- Label and ghost input state. -/
def reader (b t v : ℝ) : Dome F.C F.Bin (F.page n (X × Q)) :=
  run (F.zipG n X Q) (F.flask n X b t ⊠ quantumWire F n Q v)

/-- Readers with arbitrary bottom b and top t and ghost v bounded. -/
def readers (R : ℝ) : Set (Dome F.C F.Bin (F.page n (X × Q))) :=
  {a | ∃ b t v, b ≤ t ∧ |t| ≤ R ∧ |v| ≤ R ∧ a = reader F n X Q b t v}

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
