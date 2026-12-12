module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.GeometricSeeds


@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.DiagramBounds

variable [Digit] {B : Type} [Fintype B] {I : B → Type} [∀ b, Finite (I b)] {N : ℕ}

def Invoice.TracesSeeds (v : Invoice I N) (s : SeedCompilation.Stage)
    (z : unitInterval) (base : Recipe) : Prop :=
  ∀ {k : ℝ} {R : B → ℕ → Type} {Y : Type} [AddCommGroup Y] [Alphabet Y]
    {m : SampleProduct I R Y} {p : Seating.Plan R N},
      Ready k m p → SeedCompilation.Traced s z base k m p (v.order k m p)

/-- Provenance for an entire invoice. With specified J, T
and common torch interpolation fraction; see `SeedCompilation.Traced`. -/
def Invoice.Taste (v : Invoice I N) (J T : ℝ) : Prop :=
  ∃ (s : SeedCompilation.Stage) (z : unitInterval) (base : Recipe),
    s.J = J ∧ s.T = T ∧ (z : ℝ) ∈ Set.Ioc (0:ℝ) (1/2) ∧ v.TracesSeeds s z base

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.DiagramBounds
