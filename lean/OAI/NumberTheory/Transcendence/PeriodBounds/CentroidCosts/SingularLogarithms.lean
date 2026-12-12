module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.ModelData
public import OAI.NumberTheory.Transcendence.Schanuel.Spectrum.SingularValues
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.ValuedDiagonalization

/-!
# Singular logarithms in either local geometry

Links the prior archimedean and nonarchimedean LogSVD languages for
full-row-rank matrices.
-/

@[expose] public section
namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel Spectrum

/-- The given function supplies the pitch (log singular values). -/
def ValuationType.Pitched (f : ValuationType)
    {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (M : Matrix X Y ℂ) (p : X → ℝ) : Prop :=
  match f with
  | .arch => ∃ s : LogSVD M, s.pitch = p
  | @ValuationType.frost _ _ => ∃ s : ValuedSVD M, s.pitch = p

end OAI.NumberTheory.Transcendence.PeriodBounds
