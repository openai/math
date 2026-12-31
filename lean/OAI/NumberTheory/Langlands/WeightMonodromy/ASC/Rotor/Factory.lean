module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Reel
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Encoding
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.RecipePalette
public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Input
public import OAI.ArithmeticGeometry.Langlands.RedLevel

/-!
# Rotor producer

Intermediate interface in ASC. One interpolation input at a time.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith GaloisReciprocity

variable {R : Arith} [Ambient R] {S : Static}

/-- Equipped emitter orientation for an interpolation input.
The label field is always the level field (minimal one). -/
def Factory (V : ∀ F : GField, Reel R F.G) (away : Set R.Place)
    (M : Mount S R) (c : Climate S)
    [PeriodRings] {ℓ : ℕ} [Fact ℓ.Prime] (X : Interp.Input ℓ) : Prop :=
  ∃ C₀ : ℝ, ∀ C ≥ C₀, ∀ (n : ℕ) (I : Type) [Finite I] [Nonempty I]
      (D : Recipe (X.ρ.level n).G I),
    Encoding X.ρ n (X.ρ.level n) D →
    ∀ B τ : ℝ, 1 ≤ B → 0 < τ → D.Frame c B →
    ∃ t, Runs (V _) away M (D.palette c) t C B τ

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
