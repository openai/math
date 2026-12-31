module

public import OAI.NumberTheory.Langlands.Probe.Splinter.Ascent.SplinterAsc
public import OAI.NumberTheory.Langlands.CompleteDef

/-!
# Completeness produces ascents from monotone sequences
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe

open CategoryTheory Limits TriCat Splinter

/-- In a complete price, any monotone sequence of splinters in a narrow
band admits a limiting upper bound (an `Ascent`), in a band with an
arbitrarily small relaxation of the strict lower bound. -/
def AscentAPI : Prop :=
  ∀ {C : TriCat.{0}} {P : Price C} (_ : P.Complete)
    {X : C} {c a b : ℝ}, c < a → a ≤ b → b < c + 1 →
    ∀ {s : ℕ → Splinter X}, (∀ n, (s n).Band P a b) → (∀ n, s n ≤ s (n+1)) →
    ∃ t, Ascent P c b s t

end OAI.NumberTheory.Langlands.Probe
