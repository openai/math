module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Reliable
public import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.World.Purity
public import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Comparison
public import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.World.Polygon

/-!
# Headline charter for Paper 7

A, B and C in one theorem.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Charter

set_option autoImplicit false
universe u

def Statement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    ∃ L : Library p, Reliable L ∧
      ∀ (F : Type) [Field F] [NumberField F],
        (L F).WeightMonodromyAndIntegrality ∧
        ExactCompatibility.{u} L F ∧
        (L F).HodgeBounds

end OAI.NumberTheory.Langlands.WeightMonodromy.Charter
