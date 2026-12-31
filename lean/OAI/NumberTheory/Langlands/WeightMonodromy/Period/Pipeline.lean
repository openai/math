module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Spread.GoodTrace
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Tests

/-! # Output of the period argument -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

/-- The period pipeline: power tests give the collision profile; rank tests give
rank and nullity bounds.

`ady` is a predicate on frame data, so this statement is independent of the
p-adic Hodge rings implementation. -/
structure Pipeline (ady : Spread → Prop) : Prop where
  powers : ∀ {P : Spread}, P.GoodTrace → ady P → ∀ T : PowerTest P, T.Outcome
  ranks : ∀ {P : Spread}, P.GoodTrace → ady P → ∀ T : RankTest P, T.Outcome
