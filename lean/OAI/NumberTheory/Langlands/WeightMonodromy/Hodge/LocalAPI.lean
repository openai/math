module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Place
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Tests
public import OAI.NumberTheory.Langlands.FRep

/-!
# Local obstruction

The de Rham and nonnegative-weight conclusions, parametrized by the arithmetic
arsenal predicate on precision games.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge

structure LocalAPI [PeriodRings] (a : Arsenal) : Prop where
  w {p : ℕ} [Fact p.Prime] (B : Blocks p) : TestedW a B →
    B.localRep.DRAdmissible (.id _)
  e {p : ℕ} [Fact p.Prime] (B : Blocks p) : TestedW a B → TestedE a B →
    B.localRep.DdRFil (.id _) 1 = ⊥

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge
