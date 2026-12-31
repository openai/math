module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Core.Door
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.LocalAPI

/-!
# Passage from the house (block representation) to the original representation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

def HouseBridge [PeriodRings] : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (c : Core p), c.rep.FinitelyRamified →
    ∃ (_ : NormedAlgebra ℚ_[p] c.K) (C : Crate p c.K),
      ((c.house C).localRep.DRAdmissible (.id _) →
        c.rep.Geometric ∧ ((c.house C).localRep.DdRFil (.id _) 1 = ⊥ → c.rep.Effective))

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
