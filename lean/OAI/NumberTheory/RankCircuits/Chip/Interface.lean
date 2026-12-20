module

public import OAI.NumberTheory.RankCircuits.Chip.Engine
public import OAI.NumberTheory.RankCircuits.Mean

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Chip

variable {S : Scene} {K : Type} [Field K] [NumberField K] {p : Nat.Primes}

/-- Agreement between engines and costs. -/
def Agree (C : Config.Costs S K) (v : FinEmb K p) : Prop :=
  ∀ (R : Type) [Infinite R], ∃ (I : Type 1) (eng : I → Engine S R v) (E : Mean I),
    ∀ {α : Type} [Finite α] [Nonempty α] (c : Config S K α), c.Valid →
    ∃ f : I → ℝ, (∀ i, (eng i).cost c 0 = f i) ∧
      Mean.Bounded f ∧ C.cost (.fin ⟨p,v⟩) c = E.avg f

end OAI.NumberTheory.RankCircuits.Chip
