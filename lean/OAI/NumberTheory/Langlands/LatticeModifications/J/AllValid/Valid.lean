module

public import OAI.NumberTheory.Langlands.LatticeModifications.J.Volume

/-!
# Interface for validity of J-groups

Applies over a perfect field, even if not algebraically closed.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.J

open AG

class AllValid : Prop where
  valid (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
    (n : ℕ) {E : Type} [Finite E] (σ : Equiv.Perm E) : Valid p k n σ

attribute [instance] AllValid.valid

end OAI.NumberTheory.Langlands.LatticeModifications.J
