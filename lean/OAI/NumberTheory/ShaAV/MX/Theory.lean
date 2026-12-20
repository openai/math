module

public import OAI.NumberTheory.ShaAV.MX.Arena
public import OAI.NumberTheory.ShaAV.SF.ArenaImpossible

/-!
# Main output of transfer matrix construction
-/

@[expose] public section

namespace SAV.MX

open OAI.NumberTheory.ShaFiniteness Filter

class Theory [ArchTorusKit] : Prop where
  kit (X : AV) [X.Algebraic] [X.Standard] [NeZero X.g]
      (F : Amb) [NumberField F] (h : X.Defined F) :
    ∃ S : Finset Nat.Primes, ∀ᶠ u in largeV X.g, ∀ A : DynData X,
      A.u = u → F ≤ A.K → (∀ q ∈ A.need, q ∉ S) → A.arena.HasKit

end SAV.MX
