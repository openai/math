module

public import OAI.NumberTheory.Transcendence.Modularity.Setup

/-!
# Level lowering step

Given a lifting setup with a gap witness at q and probe (χ,1) of order dividing p there, pass
to an entry with spherical probe at q and the same probes elsewhere.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Modularity

open Nat (Primes)

def Lower : Prop :=
  ∀ {p : Primes}, p.val ≠ 2 →
  ∀ {ρ : Res p} {S P B}, Setup ρ S P B → P.Basic →
  ∀ {q : Primes}, q ∈ S → q ≠ p → Def.GapWitness ρ B q → 2 < q.val →
  ∀ (χ : GLq.XT q), χ ^ p.val = 1 → P q = .dia χ 1 →
    (P.set q .sph).Fires ρ

end OAI.NumberTheory.Transcendence.Modularity
