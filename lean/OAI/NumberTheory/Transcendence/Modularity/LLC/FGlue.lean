module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.DSpec
public import OAI.NumberTheory.Transcendence.Modularity.LLC.ESpec
public import OAI.NumberTheory.Transcendence.Modularity.LLC.FSpec


@[expose] public section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC

open Nat (Primes)

/-- For automorphic forms of weight 2 with the given away Hecke
representation, compare functions and tubes at supersingular points
with automorphic forms on definite quaternions.
-/
class SSFGlue : Prop where
  functions (q : Primes) :
    Supersing.FunctionsGlue q (SSFuncs q)
  stalks (p q : Primes) (hne : q ≠ p) (d : ℕ) :
    Supersing.StalksGlue q (SSRep p q d)

end OAI.NumberTheory.Transcendence.Modularity.LLC
