module

public import OAI.NumberTheory.Transcendence.Modularity.EC.Scheme
public import OAI.NumberTheory.Transcendence.Modularity.GalEC.Trace
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Sys
public import OAI.NumberTheory.Transcendence.Arith.Local.Defs

/-!
# Trace bridge for `cor:twists`

Assembly node.
-/

@[expose] public section

open Filter

namespace OAI.NumberTheory.Transcendence.MixedTate.Twists

open Arith.Local Groups

/-- For elliptic curves over ℚ, geometric Frobenius traces on the realized H¹
agree with the trace formula from point counts, at all but finitely many primes.
(The parameter pp does not affect the ℓ-adic part of the realized system.) -/
class ECTrace : Prop where
  trace (pp : Deep.PP) (E : Modularity.EC ℚ) {n : Type} [DecidableEq n] [Fintype n]
    (r : (Cell.single E.scheme).Frames (algebraMap ℚ ℂ) 1 n) (ℓ : Nat.Primes) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ (i : qbar →+* PadicAlgCl p) (σ : GK ⊥),
    IsGeoFrobK ⊥ i σ → ((r.sys pp ⊥).rho ℓ σ).val.trace = (E.a p : ℂ)

end OAI.NumberTheory.Transcendence.MixedTate.Twists
