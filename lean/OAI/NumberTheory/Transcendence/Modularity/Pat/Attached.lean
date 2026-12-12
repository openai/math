module

public import OAI.NumberTheory.Transcendence.Modularity.Galois
public import OAI.NumberTheory.Transcendence.Modularity.Aut.NF

/-!
# Galois representation attached to an Entry

The basic predicate here includes just good-prime unramified and
trace-determinant formulas; further local compatibility in the weighted
attachment theorem.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity

open Arith Arith.Local
open Nat (Primes)

variable {p : Primes}

/-- Weak conditions on attachment, in the arithmetic normalization.
A mod-`p` basis is implicit on each side and required to agree.
-/
structure Entry.Attached (e : Entry) (ρ : Res p) (r : GR GQ (OBar p)) : Prop where
  continuous : Continuous r
  reduce : r.reduceBar = ρ.toBar
  odd : r.det conjQ = -1
  unram : ∀ {q : Primes}, q ≠ p → e.Good q → (r.loc q).Unram
  trace_frob : ∀ {q : Primes}, q ≠ p → e.Good q →
    ιp p (r.tr (FrobQ q)).val = e.T q
  det_frob : ∀ {q : Primes}, q ≠ p → e.Good q →
    ιp p (r.det (FrobQ q)).val.val = q * e.S q


end OAI.NumberTheory.Transcendence.Modularity
