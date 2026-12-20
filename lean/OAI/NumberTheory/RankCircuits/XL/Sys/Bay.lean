module

public import OAI.NumberTheory.RankCircuits.XL.Gal.Packet

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Module Filter
open scoped Topology

/-- An anchored localization.

The field `seed` is used for trace labels, not as a matrix-normalized lift.
In particular `seed.bar` needn't literally be `anchor.bar`. -/
structure Bay (p : Primes) where
  anchor : Anchor p
  seed : GRep p
  trace (g : GQ) : seed.bar.tr g = anchor.bar.tr g

namespace Bay
variable {p : Primes} (b : Bay p)

abbrev packets := Packet b.anchor

lemma bar_trace (g : GQ) :
    PadicInt.toZMod (b.seed.tr g) = b.anchor.bar.tr g :=
  (b.seed.bar_tr g).symm.trans (b.trace g)

lemma bar_traceFr (q : Primes) :
    PadicInt.toZMod (b.seed.trFr q) = b.anchor.bar.trFr q := b.bar_trace _

lemma reduces_trace (g : GQ) :
    Reduces (ink p (b.seed.tr g)) (b.anchor.bar.tr g) :=
  ink_reduces_iff.mpr (b.bar_trace _)
