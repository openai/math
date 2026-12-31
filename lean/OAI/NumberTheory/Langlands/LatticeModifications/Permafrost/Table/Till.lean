module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis.Venue
public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.AlphaAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier.Silver
public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.CoreAPI

/-!
# Coinage in the till

Sparse credentials at an Exchange table. `Till` is a Currency ledger on
the three batched venues. In `Engraved`, ask:

* Gauges cover, and agree with the deals.
* XP index labels represented in the ledger suffice for the
  interpolation criterion `Anchors` (see Alpha).
* The X and XP footprints of a common glint grid occur among
  those X and XP indices.

The last two are concrete conditions on which indices occur;
we need no quotes on a glint grid.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table

set_option autoImplicit false

open DG Emission Supply PIT Pair Illum Exchange Borealis Glacier Currency
open scoped Ac

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {p : Nat.Primes} {l₀ : S.Scope p} {g₀ : Rise l₀ Unit}
    {I : Type} {U : UFrame I} {f : Starlight}
    [Serre.Available.{0}] [Db.Law]

variable (T : Table g₀ f U) {π : T.Pulse} {e : Spool f U}
    (x : T.X e) (y : T.Y e) (u : T.XP e π)
    {R : Ac.{0}} [Tensor R] [Abel R] [Measured R]

abbrev Till (t : Tax R (f.A U)) (s : Pocketlet (U.store fun _ => f.T) (f.zone U)) :=
  Currency.Ledger.{1,1} t s x.venue.batch y.venue.batch u.venue.batch (Worth.Mask S)

variable {t : Tax R (f.A U)} {s : Pocketlet (U.store fun _ => f.T) (f.zone U)}

abbrev TollGood (l : T.Till x y u t s) : Prop :=
  l.Valid (T.pair x y).swap.batch (T.pairX u y).batch

structure Engraved (l : T.Till x y u t s) : Prop where
  valid : T.TollGood x y u l
  anchors : Anchors u (Set.range l.U.idx)
  cameo : ∃ g : Glint x.finder u.finder u.lens x.scope u.scope, g.Fits ∧
    (∀ k, (x.setup.booth g.band g.plate.budget g.price).idx k ∈ Set.range l.X.idx) ∧
    (∀ k, footprint x u g k ∈ Set.range l.U.idx)

end OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table
