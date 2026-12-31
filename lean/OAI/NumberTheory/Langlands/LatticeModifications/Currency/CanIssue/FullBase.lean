module

public import OAI.NumberTheory.Langlands.LatticeModifications.GaugeAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Latch
public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.DetectAPI

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency

open Pair
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {S E : Ac.{0}} [Tensor S] [Abel S] [Measured S] [Abel E] [Measured E]
  {F : AF S E} {A : Active F} {T : Store.{0}} {d : Stored T A} {r : T.Region}

variable {M : Type} [GeneralizedBooleanAlgebra M]

/-- Premises in the criterion of `FullAPI` for extending one pair
of good, paired poses to a valid ledger (tax the identity).

They include compatibility of paid kernels with ordinary ones (`slip`),
a descent premise for ranges (`latch`), transport of bank credit
(`duel`), and control of views at the prices in question. -/
structure CanIssue (x y u : Venue.{1} d r)
    (Dx : Deal x.hall y.hall M) (Du : Deal y.hall u.hall M)
    (bank : Bank S) (P : Price x.cat) (Q : Price y.cat) : Prop where
  ordinary : Dx.Good bank
  paid : Du.Good bank
  xcovers : x.hall.Covers
  ycovers : y.hall.Covers
  ucovers : u.hall.Covers
  reserve : T.Bank r
  latch : Latch d
  duel : Duel bank A
  slip (k : u.ix) : ∃ (i : x.ix) (f : Mor (u.hall.wire k) (x.hall.wire i)), ∀ j ω,
    (f ▷ₐ y.hall.wire j).pull (Dx.ker i j ω) = Du.swap.ker k j ω
  xcost : Controlled x.hall P
  ycost : Controlled y.hall Q

end OAI.NumberTheory.Langlands.LatticeModifications.Currency
