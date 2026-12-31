module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.BoundedBelow.Cost
public import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table.Sky.Issued
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis.Venue
public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.CanIssue.FullBase

/-!
# Criteria to use the Transplant construction

These include length control for detection, and conditions for making
kernels passive; see `CanIssue`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency
open DG Permafrost Emission Pair Pair.Illum

structure Foundation : Prop where
  can {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
      {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}
      {I : Type} {U : UFrame I} {f : Starlight}
      [Serre.Available.{0}] [Db.Law]
      {T : Table g f U} {H : T.Sky} (h : H.Issued)
      {e} (x : T.X e) (y : T.Y e) (u : T.XP e H.x) {P Q}
      (hx : BoundedBelow x.O P) (hy : BoundedBelow y.O Q) :
    CanIssue x.venue.batch y.venue.batch u.venue.batch
      (T.pair x y).swap.batch (T.pairX u y).batch (stepBank U _) P Q

end OAI.NumberTheory.Langlands.LatticeModifications.Currency
