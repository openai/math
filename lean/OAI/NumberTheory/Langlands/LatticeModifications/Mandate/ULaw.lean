module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Cab.Chest
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Year
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Photo

/-!
# Unary economics interface
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mandate

open Supply Lander Author
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type}
  {U : UFrame I} {K : Ac.{0}} [Tensor K] {E : Costumer K}
  {σ : Script} {T : Plate l E σ}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape T D} {b : Album x U} {P : Site l y}

namespace Year

variable (a : Year b P)

/-- Eligibility of the unary policies at a head. -/
structure Approved (H : Head P) (border : Legend.Patch l) : Prop where
  current : a.Current
  ci : U.CI
  ages (d) : ∃ n deck, b.run.years.Age U b.run.buttons n deck (P.side d) a.m ∧
    n (P.s.slot d) = S.clock.totalDim
  folio : b.Folio border
  lit : H.Lit border

structure Grant (H : Head P) : Prop where
  chest : a.cab.Chest H
  fits (d X n) :
    (∃ deck, b.run.years.Age U b.run.buttons n deck (P.side d) a.m) →
    n (P.s.slot d) = S.clock.totalDim →
    Teller.Deposit.Fits (x := b.run.years) (p := b.run.wide) (m := a.m)
      (a.cab.till H d X).deposit b.run.buttons n
  valid : (Job.year b.run.years a.m).Valid U

end Year

class UnaryLaw : Prop where
  grant
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type}
    {U : UFrame I} {K : Ac.{0}} [Tensor K] {E : Costumer K}
    {σ : Script} {T : Plate l E σ}
    [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {D : Vox R p C} {x : Tape T D} {b : Album x U} {P : Site l y}
    {a : Year b P} {H : Head P} {border} :
      a.Approved H border → a.Grant H

lemma Year.Approved.grant [UnaryLaw] {a : Year b P} {H border}
    (g : a.Approved H border) : a.Grant H :=
  UnaryLaw.grant g

end OAI.NumberTheory.Langlands.LatticeModifications.Mandate
