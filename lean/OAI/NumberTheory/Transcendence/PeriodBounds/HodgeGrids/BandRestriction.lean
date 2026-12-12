module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.BandIntervals
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Nesting

/-!
# Restrictions on intervals in full bands

Backing for *Arithmetic estimates* G.11, if also considering an interval within the finite-register
macro calculation itself ("entire interval" in this even larger sense).
Credits throughout as usual.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Grid

open LimitStates Set
open scoped Alphabet

/-- A length-retaining band on a local interval retains the order, meet, join,
metric and length differences even on the entire larger interval (taking any
representatives between those endpoints in the full band calculation).
Here we don't even need a width bound. -/
def BandRestrictionLaws : Prop :=
  ∀ [Digit] [FullBand.Core] {α : Type} {B : Batch α} [B.VanishingBatch] {t : Therm}
    {I : Type} [Finite I]
    {a b : FullBand B t I} {J : α → DigitBand I},
    a ≤ b → a.Local b → a.Retains b J →
    ∀ u, ∀ x ∈ Icc (a.fullIn u) (b.fullIn u), ∀ y ∈ Icc (a.fullIn u) (b.fullIn u),
      let f := Obj.window (X := fun p => radial p.2) (B := B.deepIn u)
        (fun p => J p.1)
      (f x).length - (f y).length = x.length - y.length ∧
      (f x ≤ f y ↔ x ≤ y) ∧
      f (x ⊓ y) = f x ⊓ f y ∧
      f (x ⊔ y) = f x ⊔ f y ∧
      (f x).sq (f y) = x.sq y

end OAI.NumberTheory.Transcendence.PeriodBounds.Grid
