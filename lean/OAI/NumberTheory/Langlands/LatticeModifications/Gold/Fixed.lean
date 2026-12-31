module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Marquee
public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Stalls
public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Jeweler
public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Splendor
import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Range

/-! # Jubilee with full wages -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold

open Custodian Clearance Mandate Wall Peak PIT Supply _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Rees
section
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {P : Site l y}
  {I : Type} {M : Machine I}

open Lighthouse Ministry Clerk
variable [Serre.Available.{0}] [HaveLocale]
  {j : Jubilee P} {r : Cab M P} {a : Staff M}
  [r.wheel.U.CI]

theorem sparkles
    (sp : Splendor (j.Q r) P.feather.paint)
    (fits : j.H.D.Fits j.H.stamps)
    (f : Fitted j.L (j.duo r a))
    (row : ∀ {h w}, Bracket.Open (j.duo r a) h w →
      ∀ n ∈ Window h,
        FundedRow (j.Q r) P.feather.paint (j.sailX r a) (j.sailY r a)
          ((j.L.C + 1) * h) w n) :
    Sparkles j r a where
  bond sat pawn _ n _ := by
    refine ⟨0,n,n.property.1,?_⟩
    intro w hw hx hy _ _ d _ hd hw'
    apply shared rfl hx hy
    have w' := row hw' n n.property
    exact showtime sat.toSilk sp fits (sat.velvet f n w hw)
      w'.audience pawn hd w'.left.fund.valid
  crossbar n _ _ _ _ _ hx hy hl hr p :=
    Gold.crossbar rfl rfl hx hy sp
      (row hl n n.property) (row hr n n.property) p

end

theorem jeweler_of [HaveLocale] [PrintingKit] [PeriodKit] : Jeweler := by
  intro F _ _ S p l y P I M _ r c j a w
  have : r.wheel.U.CI := w.start.ci
  have k := w.powder.receives
  apply sparkles (splendor k.bank
    ⟨k.vetted.paid,k.vetted.bonus,w.powder.yew⟩ w.powder.aura)
    w.powder.head.fits _ w.radiance.row
  exact ⟨rfl,rfl,rfl,rfl,
    (w.chest.posted false j.X).ledger,(w.chest.posted true j.Y).ledger⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Gold
