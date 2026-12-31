module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.PrizeOrigin.Origin
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.PrizeProof
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.ProofOrigin
import OAI.NumberTheory.Langlands.LatticeModifications.Palm.ThriftClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Weather
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.WispyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.BookClose

/-!
# Day policies for unary creator marker economics
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

open _root_.Filter Solo
open scoped AG.Concrete Concrete

theorem prize [DayKit] [Reamp.{0}] :
    ∀ᶠ t in Day.daytime, ∀ [Payroll t.W], Prize t.W t.r t.c t.d := by
  have := Palm.thriftLaw
  filter_upwards [weather, payor] with t h p
  have := h.1
  intro
  exact prize_of p

theorem prizeOrigin [DayKit] [Reamp.{0}] :
    ∀ᶠ t in Day.daytime, ∀ [Payroll t.W], PrizeOrigin t.W t.r t.c t.d := by
  have := Palm.thriftLaw
  have := Lab.BookLaw.proved
  have := sealLaw
  filter_upwards [payor] with t p
  intro
  exact prizeOrigin_of p

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
