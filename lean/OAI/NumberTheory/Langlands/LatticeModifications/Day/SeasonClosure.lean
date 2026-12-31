module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Coinage
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
import OAI.NumberTheory.Langlands.LatticeModifications.SeasonRedeem
import OAI.NumberTheory.Langlands.LatticeModifications.Currency.LedgerAPI.CoreClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Currency.AlphaLaw.AlphaClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.RimClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.LocalDay
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.ExoClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.MorayClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.CoreLaw.CoreClosure
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.LatticeModifications.XP.ServiceClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.PolarClosure

/-! Foreign pairing criterion. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open _root_.Filter
open scoped AG.Concrete Concrete

public theorem foreignMoney [DayKit] [Reamp.{0}] [DG.Db.Law] :
    ∀ᶠ t in daytime, Plaza.Foreign t.W t.r t.d := by
  filter_upwards [Plaza.capsule, Plaza.localMarket, port] with t kiosk market ok
  have := Currency.LedgerAPI.proved.{1,1}
  have := Currency.AlphaLaw.proved
  have := Pair.Illum.rimLaw
  have := Pair.Illum.CoreLaw.proved
  have := Lab.BookLaw.proved
  have := sealLaw
  have := XP.haveService
  have := Permafrost.polar
  intro _ _ _ _ _ serves up
  exact Plaza.redeem kiosk market ok serves up

end OAI.NumberTheory.Langlands.LatticeModifications.Day
