module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.LocalMarket.Local
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Capsule.LocalProof
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.ExoClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.AbbeyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Weather
import OAI.NumberTheory.Langlands.LatticeModifications.XP.ServiceClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier.EpochLaw.EpochClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.PolarClosure
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose

/-! Local market activation. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

open _root_.Filter
open scoped AG.Concrete Concrete

public theorem localMarket [DayKit] [Reamp.{0}] [DG.Db.Law] :
    ∀ᶠ t in Day.daytime, LocalMarket t.W t.r t.d := by
  filter_upwards [capsule, Solo.weather, Solo.haveAbbey] with t k w a
  have := w.1
  have := XP.haveService
  have := Lab.BookLaw.proved
  have := Exchange.Glacier.EpochLaw.proved
  have := Permafrost.polar
  have := sealLaw
  exact k.localMarket

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
