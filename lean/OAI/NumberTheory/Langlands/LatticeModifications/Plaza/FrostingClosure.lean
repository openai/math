module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Frosting
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Frosting.FrostingProof
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.VistaClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.TimeLaw.TimeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Stitch
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Weather
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.LocalDay
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.AbbeyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.AvalancheClosure

/-!
# Pricing policy
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

open _root_.Filter Solo

theorem frosting [DayKit] [Reamp.{0}] [DG.Db.Law] :
    ∀ᶠ t in Day.daytime, Frosting t.W t.r t.d := by
  let := Pair.Illum.TimeLaw.proved
  let := themeGrow
  let := Emission.bareDepotLaw
  filter_upwards [weather, voucher, vista, localMarket, haveNativity, avalanche]
    with t h u v m n a
  let := h.1
  exact Frosting.prove u v m n.2 a

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
