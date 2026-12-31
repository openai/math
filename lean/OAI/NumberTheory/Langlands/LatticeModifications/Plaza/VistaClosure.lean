module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Voucher
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Vista.VistaProof
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Voucher.VoucherProof
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Weather
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Stitch
import OAI.NumberTheory.Langlands.LatticeModifications.Halcyon.DaysClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.WispyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.BiasClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.PrizeClosure

/-!
# Vista policy
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

open _root_.Filter Solo

theorem vista [DayKit] [Reamp.{0}] [DG.Db.Law] :
    ∀ᶠ t in Day.daytime, Vista t.W t.r t.d := by
  filter_upwards [payday, bias, Solo.proxy, prize] with t h b q p
  let := h
  exact Vista.prove (p) b q Halcyon.shift

theorem voucher [DayKit] [Reamp.{0}] :
    ∀ᶠ t in Day.daytime, Voucher t.W t.r t.d t.c := by
  let := themeGrow
  let := Emission.bareDepotLaw
  filter_upwards [weather, payday, bias, prize] with t both h b p
  let := both.1
  let := h
  exact Voucher.prove (p) b

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
