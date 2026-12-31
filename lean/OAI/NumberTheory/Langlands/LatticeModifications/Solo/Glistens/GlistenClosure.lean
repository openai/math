module

public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Glistens.Glisten
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.GlistenProof
import OAI.NumberTheory.Langlands.Law.CoreClosure
import OAI.NumberTheory.Langlands.Law.JoinClosure
import OAI.NumberTheory.Langlands.Law.EnvelopeClosure
import OAI.NumberTheory.Langlands.Law.AttainClosure
import OAI.NumberTheory.Langlands.StockClosure
import OAI.NumberTheory.Langlands.Transverse.BaseStrongOpAPI.StrongOpClosure
import OAI.NumberTheory.Langlands.Transverse.BaseTailsAPI.BaseClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Retrolaw.SeedLaw.SeedClosure

/-! Closure: glistening in a palace with valid base. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticShtukas

open ArithmeticIntersections Arith Pair.Illum

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [Reamp.{0}]
  (W : Palace S)

public theorem Glistens.proved [W.B.Valid] : Glistens W := by
  have := Stock.ensemble_end
  have := Transverse.BaseStrongOpAPI.proved
  have := Transverse.BaseTailsAPI.proved
  have := Retrolaw.SeedLaw.proved
  exact glistens W

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
