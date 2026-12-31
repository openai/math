module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dusk.DuskGal
import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI.TowerAPIClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelClosureArtin

/-! # DuskGal closure -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Dusk
open ArithmeticIntersections Arith FundamentalCurve

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
variable (W : Palace S) (T : Tower W.B)

theorem galLevel [W.B.Valid] [T.Valid] : GalLevel W T := by
  have := TowerAPI.proved
  have := artinLevelAPI
  exact galLevel_aux W T

end OAI.NumberTheory.Langlands.LatticeModifications.Dusk
