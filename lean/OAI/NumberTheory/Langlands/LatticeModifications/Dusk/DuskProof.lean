module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dusk.Watch.DuskHarmony
public import OAI.NumberTheory.Langlands.LatticeModifications.Dusk.Recital

/-! # Arranging the watch -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Dusk
open ArithmeticIntersections Arith FundamentalCurve ArithmeticShtukas GlobalLanglandsGroup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
variable (W : Palace S) (T : Tower W.B) [T.ProductLaws]

variable [VelocityKit.{0}] [W.Excellent]
variable [T.Valid] [SecondCountableTopology T.K]
variable [Festival.VoucherAPI] [Concerto] [RankQuotients.{0}] [T.SecantLaws]

theorem arrange (m : Marking W.B) (suit : W.f.SuitableInk m) :
    ∃ a : Watch W T, a.Virtues ∧ a.InTune m := by
  let := W.center
  let r (d : Donor T.K) := W.root d.p d.eval
  choose g hg using fun d => recital W.toVestibule T
    W.headliner m suit d (W.stored d.p d.eval).attained
    (r d).actual (r d).site (r d).landed.cast.symm (r d).sings
  exact ⟨⟨g⟩, ⟨fun d => (hg d).1, fun d => (hg d).2.1⟩, fun d => (hg d).2.2.2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Dusk
