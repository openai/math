module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Families
public import OAI.NumberTheory.Langlands.Sharing
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Factors
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Full
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Backbone.Extra
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Spine
public import OAI.NumberTheory.Langlands.WeightMonodromy.Spine
import OAI.NumberTheory.Langlands.CompanionsProof
import OAI.NumberTheory.Langlands.Arithmetic
import OAI.NumberTheory.Langlands.GaloisReciprocity.Dictionary
import OAI.NumberTheory.Langlands.LAG.SimpleEigen

/-! P8 families and companions consequences from the spines. -/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

structure Consequences [PeriodRings] [LocalWDData] : Prop where
  family : ExactLocalCompatibilityPlus
  companions : CompanionsTheorem
  compatibility : CompanionsCompatibility
  operations : CompanionsOperations
  models : CommonModelsTheorem
  sharing : ModelSharing
  localProducts : LocalProducts

variable [PeriodRings] [LocalWDData] [_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Spine] [_root_.OAI.NumberTheory.Langlands.WeightMonodromy.Spine] [ReciprocitySpine] [Backbone]


theorem consequencesFinal [_root_.OAI.NumberTheory.Langlands.WeightMonodromy.ExactLocalCompatibility]
    {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid]
    (h : ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
      (ι : QpBar p ≃+* ℂ) (n : ℕ), 0 < n → Reciprocity F ι n) :
    Consequences := by
  let := arithmeticInput
  let := fssParameter
  let := polynomialFields
  let := stableBases
  let := LAG.simpleEigenAPI
  let := companions_theorem T.K
  let := companionsOperations T.K
  let := companionsCompatibility T.K
  let := fieldEnlargement
  exact ⟨exactLocalCompatibilityPlus (fun _ => wd_fss T.K),
    inferInstance, inferInstance, inferInstance,
    commonModelsTheorem, modelSharing h, localProducts T.K⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity
