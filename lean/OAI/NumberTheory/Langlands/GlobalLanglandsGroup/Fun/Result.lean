module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.Transfer
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.BoxUnit
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.Independence
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.TensorPower
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Analytic
public import OAI.NumberTheory.Langlands.FunWeil
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.FiniteProof

/-! The results in P6 §7, up to fun:straight, that do not mention the
curve. Curve-related targets: `TransferCoeff`, `AbTime`, `AllStraight`.
-/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun

structure Result : Prop where
  independence : Independence
  unramified {F : Type} [Field F] [NumberField F] (A : Isobar F) :
    ∀ᶠ v in Filter.cofinite, A.Unramified v
  transfer : Transfer
  tensorPower : TensorPower
  boxUnit (F : Type) [Field F] [NumberField F] : BoxUnit F
  pairingOrder (F : Type) [Field F] [NumberField F] : PairingOrder F
  inductionFactors {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    (f : F →+* E) (B : Isobar E) : InductionFactors f B
  strongArtin (F : Type) [Field F] [NumberField F] : StrongArtin F
  artinField {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    (f : ClosureHom F E) : ArtinField f
  artinCriterion (F : Type) [Field F] [NumberField F] : ArtinCriterion F
  weilReciprocity {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) :
    WeilReciprocity ι

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun
