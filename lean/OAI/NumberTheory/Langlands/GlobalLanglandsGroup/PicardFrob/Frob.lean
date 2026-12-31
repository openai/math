module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PicardDefs
public import OAI.NumberTheory.Langlands.Prime
public import OAI.NumberTheory.Langlands.GlobalDefs
public import OAI.NumberTheory.Langlands.PlacesLocal
public import OAI.NumberTheory.Langlands.Uniformizer

/-! Picard map at Frobenius places. -/

@[expose] public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

open _root_.Filter

variable [Stabilizers K] [HasPicard K]

class PicardFrob : Prop where
  eventually {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
    (χ : HeckeChar F) :
    ∀ᶠ v in cofinite, ∀ f ∈ frobs K ι v,
      χ (picard K ι f) = χ.localComponent v (uniformizer _)

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
