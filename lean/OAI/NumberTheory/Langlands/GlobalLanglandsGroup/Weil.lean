module

public import OAI.NumberTheory.Langlands.LocDefs
public import OAI.NumberTheory.Langlands.GlobalLocalization

/-! Compatibility with Weil localization. -/

@[expose] public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)


variable [HasLoc K]

structure IsWeilSurjection (f : ZF K ι →ₜ* GW ι) : Prop where
  surjective : Function.Surjective f
  finite (v : FinPlace F) :
    ∃ b l, IsWeilLocalization ι v b l ∧ ∀ x, f (locFin K ι v x) = l x.1
  infinite (v : InfinitePlace F) :
    ∃ b, IsWeilLocalization ι v b (f.comp (locInf K ι v))

def LocWeil : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F),
    ∃ f, IsWeilSurjection K ι f

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
