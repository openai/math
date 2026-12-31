module

public import OAI.NumberTheory.Langlands.Params
public import OAI.NumberTheory.Langlands.Param.SpDefs

/-! # Steinberg seed -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Reeds

open Langlands

open _root_.NumberField

def Seed : Prop :=
  ∀ v : FinPlace ℚ, ∃ π : UCusp ℚ 2,
    π.params.finite v = Param.sp 1 1 ∧
    ∀ w : InfinitePlace ℚ, π.params.infinite w = (ArchBlock.plane 2 0).param w.Comp

end OAI.NumberTheory.Langlands.GaloisReciprocity.Reeds
