module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Law
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Engine.Wind
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotLaw
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Focus

/-!
# Powered palette
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC

open GaloisReciprocity

variable {K : Sky} {S : Static} {I : Type} [Fintype I]
variable {F : Surface K S} {P : Palette S K.G I}

structure Powered (E : Engine F P) (C B τ : ℝ) : Prop where
  sky : SkyBound K C
  slot : F.SlotLaw
  lens : F.LensLaw
  focus : F.FocusLaw
  law : E.Law
  wind : E.Wind C B τ

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC
