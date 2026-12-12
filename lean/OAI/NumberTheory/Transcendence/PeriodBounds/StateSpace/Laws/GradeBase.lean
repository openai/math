module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Ambient

/-!
# Grading ambient pads — law statements
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace AmbientSpace

class GradeBaseLaw : Prop where
  sq_grade [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      (x y : AmbientSpace A t (ι ⊕ κ)) :
    dist x.gradeQ y.gradeQ ^ 2 + dist x.gradeK y.gradeK ^ 2 ≤ dist x y ^ 2
  gradeQ_embed [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      (B : DigitBand (ι ⊕ κ)) (x : A (Labels B)) :
    (embed t x).gradeQ = embed t (Arena.gradeQ B.divide.toEquiv x)
  gradeQ_lives [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      {x : AmbientSpace A t (ι ⊕ κ)} (h : x.Lives) : x.gradeQ.Lives
  gradeK_embed [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      (B : DigitBand (ι ⊕ κ)) (x : A (Labels B)) :
    (embed t x).gradeK = embed t (Arena.gradeK B.divide.toEquiv x)
  gradeK_lives [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      {x : AmbientSpace A t (ι ⊕ κ)} (h : x.Lives) : x.gradeK.Lives

export GradeBaseLaw (sq_grade gradeQ_embed gradeQ_lives gradeK_embed gradeK_lives)

class GradeBaseFacts : Prop where
  gradeBaseLaw : GradeBaseLaw

attribute [instance] GradeBaseFacts.gradeBaseLaw

end AmbientSpace
end OAI.NumberTheory.Transcendence.PeriodBounds
