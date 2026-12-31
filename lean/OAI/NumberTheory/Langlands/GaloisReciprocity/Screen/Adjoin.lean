module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Flag
public import OAI.NumberTheory.Langlands.ScoreSpace

/-!
# Adjoining a fresh factor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

variable {A B : Alphabet}

/-- External sum (tensor extension). -/
def Screen.adjoin {S : Static} (X : Screen S) (F : X.Flag A) (D : S.Flag B) :
    X.Flag (A.prod B) :=
  X.run (.left A B) F + X.run (.right A B) (X.play D)

end OAI.NumberTheory.Langlands.GaloisReciprocity
