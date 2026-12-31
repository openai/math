module

public import OAI.NumberTheory.Langlands.Score.SbScore
public import OAI.NumberTheory.Langlands.ScoreTensorSpace

/-! # Tensor of square-integrable flags -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Score2
open scoped Ac

variable {C : Ac} [Abel C] [Tensor C] [Measured C] [TensorMeasured C] [LengthComplete C]
variable {X Y : C}

abbrev tensor (F : Score2 (Sb X)) (G : Score2 (Sb Y)) : Score2 (Sb (X ⊗ₒ Y)) :=
  (Sb.pair X Y).tensor2 F G

abbrev cyl (F : Score2 (Sb X)) (Y : C) : Score2 (Sb (X ⊗ₒ Y)) :=
  (Sb.pair X Y).leftHom.mapScore2 F

abbrev lcyl (X : C) (G : Score2 (Sb Y)) : Score2 (Sb (X ⊗ₒ Y)) :=
  (Sb.pair X Y).rightHom.mapScore2 G

theorem toScore_tensor (F : Score2 (Sb X)) (G : Score2 (Sb Y)) :
    (F.tensor G).toScore = F.toScore.tensor G.toScore := rfl

theorem tensor_def (F : Score2 (Sb X)) (G : Score2 (Sb Y)) :
    F.tensor G = F.cyl Y + G.lcyl X := rfl

end OAI.NumberTheory.Langlands.Score2

