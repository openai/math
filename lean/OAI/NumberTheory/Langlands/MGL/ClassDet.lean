module

public import OAI.NumberTheory.Langlands.MGL.AdelicBasic
public import OAI.NumberTheory.Langlands.MGL.DetC

/-!
# Adelic determinant as an idele class
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.MGL

variable (n : ℕ) (F : Type) [Field F] [NumberField F]

/-- Idele class of determinant. -/
def classDet : MGL n (Adele F) →ₜ* IdeleClass F :=
  (IdeleClass.mk F).comp detC

variable {n F}

lemma classDet_apply (g : MGL n (Adele F)) :
    classDet n F g = IdeleClass.mk F (det g) := rfl

lemma classDet_rat (γ : MGL n F) :
    classDet n F (rat γ) = 1 := by
  have : det (rat γ) = Idele.principal F (det γ) :=
    Matrix.GeneralLinearGroup.map_det ..
  rw [classDet_apply, this, IdeleClass.mk_principal]

end OAI.NumberTheory.Langlands.MGL
