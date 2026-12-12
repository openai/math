module

public import OAI.NumberTheory.Transcendence.Schanuel.Specialization.Frame
public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix

/-! # Kummer frames

The rank-two comparison frame is unitriangular. Its split weight action is
diagonal. Tensoring frames adds their filtration degrees.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Matrix Schanuel.Specialization
open scoped Kronecker

variable {I : Type}

section
variable {R : Type*} [CommRing R]

/-- Lower unitriangular matrix of a Kummer period. -/
def kummerShear (x : R) : GL (Fin 2) R where
  val := !![1, 0; x, 1]
  inv := !![1, 0; -x, 1]
  val_inv := by simp [Matrix.one_fin_two]
  inv_val := by simp [Matrix.one_fin_two]

/-- The rank-two Kummer frame has filtration degrees zero and one. -/
def kummerFrame (x : R) : Frame (Fin 2) R :=
  ⟨Fin.val, kummerShear x⟩

/-- Frame on a tensor product, with the degrees added. -/
def tensorFrame {J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (F : Frame I R) (G : Frame J R) : Frame (I × J) R :=
  ⟨fun s => F.degree s.1 + G.degree s.2, Groups.glTens (F.basis, G.basis)⟩

lemma tensorFrame_mat {J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (F : Frame I R) (G : Frame J R) :
    (tensorFrame F G).mat = F.mat ⊗ₖ G.mat := rfl

/-- Weight action in a split Kummer frame. -/
def kummerWeightMatrix (r : R) : Matrix (Fin 2) (Fin 2) R := !![1, 0; 0, r]

end

end OAI.NumberTheory.Transcendence.IteratedPeriods
