module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Word
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Common-band action on labels
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
variable [Digit] {ι κ : Type}

namespace Region
variable [Fintype ι]

/-- Integer matrices on labels on a common band. -/
def op (J : Region) (g : Matrix κ ι ℤ) : Labels (J.all ι) →+ Labels (J.all κ) where
  toFun := (g.map (Int.cast : ℤ → Word J)).mulVec
  map_zero' := Matrix.mulVec_zero _
  map_add' := Matrix.mulVec_add (g.map (Int.cast : ℤ → Word J))

lemma op_eq (J : Region) (g : Matrix κ ι ℤ) (x : Labels (J.all ι)) :
    J.op g x = (g.map (Int.castRingHom (Word J))).mulVec x := rfl

lemma op_mul [Fintype κ] {ν : Type} (J : Region)
    (g : Matrix ν κ ℤ) (h : Matrix κ ι ℤ) (x : Labels (J.all ι)) :
    J.op (g * h) x = J.op g (J.op h x) := by
  simp only [op_eq, Matrix.map_mul]
  exact (Matrix.mulVec_mulVec (α := Word J) x _ _).symm

variable [DecidableEq ι]

lemma op_one (J : Region) (x : Labels (J.all ι)) :
    J.op 1 x = x := by
  rw [op_eq, Matrix.map_one _ (map_zero _) (map_one _)]
  exact Matrix.one_mulVec (α := Word J) x

def aut (J : Region) {g : Matrix ι ι ℤ} (hg : IsUnit g.det) :
    Labels (J.all ι) ≃+ Labels (J.all ι) where
  toFun := J.op g
  invFun := J.op g⁻¹
  left_inv x := by rw [← op_mul, Matrix.nonsing_inv_mul _ hg, op_one]
  right_inv x := by rw [← op_mul, Matrix.mul_nonsing_inv _ hg, op_one]
  map_add' := map_add _

end Region

end OAI.NumberTheory.Transcendence.PeriodBounds
