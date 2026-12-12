module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Data.Matrix.Block

/-!
# Block diagonals with uniform index type

GL operation: cf. dependent-index version `OAI.NumberTheory.Transcendence.Groups.glBlock`.
-/

@[expose] public section

namespace Matrix

variable {m n I R S : Type*} [DecidableEq I] [Fintype I] [Semiring R]

lemma mulVec_blockDiagonal [Fintype n] (A : I → Matrix m n R) (x : n × I → R)
    (a : m) (i : I) :
    (blockDiagonal A *ᵥ x) (a, i) = (A i *ᵥ fun b => x (b, i)) a := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply]

lemma vecMul_blockDiagonal [Fintype m] (x : m × I → R) (A : I → Matrix m n R)
    (b : n) (i : I) :
    (x ᵥ* blockDiagonal A) (b, i) = ((fun a => x (a, i)) ᵥ* A i) b := by
  simp [vecMul, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply]

variable [DecidableEq m] [Fintype m]

/-- Finite direct sum of invertible matrices with uniform index type. -/
def glBlockDiagonal : (I → GL m R) →* GL (m × I) R :=
  MonoidHom.toHomUnits
    { toFun := fun x => blockDiagonal fun i => (x i).val
      map_one' := blockDiagonal_one
      map_mul' := fun _ _ => blockDiagonal_mul _ _ }

@[simp] lemma glBlockDiagonal_val (x : I → GL m R) :
    (glBlockDiagonal x).val = blockDiagonal fun i => (x i).val := rfl

@[simp] lemma glBlockDiagonal_inv_val (x : I → GL m R) :
    (glBlockDiagonal x)⁻¹.val = blockDiagonal fun i => (x i)⁻¹.val := rfl

lemma glBlockDiagonal_injective :
    Function.Injective (glBlockDiagonal (I := I) (m := m) (R := R)) := by
  intro x y h
  rw [Units.ext_iff, glBlockDiagonal_val, glBlockDiagonal_val, blockDiagonal_inj] at h
  exact funext fun i => Units.ext (congrFun h i)

lemma map_glBlockDiagonal {R : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : I → GL m R) :
    GeneralLinearGroup.map f (glBlockDiagonal x) =
      glBlockDiagonal (fun i => GeneralLinearGroup.map f (x i)) :=
  Units.ext (blockDiagonal_map (fun i => (x i).val) f (map_zero f))

end Matrix
