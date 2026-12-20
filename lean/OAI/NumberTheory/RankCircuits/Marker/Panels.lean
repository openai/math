module
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Data.Matrix.Block

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous

open Matrix

variable {R I K : Type*} [Ring R] [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]

/-- Integral changes transforming the marker block and fixing bits. -/
structure Payload (I K : Type*) [Fintype I] [DecidableEq I] where
  bend : GL I ℤ
  delta : Matrix I K ℤ

-- Units for general panel matrices: [[a b],[0 c]].
section
variable (a : GL I R) (b : Matrix I K R) (c : GL K R)

def panels : GL (I ⊕ K) R where
  val := fromBlocks a.val b 0 c.val
  inv := fromBlocks (a⁻¹).val (-((a⁻¹).val * b * (c⁻¹).val)) 0 (c⁻¹).val
  val_inv := by
    simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_neg,
      add_zero, zero_add, neg_zero, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul,
      neg_add_cancel, fromBlocks_one]
  inv_val := by
    simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.neg_mul,
      add_zero, zero_add, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one, add_neg_cancel,
      fromBlocks_one]

theorem panels_val :
    (panels a b c).val = fromBlocks a.val b 0 c.val := rfl

theorem panels_mul (a' : GL I R) (b' : Matrix I K R) (c' : GL K R) :
    panels a b c * panels a' b' c' =
      panels (a * a') (a.val * b' + b * c'.val) (c * c') := by
  apply Units.ext
  simp [panels_val,fromBlocks_multiply]

theorem panels_inv :
    (panels a b c)⁻¹ = panels a⁻¹ (-((a⁻¹).val * b * (c⁻¹).val)) c⁻¹ := Units.ext rfl

@[simp] theorem panels_one : (panels 1 0 1 : GL (I ⊕ K) R) = 1 :=
  Units.ext fromBlocks_one

end

namespace Payload

variable (s t : Payload I K)

/-- Matrix on whole column block. -/
def mat : GL (I ⊕ K) ℤ := panels s.bend s.delta 1

omit [Fintype K] [DecidableEq K] in
theorem ext {s t : Payload I K} (ha : s.bend = t.bend) (hd : s.delta = t.delta) :
    s = t := by cases s; cases t; congr

instance : One (Payload I K) := ⟨⟨1,0⟩⟩
instance : Mul (Payload I K) :=
  ⟨fun s t => ⟨s.bend * t.bend, s.bend.val * t.delta + s.delta⟩⟩
instance : Inv (Payload I K) :=
  ⟨fun s => ⟨s.bend⁻¹, -((s.bend⁻¹).val * s.delta)⟩⟩

theorem mat_val : s.mat.val = fromBlocks s.bend.val s.delta 0 1 := rfl

@[simp] theorem mat_one : (1 : Payload I K).mat = 1 := panels_one

theorem mat_mul : (s * t).mat = s.mat * t.mat := by
  simp [mat, panels_mul]
  rfl

@[simp] theorem mat_inv : (s⁻¹).mat = s.mat⁻¹ := by
  rw [mat, mat, panels_inv, inv_one, Units.val_one, Matrix.mul_one]
  rfl

theorem mat_injective : Function.Injective (mat (I := I) (K := K)) := by
  intro s t h
  have H (x y : I ⊕ K) : s.mat.val x y = t.mat.val x y := by rw [h]
  exact ext (Units.ext (Matrix.ext fun i j => H (.inl i) (.inl j)))
    (Matrix.ext fun i k => H (.inl i) (.inr k))

instance : Group (Payload I K) where
  mul_assoc _ _ _ := mat_injective (by simp only [mat_mul,mul_assoc])
  mul_one _ := mat_injective (by simp [mat_mul])
  one_mul _ := mat_injective (by simp [mat_mul])
  inv_mul_cancel _ := mat_injective (by simp [mat_mul])

end Payload

end OAI.NumberTheory.RankCircuits.Igneous
