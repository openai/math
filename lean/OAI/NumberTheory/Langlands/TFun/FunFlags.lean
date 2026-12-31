module

public import OAI.NumberTheory.Langlands.LMS.Flags
public import OAI.NumberTheory.Langlands.LMS.PullMore

/-!
# Generic flag system on tensor devices

Pullback of `LMS.flags`. `F.flags h` for a tensor functor `F` realizing
rows in a complete measured category.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.TFun

attribute [local instance] Measured.rows

universe u

variable {C D : Ac.{u}} [Tensor C] [Rows C]
variable [Abel D] [Tensor D] [Measured D] [TensorMeasured D]
variable (F : TFun C D) (h : ∀ A : Row C, len D (F.obj A.obj) = A.dim)

@[instance_reducible] def toMeasuredR : RowFun C D where
  toTFun := F
  grade := 1
  active A := A.dim_pos.trans_eq (h A).symm
  dim := h

variable [LengthComplete D]

/-- System of flags pulled back along a tensor functor. -/
abbrev flags : LMS C := (LMS.flags D).pull (F.toMeasuredR h)

variable {A B : Row C}

def toFlag (A : Row C) : F.flags h A ≃o Score2 (Sb (F.obj A.obj)) :=
  Weight.valOrderIso

theorem toFlag_zero (A : Row C) : F.toFlag h A 0 = 0 := rfl

theorem toFlag_shift (x : F.flags h A) (t : ℝ) :
    F.toFlag h A (shift x t) = (F.toFlag h A x).addConst t := rfl

theorem toFlag_act (e : A.Iso B) (x : F.flags h A) :
    (F.toFlag h B ((F.flags h).act e x)).toScore =
      (F.iso e.toIsoA).score (F.toFlag h A x).toScore := rfl

theorem toFlag_sum (s : A.Same B) (x : F.flags h A) (y : F.flags h B) :
    (F.toFlag h s.sum ((F.flags h).sum s x y)).toScore =
      (F.bipIso A.obj B.obj).symm.score
        ((F.toFlag h A x).toScore.prod (F.toFlag h B y).toScore) := rfl

theorem toFlag_mul (x : F.flags h A) (y : F.flags h B) :
    (F.toFlag h (A * B) ((F.flags h).mul x y)).toScore =
      (F.mul A.obj B.obj).score
        ((F.toFlag h A x).toScore.tensor (F.toFlag h B y).toScore) := rfl

theorem toFlag_interp (x y : F.flags h A) (t : ℝ) :
    F.toFlag h A (interp x y t) = interp (F.toFlag h A x) (F.toFlag h A y) t :=
  Weight.val_interp _ _ _

theorem toFlag_dilate (x : F.flags h A) (t : ℝ) :
    F.toFlag h A (dilate t x) = dilate t (F.toFlag h A x) :=
  Weight.val_dilate _ _

theorem mean_toFlag (x : F.flags h A) :
    (F.toFlag h A x).mean = A.dim * rk x := by
  rw [← h A]
  exact (LMS.Flags.dim_rk x).symm

theorem dist_toFlag_sq (x y : F.flags h A) :
    dist (F.toFlag h A x) (F.toFlag h A y) ^ 2 = A.dim * dist x y ^ 2 := by
  rw [← h A]
  exact (LMS.Flags.dim_dist_sq x y).symm

theorem continuous_toFlag (A : Row C) : Continuous (F.toFlag h A) :=
  Weight.uniformContinuous_val.continuous

theorem continuous_toFlag_symm (A : Row C) : Continuous (F.toFlag h A).symm :=
  Weight.uniformContinuous_mk.continuous

end OAI.NumberTheory.Langlands.TFun
