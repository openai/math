module

public import OAI.Probability.Langlands.CovarianceProducts

/-!
# Triangular frames
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Cov

open scoped Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Lower block shear by `C`. -/
def lower (C : Matrix κ ι ℂ) : Frame (ι ⊕ κ) where
  val := Matrix.fromBlocks 1 0 C 1
  inv := Matrix.fromBlocks 1 0 (-C) 1
  val_inv := by simp [Matrix.fromBlocks_multiply]
  inv_val := by simp [Matrix.fromBlocks_multiply]

/-- Upper block shear by `C`. -/
def upper (C : Matrix ι κ ℂ) : Frame (ι ⊕ κ) where
  val := Matrix.fromBlocks 1 C 0 1
  inv := Matrix.fromBlocks 1 (-C) 0 1
  val_inv := by simp [Matrix.fromBlocks_multiply]
  inv_val := by simp [Matrix.fromBlocks_multiply]

local notation "mat" => Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ

@[simp] theorem coe_lower (C : Matrix κ ι ℂ) :
    (lower C : mat) = Matrix.fromBlocks 1 0 C 1 := rfl

@[simp] theorem coe_upper (C : Matrix ι κ ℂ) :
    (upper C : mat) = Matrix.fromBlocks 1 C 0 1 := rfl

@[simp] theorem inv_lower (C : Matrix κ ι ℂ) : (lower C)⁻¹ = lower (-C) := Units.ext rfl
@[simp] theorem inv_upper (C : Matrix ι κ ℂ) : (upper C)⁻¹ = upper (-C) := Units.ext rfl

@[simp] theorem lower_zero : lower (0 : Matrix κ ι ℂ) = 1 := Units.ext (by simp)
@[simp] theorem upper_zero : upper (0 : Matrix ι κ ℂ) = 1 := Units.ext (by simp)

theorem lower_mul_lower (C D : Matrix κ ι ℂ) : lower C * lower D = lower (C + D) :=
  Units.ext (by simp [Matrix.fromBlocks_multiply])

theorem upper_mul_upper (C D : Matrix ι κ ℂ) : upper C * upper D = upper (C + D) :=
  Units.ext (by simp [Matrix.fromBlocks_multiply, add_comm])

theorem lower_mul_prod (C : Matrix κ ι ℂ) (F : Frame ι) (G : Frame κ) :
    lower C * F.prod G =
    F.prod G * lower (((G⁻¹ : Frame κ) : Matrix κ κ ℂ) * C * (F : Matrix ι ι ℂ)) :=
  Units.ext (by simp [Matrix.fromBlocks_multiply, ← Matrix.mul_assoc])

theorem upper_mul_prod (C : Matrix ι κ ℂ) (F : Frame ι) (G : Frame κ) :
    upper C * F.prod G =
    F.prod G * upper (((F⁻¹ : Frame ι) : Matrix ι ι ℂ) * C * (G : Matrix κ κ ℂ)) :=
  Units.ext (by simp [Matrix.fromBlocks_multiply, ← Matrix.mul_assoc])

end OAI.Probability.Langlands.Cov
