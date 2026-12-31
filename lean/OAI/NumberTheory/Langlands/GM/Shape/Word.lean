module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Mixed tensor sum words (matrix formulas).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM

/-- A word for a representation of `GL(ι)` on column vectors indexed by `J`.
We index intrinsically to make it easy to work with specific constructors. -/
inductive Shape (ι : Type) [Fintype ι] [DecidableEq ι] :
    (J : Type) → [Fintype J] → [DecidableEq J] → Type 1
  | trivial : Shape ι Unit
  | taut : Shape ι ι
  | dual {J} [Fintype J] [DecidableEq J] : Shape ι J → Shape ι J
  | tens {J K} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] :
      Shape ι J → Shape ι K → Shape ι (J × K)
  | plus {J K} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] :
      Shape ι J → Shape ι K → Shape ι (J ⊕ K)

namespace Shape

open Matrix
open scoped Kronecker
variable {ι J J' : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  [Fintype J'] [DecidableEq J']
local notation "A" => Matrix ι ι ℂ
local notation "B" => Matrix J J ℂ

def act {J : Type} [Fintype J] [DecidableEq J] : Shape ι J → Aˣ → Matrix J J ℂ
  | .trivial, _ => 1
  | .taut, g => g.val
  | @Shape.dual _ _ _ _ _ _ s, g => (act s g⁻¹)ᵀ
  | @Shape.tens _ _ _ _ _ _ _ _ _ s t, g => act s g ⊗ₖ act t g
  | @Shape.plus _ _ _ _ _ _ _ _ _ s t, g => fromBlocks (act s g) 0 0 (act t g)


def da {J : Type} [Fintype J] [DecidableEq J] : Shape ι J → A → Matrix J J ℂ
  | .trivial, _ => 0
  | .taut, X => X
  | @Shape.dual _ _ _ _ _ _ s, X => -(da s X)ᵀ
  | @Shape.tens _ _ _ _ _ _ _ _ _ s t, X => da s X ⊗ₖ 1 + 1 ⊗ₖ da t X
  | @Shape.plus _ _ _ _ _ _ _ _ _ s t, X => fromBlocks (da s X) 0 0 (da t X)

variable (s : Shape ι J)

@[simp] theorem act_one : s.act 1 = 1 := by
  induction s <;> simp [act, *, fromBlocks_one]

theorem act_mul (g h : Aˣ) : s.act (g * h) = s.act g * s.act h := by
  induction s generalizing g h <;> simp [act, *, mul_kronecker_mul, fromBlocks_multiply]

theorem da_add (X Y : A) : s.da (X + Y) = s.da X + s.da Y := by
  induction s <;> simp only [da, *, transpose_add, add_kronecker, kronecker_add,
    fromBlocks_add, add_zero] <;> abel

theorem da_smul (z : ℂ) (X : A) : s.da (z • X) = z • s.da X := by
  induction s <;> simp only [da, *, transpose_smul, smul_kronecker, kronecker_smul,
    fromBlocks_smul, smul_zero, smul_neg, smul_add]

def daLinear : A →ₗ[ℂ] B where
  toFun := s.da
  map_add' := s.da_add
  map_smul' := s.da_smul

@[simp] lemma daLinear_apply (X : A) : s.daLinear X = s.da X := rfl
@[simp] lemma da_zero : s.da 0 = 0 := map_zero s.daLinear
lemma da_neg (X : A) : s.da (-X) = - s.da X := map_neg s.daLinear _
lemma da_sub (X Y : A) : s.da (X - Y) = s.da X - s.da Y := map_sub s.daLinear _ _

@[simp] lemma act_inv_mul (g : Aˣ) : s.act g⁻¹ * s.act g = 1 := by
  rw [← act_mul, inv_mul_cancel, act_one]
@[simp] lemma act_mul_inv (g : Aˣ) : s.act g * s.act g⁻¹ = 1 := by
  rw [← act_mul, mul_inv_cancel, act_one]

theorem act_star (g : Aˣ) : s.act (star g) = (s.act g)ᴴ := by
  induction s generalizing g <;> simp [act, ← star_inv, *, conjTranspose_kronecker,
    fromBlocks_conjTranspose, conjTranspose_transpose] <;> rfl

theorem da_star (X : A) : s.da Xᴴ = (s.da X)ᴴ := by
  induction s <;> simp [da, *, conjTranspose_kronecker, fromBlocks_conjTranspose,
    conjTranspose_transpose]
  rfl

theorem da_conj (g : Aˣ) (X : A) :
    s.da (g.val * X * g⁻¹.val) = s.act g * s.da X * s.act g⁻¹ := by
  induction s <;> simp only [da, act, *] <;> simp [fromBlocks_multiply, mul_add, add_mul,
    ← mul_kronecker_mul, mul_assoc]

theorem da_bracket (X Y : A) :
    s.da (X * Y - Y * X) = s.da X * s.da Y - s.da Y * s.da X := by
  induction s
  case trivial => simp [da]
  case taut => simp [da]
  case dual _ ih => rw [da, da, da, ih]; simp
  case tens _ _ ih jh =>
    rw [da, da, da, ih, jh]
    simp only [mul_add, add_mul, ← mul_kronecker_mul, mul_one, one_mul]
    ext ⟨i,k⟩ ⟨j,l⟩
    simp only [Matrix.add_apply, Matrix.sub_apply, kronecker_apply, sub_mul, mul_sub]
    abel
  case plus _ _ ih jh =>
    rw [da, da, da, ih, jh]
    simp only [fromBlocks_multiply, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add,
      neg_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
