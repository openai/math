module

public import OAI.NumberTheory.Langlands.GM.Lie
public import OAI.NumberTheory.Langlands.GM.Shape.Word

/-!
# Exponentiating words; preserving diagonal infinitesimals.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM

open Matrix
open scoped Kronecker
variable {ι J J' : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  [Fintype J'] [DecidableEq J']
local notation "A" => Matrix ι ι ℂ
local notation "B" => Matrix J J ℂ

open NormedSpace
open scoped Matrix.Norms.Operator

private theorem exp_through {E : Type} [NormedRing E] [NormedAlgebra ℚ E] [CompleteSpace E] [NormedAlgebra ℂ E]
    [FiniteDimensional ℂ E] (f : E → B) (x : E)
    (ha : ∀ y z, f (y + z) = f y + f z) (hs : ∀ (c : ℂ) y, f (c • y) = c • f y)
    (ho : f 1 = 1) (hm : ∀ y z, f (y * z) = f y * f z) :
    exp (f x) = f (exp x) := by
  let l : E →ₗ[ℂ] B := { toFun := f, map_add' := ha, map_smul' := hs }
  let r : E →+* B :=
    { toFun := f
      map_add' := ha
      map_zero' := map_zero l
      map_one' := ho
      map_mul' := hm }
  exact (map_exp r l.continuous_of_finiteDimensional x).symm

theorem exp_fromBlocks (X : A) (Y : B) :
    exp (fromBlocks X 0 0 Y) = fromBlocks (exp X) 0 0 (exp Y) := by
  have h := exp_through (fun p : A × B => fromBlocks p.1 0 0 p.2) (X, Y)
  rw [Prod.fst_exp, Prod.snd_exp] at h
  apply h <;> simp [fromBlocks_add, fromBlocks_smul, fromBlocks_one, fromBlocks_multiply]


theorem exp_kronecker (X : A) (Y : B) :
    exp (X ⊗ₖ (1 : B) + (1 : A) ⊗ₖ Y) = exp X ⊗ₖ exp Y := by
  have h₁ : exp (X ⊗ₖ (1 : B)) = exp X ⊗ₖ 1 := by
    refine exp_through (fun x => x ⊗ₖ 1) X (add_kronecker · · _) (smul_kronecker · · _)
      (one_kronecker_one ..) ?_
    intro a b
    rw [← mul_kronecker_mul, mul_one]
  have h₂ : exp ((1 : A) ⊗ₖ Y) = 1 ⊗ₖ exp Y := by
    refine exp_through (fun y => 1 ⊗ₖ y) Y (kronecker_add _ · ·) (fun _ _ => kronecker_smul ..)
      (one_kronecker_one ..) ?_
    intro a b
    rw [← mul_kronecker_mul, mul_one]
  rw [Matrix.exp_add_of_commute, h₁, h₂, ← mul_kronecker_mul, mul_one, one_mul]
  show _ * _ = _
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, one_mul, mul_one, one_mul]

namespace Shape

theorem act_uexp (s : Shape ι J) (X : A) : s.act (uexp X) = exp (s.da X) := by
  induction s generalizing X
  case dual _ ih =>
    rw [act, da, ← uexp_neg, ih, da_neg, ← exp_transpose, transpose_neg]
  all_goals simp only [act, da, *, exp_fromBlocks, exp_kronecker, exp_zero, val_uexp]

theorem da_isDiag (s : Shape ι J) {X : A} (hX : X.IsDiag) : (s.da X).IsDiag := by
  induction s
  case trivial => simp [da]
  case taut => simpa only [da]
  case dual _ ih =>
    rw [da]
    intro i j h
    simp [ih (Ne.symm h)]
  case plus _ _ ih jh =>
    rw [da]
    intro i j h
    cases i <;> cases j
    · exact ih (ne_of_apply_ne _ h)
    · rfl
    · rfl
    · exact jh (ne_of_apply_ne _ h)
  case tens _ _ ih jh =>
    rw [da]
    rintro ⟨i,k⟩ ⟨j,l⟩ h
    rw [Matrix.add_apply, kronecker_apply, kronecker_apply]
    by_cases e : i = j
    · have d : k ≠ l := fun e' => h (Prod.ext e e')
      rw [jh d, one_apply_ne d, mul_zero, mul_zero, add_zero]
    rw [ih e, one_apply_ne e, zero_mul, zero_mul, add_zero]
