module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Comparisons (paper 6)

We work over one number field at a time, later passing up to larger fields.
A `Comparison` is an invertible complex matrix per infinite place. Matrices act
on the left, taking Betti-basis columns to de Rham-basis columns as in §fields.
A `Projection` is a common rational surjection (same on both sides).

For the Diophantine reduction we want any family of comparisons closed under
direct sums, tensor products and projections, and containing trivial comparisons.
See `CmpFamily`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods
open NumberField
open scoped Kronecker

variable (K : Type) [Field K]

/-- Comparison matrices, allowing dimension zero.
We express invertibility by surjectivity to avoid a DecidableEq parameter;
use `unit` and `ofUnit` to work with IsUnit. -/
structure Comparison (n : Type) [Fintype n] where
  mat : InfinitePlace K → Matrix n n ℂ
  surjective (v) : Function.Surjective (mat v).mulVec

variable {K} {n m l n' m' : Type}
  [Fintype n] [Fintype m] [Fintype l] [Fintype n'] [Fintype m']

namespace Comparison

@[ext] lemma ext (c d : Comparison K n) (h : ∀ v, c.mat v = d.mat v) : c = d := by
  cases c; cases d
  cases funext h
  rfl

lemma unit (c : Comparison K n) (v : InfinitePlace K) [DecidableEq n] : IsUnit (c.mat v) :=
  Matrix.mulVec_surjective_iff_isUnit.mp (c.surjective v)

def ofUnit [DecidableEq n] (M : InfinitePlace K → Matrix n n ℂ)
    (h : ∀ v, IsUnit (M v)) : Comparison K n where
  mat := M
  surjective v := Matrix.mulVec_surjective_iff_isUnit.mpr (h v)

@[simp] lemma mat_ofUnit [DecidableEq n] (M : InfinitePlace K → Matrix n n ℂ)
    (h) : (ofUnit M h).mat = M := rfl

open scoped Classical in
/-- Trivial comparison of any size. -/
instance : One (Comparison K n) := ⟨ofUnit (fun _ => 1) fun _ => isUnit_one⟩

@[simp] lemma mat_one [D : DecidableEq n] (v : InfinitePlace K) :
    (1 : Comparison K n).mat v = 1 := by
  rw [Subsingleton.elim D (Classical.typeDecidableEq n)]
  rfl

open scoped Classical

/-- Direct sum in block bases. -/
def sum (c : Comparison K n) (d : Comparison K m) : Comparison K (n ⊕ m) :=
  ofUnit (fun v => Matrix.fromBlocks (c.mat v) 0 0 (d.mat v)) fun v =>
    Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨c.unit v, d.unit v⟩

@[simp] lemma mat_sum (c : Comparison K n) (d : Comparison K m) (v) :
    (c.sum d).mat v = Matrix.fromBlocks (c.mat v) 0 0 (d.mat v) := rfl

@[simp] lemma sum_one_one :
    (1 : Comparison K n).sum (1 : Comparison K m) = 1 :=
  ext _ _ fun v => by simp

/-- Tensor product in tensor-product bases. -/
def prod (c : Comparison K n) (d : Comparison K m) : Comparison K (n × m) :=
  ofUnit (fun v => c.mat v ⊗ₖ d.mat v) fun v =>
    Matrix.IsUnit.kronecker (c.unit v) (d.unit v)

@[simp] lemma mat_prod (c : Comparison K n) (d : Comparison K m) (v) :
    (c.prod d).mat v = c.mat v ⊗ₖ d.mat v := rfl

@[simp] lemma prod_one_one :
    (1 : Comparison K n).prod (1 : Comparison K m) = 1 :=
  ext _ _ fun v => by simp

end Comparison

/-- A rational quotient map respecting comparison. In our applications we
can take the **same** projection matrix in every basis. -/
structure Projection (c : Comparison K n) (d : Comparison K m) where
  mat : Matrix m n ℚ
  surjective : Function.Surjective mat.mulVec
  intertwine (v) :
    mat.map (algebraMap ℚ ℂ) * c.mat v = d.mat v * mat.map (algebraMap ℚ ℂ)

namespace Projection
variable {c : Comparison K n} {d : Comparison K m} {e : Comparison K l}
  {c' : Comparison K n'} {d' : Comparison K m'}

lemma exists_rightInverse [DecidableEq m] (p : Projection c d) :
    ∃ B : Matrix n m ℚ, p.mat * B = 1 :=
  Matrix.mulVec_surjective_iff_exists_right_inverse.mp p.surjective

def refl [DecidableEq n] (c : Comparison K n) : Projection c c where
  mat := 1
  surjective := Matrix.mulVec_surjective_iff_isUnit.mpr isUnit_one
  intertwine _ := by rw [Matrix.map_one _ (map_zero _) (map_one _)]; simp

def trans (p : Projection c d) (q : Projection d e) : Projection c e where
  mat := q.mat * p.mat
  surjective := by
    intro y
    rcases q.surjective y with ⟨z, rfl⟩
    rcases p.surjective z with ⟨_, rfl⟩
    rw [Matrix.mulVec_mulVec]
    exact ⟨_, rfl⟩
  intertwine v := by
    rw [Matrix.map_mul, Matrix.mul_assoc, p.intertwine, ← Matrix.mul_assoc, q.intertwine,
      Matrix.mul_assoc]

open scoped Classical

def sum (p : Projection c d) (q : Projection c' d') :
    Projection (c.sum c') (d.sum d') where
  mat := Matrix.fromBlocks p.mat 0 0 q.mat
  surjective := by
    obtain ⟨a, ha⟩ := p.exists_rightInverse
    obtain ⟨b, hb⟩ := q.exists_rightInverse
    refine Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
      ⟨Matrix.fromBlocks a 0 0 b, ?_⟩
    simp [Matrix.fromBlocks_multiply, ha, hb]
  intertwine v := by
    simp only [Matrix.fromBlocks_map, Comparison.mat_sum, Matrix.map_zero _ (map_zero _),
      Matrix.fromBlocks_multiply, p.intertwine, q.intertwine, Matrix.mul_zero, Matrix.zero_mul]

def prod (p : Projection c d) (q : Projection c' d') :
    Projection (c.prod c') (d.prod d') where
  mat := p.mat ⊗ₖ q.mat
  surjective := by
    obtain ⟨a, ha⟩ := p.exists_rightInverse
    obtain ⟨b, hb⟩ := q.exists_rightInverse
    refine Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨a ⊗ₖ b, ?_⟩
    rw [← Matrix.mul_kronecker_mul, ha, hb, Matrix.one_kronecker_one]
  intertwine v := by
    have h : (p.mat ⊗ₖ q.mat).map (algebraMap ℚ ℂ) =
        p.mat.map (algebraMap ℚ ℂ) ⊗ₖ q.mat.map (algebraMap ℚ ℂ) := by
      ext i j
      exact map_mul (algebraMap ℚ ℂ) _ _
    simp only [h, Comparison.mat_prod, ← Matrix.mul_kronecker_mul, p.intertwine, q.intertwine]

lemma eq_one (p : Projection c d) (h : c = 1) : d = 1 := by
  subst c
  obtain ⟨B, hB⟩ := p.exists_rightInverse
  apply Comparison.ext
  intro v
  rw [Comparison.mat_one]
  have hB' : p.mat.map (algebraMap ℚ ℂ) * B.map (algebraMap ℚ ℂ) = 1 := by
    rw [← Matrix.map_mul, hB, Matrix.map_one _ (map_zero _) (map_one _)]
  calc d.mat v
      _ = d.mat v * (p.mat.map (algebraMap ℚ ℂ) * B.map (algebraMap ℚ ℂ)) := by rw [hB', mul_one]
      _ = 1 := by rw [← Matrix.mul_assoc, ← p.intertwine, Comparison.mat_one, Matrix.mul_one, hB']

end Projection

/-- Formal closure properties of the families used in the reductions. -/
structure CmpFamily (K : Type) [Field K] where
  mem : ∀ {n : Type} [Fintype n], Comparison K n → Prop
  one : ∀ {n : Type} [Fintype n], mem (1 : Comparison K n)
  sum : ∀ {n m : Type} [Fintype n] [Fintype m]
        {c : Comparison K n} {d : Comparison K m},
        mem c → mem d → mem (c.sum d)
  prod : ∀ {n m : Type} [Fintype n] [Fintype m]
        {c : Comparison K n} {d : Comparison K m},
        mem c → mem d → mem (c.prod d)
  quot : ∀ {n m : Type} [Fintype n] [Fintype m]
        {c : Comparison K n} {d : Comparison K m},
        Projection c d → mem c → mem d

namespace CmpFamily

variable (K) in
/-- Trivial comparisons form a family all by themselves. -/
def trivial : CmpFamily K where
  mem c := c = 1
  one := rfl
  sum := by rintro _ _ _ _ _ _ rfl rfl; exact Comparison.sum_one_one
  prod := by rintro _ _ _ _ _ _ rfl rfl; exact Comparison.prod_one_one
  quot p := p.eq_one

@[simp] lemma trivial_mem (c : Comparison K n) : (trivial K).mem c ↔ c = 1 := Iff.rfl

end CmpFamily
end OAI.NumberTheory.Transcendence.CurvePeriods
