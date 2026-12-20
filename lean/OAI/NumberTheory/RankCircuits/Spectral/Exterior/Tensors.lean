module

public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Algebra.Module.BigOperators

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Spectral.Exterior

open Matrix

variable {ι A : Type*} [AddCommGroup A]

/-- Integer vector times point. -/
def tens (v : ι → ℤ) (t : A) : ι → A :=
  fun i => v i • t

theorem tens_apply (v : ι → ℤ) (t : A) (i) : tens v t i = v i • t := rfl

variable (v w : ι → ℤ) (t u : A)

@[simp] theorem tens_zero_left : tens (0 : ι → ℤ) t = 0 := funext fun _ => zero_smul _ _
@[simp] theorem tens_zero_right : tens v (0 : A) = 0 := funext fun _ => smul_zero _

theorem tens_add_left : tens (v+w) t = tens v t + tens w t := funext fun _ => add_smul ..
theorem tens_add_right : tens v (t+u) = tens v t + tens v u := funext fun _ => smul_add ..

theorem tens_sub_left : tens (v-w) t = tens v t - tens w t := funext fun _ => sub_smul ..
theorem tens_sub_right : tens v (t-u) = tens v t - tens v u := funext fun _ => smul_sub ..

theorem tens_smul (a : ℤ) : tens (a • v) t = tens v (a • t) := by
  funext; rw [tens_apply, tens_apply, Pi.smul_apply, smul_eq_mul, mul_comm, mul_smul]

variable [Fintype ι]

/-- Integer contraction. -/
def pair (v : ι → ℤ) (x : ι → A) : A :=
  ∑ i, v i • x i

variable (x y : ι → A)

@[simp] theorem pair_zero_left : pair 0 x = 0 := by simp [pair]
@[simp] theorem pair_zero_right : pair v (0 : ι → A) = 0 := by simp [pair]

theorem pair_add_left : pair (v+w) x = pair v x + pair w x := by
  simp [pair, add_smul, Finset.sum_add_distrib]

theorem pair_add_right : pair v (x+y) = pair v x + pair v y := by
  simp [pair, smul_add, Finset.sum_add_distrib]

theorem pair_sub_left : pair (v-w) x = pair v x - pair w x := by
  simp [pair, sub_smul, Finset.sum_sub_distrib]

theorem pair_sub_right : pair v (x-y) = pair v x - pair v y := by
  simp [pair, smul_sub, Finset.sum_sub_distrib]

theorem pair_smul_left (a : ℤ) : pair (a • v) x = a • pair v x := by
  simp [pair, mul_smul, Finset.smul_sum]

theorem pair_smul_right (a : ℤ) : pair v (a • x) = a • pair v x := by
  simp [pair, Finset.smul_sum, smul_comm _ a]

theorem pair_tens : pair v (tens w t) = (v ⬝ᵥ w) • t := by
  simp [pair, dotProduct, tens, ← mul_smul, Finset.sum_smul]

theorem map_pair {B : Type*} [AddCommGroup B] (f : A →+ B) :
    f (pair v x) = pair v (f ∘ x) := by simp [pair]

variable (D : Matrix ι ι ℤ)

theorem swap (h : D.IsSymm) : (D *ᵥ v) ⬝ᵥ w = (D *ᵥ w) ⬝ᵥ v := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, h.eq]

theorem outer : vecMulVec v v *ᵥ w = (v ⬝ᵥ w) • v := by
  rw [vecMulVec_mulVec]
  funext i
  exact mul_comm _ _

end OAI.NumberTheory.RankCircuits.Spectral.Exterior
