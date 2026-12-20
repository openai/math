module

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Module

/-!
# Recurrence for translating sections

Algebraic calculation abstracted so it can be used both for line bundles and
for metrics.

The ratio
`H(x)^(m+1) H(y)^(m(m+1)) / (H(x+y)^m H(x − m y))` obeys the simple
recursion below.  In the application this gives an explicit trivializing section
using only the parallelogram isomorphism.
-/

@[expose] public section

namespace SAV.ShiftAlgebra

variable {G : Type*} [CommGroup G]

def ratio (m : ℕ) (x y t u : G) : G :=
  x^(m+1) * y^(m*(m+1)) / (t^m * u)

@[simp] lemma ratio_zero (x y t : G) : ratio 0 x y t x = 1 := by simp [ratio]

lemma ratio_one (x y t u : G) : ratio 1 x y t u = x^2 * y^2 / (t*u) := by
  simp [ratio]

lemma ratio_step (m : ℕ) (x y t u v w : G) :
    ratio (m+2) x y t w =
    ratio (m+1) x y t v ^ 2 / ratio m x y t u * (v^2 * y^2 / (u*w)) := by
  apply Additive.ofMul.injective
  simp only [ratio, ofMul_div, ofMul_mul, ofMul_pow]
  module


lemma ratio_swap (m : ℕ) (x y t u v : G) :
    ratio m x y t u / ratio m y x t v = (v / u) * ((y^(m^2)*x)/(x^(m^2)*y)) := by
  apply Additive.ofMul.injective
  simp only [ratio, ofMul_div, ofMul_mul, ofMul_pow]
  module

lemma mixed {ι : Type*} [Fintype ι] (m : ℕ) (d : ι → ℕ)
    (hd : m^2 = 2 + ∑ i, (d i)^2)
    (x y t u v a : G) (b : ι → G) :
    ratio m x y t u / ratio m y x t v / (y^(m^2) / a) *
      (∏ i, x^((d i)^2) / b i) = (v*a)/(y*(x*(u*∏ i, b i))) := by
  rw [ratio_swap, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hd]
  apply Additive.ofMul.injective
  simp only [ofMul_div, ofMul_mul, ofMul_pow]
  module

end SAV.ShiftAlgebra
