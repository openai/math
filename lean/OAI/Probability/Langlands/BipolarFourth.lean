module

public import OAI.Probability.Langlands.Bipolar
import Mathlib.Tactic.Ring
public import Mathlib.Data.Matrix.Mul

/-!
# Fourth moments on a sign cube
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.Probability.Langlands

open scoped BigOperators

variable {A : Type*} [Fintype A] [DecidableEq A]

theorem expect_bipolar_four (i j k l : A) :
    (𝔼 b : A → Bool, bipolar (b i)*bipolar (b j)*bipolar (b k)*bipolar (b l)) =
      (if i = j then (if k = l then (1:ℝ) else 0) else 0) +
      (if i = k then (if j = l then 1 else 0) else 0) +
      (if i = l then (if j = k then 1 else 0) else 0) -
      (if i = j then (if i = k then (if i = l then 2 else 0) else 0) else 0) := by
  by_cases hij : i = j
  · subst j
    simp_rw [← sq, bipolar_sq, one_mul, expect_bipolar_mul]
    split_ifs <;> ring
  by_cases hik : i = k
  · subst k
    simp_rw [fun b : A → Bool => mul_right_comm (bipolar (b i)) (bipolar (b j)) (bipolar (b i)), ← sq,
      bipolar_sq, one_mul, expect_bipolar_mul]
    simp [hij, Ne.symm hij]
  by_cases hil : i = l
  · subst l
    simp_rw [fun b : A → Bool => mul_right_comm (bipolar (b i)*bipolar (b j)) (bipolar (b k)) (bipolar (b i)),
      fun b : A → Bool => mul_right_comm (bipolar (b i)) (bipolar (b j)) (bipolar (b i)), ← sq,
      bipolar_sq, one_mul, expect_bipolar_mul]
    simp [hij, hik]
  simp [hij,hik,hil]
  let e : Equiv.Perm Bool := ⟨Bool.not,Bool.not,by rintro (_|_) <;> rfl, by rintro (_|_) <;> rfl⟩
  apply expect_neg_zero _ (Equiv.piCongrRight (fun u => if i = u then e else Equiv.refl _))
  intro b
  simp [e,hij,hik,hil]

variable {I : Type*} [Fintype I] {e : I → A}

theorem expect_bipolar_sums_four (he : Function.Injective e) (u v x y : I → ℝ) :
    (𝔼 b : A → Bool,
     (∑ i, bipolar (b (e i)) * u i) *
     (∑ j, bipolar (b (e j)) * v j) *
     (∑ k, bipolar (b (e k)) * x k) *
     (∑ l, bipolar (b (e l)) * y l)) =
     (u ⬝ᵥ v)*(x ⬝ᵥ y) + (u ⬝ᵥ x)*(v ⬝ᵥ y) + (u ⬝ᵥ y)*(v ⬝ᵥ x) -
       2 * ∑ i, u i * v i * x i * y i := by
  classical
  have h (i j k l : I) (b : A → Bool) :
      bipolar (b (e i)) * u i *
        (bipolar (b (e j)) * v j) *
        (bipolar (b (e k)) * x k) *
        (bipolar (b (e l)) * y l) =
      bipolar (b (e i)) * bipolar (b (e j)) * bipolar (b (e k)) * bipolar (b (e l)) *
        (u i * v j * x k * y l) := by ring
  have mul (a b : I → ℝ) : (∑ i, a i) * ∑ j, b j = ∑ i, ∑ j, a i * b j := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
  simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  simp only [ Finset.expect_sum_comm, h]
  simp_rw [← Finset.expect_mul, expect_bipolar_four, he.eq_iff]
  simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ite_mul, zero_mul,
    one_mul, Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_const_zero, dotProduct, mul]
  simp only [mul_comm, mul_left_comm, mul_assoc]

theorem bipolar_sum_four_le (he : Function.Injective e) (u : I → ℝ) :
    (𝔼 b : A → Bool, (∑ i, bipolar (b (e i)) * u i)^4) ≤
      3 * (∑ i, (u i)^2)^2 := by
  simp only [pow_succ, pow_zero, one_mul, expect_bipolar_sums_four he, dotProduct]
  refine (sub_le_self _ ?_).trans_eq ?_
  · refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => ?_)
    rw [show u i * u i * u i * u i = (u i * u i)^2 by ring]
    exact sq_nonneg _
  · ring

end OAI.Probability.Langlands
