module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# Rademacher moments for finite expectation
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.Probability.Langlands

open scoped BigOperators

/-- Rademacher sign of a bit. -/
def bipolar (b : Bool) : ℝ := if b then -1 else 1

@[simp] theorem bipolar_false : bipolar false = 1 := rfl
@[simp] theorem bipolar_true : bipolar true = -1 := rfl

@[simp] theorem abs_bipolar (b : Bool) : |bipolar b| = 1 := by cases b <;> simp
@[simp] theorem bipolar_sq (b : Bool) : (bipolar b)^2 = 1 := by cases b <;> simp
@[simp] theorem bipolar_not (b : Bool) : bipolar (!b) = -bipolar b := by cases b <;> simp

theorem expect_neg_zero {Ω : Type*} [Fintype Ω] (f : Ω → ℝ)
    (e : Ω ≃ Ω) (h : ∀ ω, f (e ω) = -f ω) :
    𝔼 ω, f ω = 0 := by
  have hn := Fintype.expect_equiv e (fun ω => -f ω) f (fun ω => (h ω).symm)
  rw [Finset.expect_neg_distrib] at hn
  exact neg_eq_self.mp hn

private def negBit : Bool ≃ Bool := ⟨Bool.not, Bool.not, fun b => by simp, fun b => by simp⟩

variable {A : Type*} [Fintype A] [DecidableEq A]

@[simp] theorem expect_bipolar (i : A) :
    𝔼 b : A → Bool, bipolar (b i) = 0 :=
  expect_neg_zero _ (Equiv.piCongrRight (fun _ => negBit)) (fun _ => bipolar_not _)

theorem expect_bipolar_mul (i j : A) :
    (𝔼 b : A → Bool, bipolar (b i) * bipolar (b j)) = if i = j then 1 else 0 := by
  split
  · subst j
    simp [← sq]
  · rename_i h
    refine expect_neg_zero _
      (Equiv.piCongrRight (fun k => if i = k then negBit else Equiv.refl _)) ?_
    intro b
    simp [h, negBit]

theorem expect_bipolar_sums_mul {I : Type*} [Fintype I] {e : I → A}
    (he : Function.Injective e) (x y : I → ℝ) :
    (𝔼 b : A → Bool, (∑ i, bipolar (b (e i)) * x i) * ∑ j, bipolar (b (e j)) * y j) =
      ∑ i, x i * y i := by
  classical
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.expect_sum_comm]
  have h (j : I) (b : A → Bool) :
      bipolar (b (e i)) * x i * (bipolar (b (e j)) * y j) =
        bipolar (b (e i)) * bipolar (b (e j)) * (x i * y j) := by ring
  simp_rw [h, ← Finset.expect_mul, expect_bipolar_mul]
  simp [he.eq_iff, ite_mul]

theorem bipolar_sum_sq {I : Type*} [Fintype I] {e : I → A}
    (he : Function.Injective e) (x : I → ℝ) :
    (𝔼 b : A → Bool, (∑ i, bipolar (b (e i)) * x i)^2) = ∑ i, (x i)^2 := by
  simp only [sq]
  exact expect_bipolar_sums_mul he _ _

end OAI.Probability.Langlands
