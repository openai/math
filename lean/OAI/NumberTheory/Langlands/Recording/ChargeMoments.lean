module

public import OAI.NumberTheory.Langlands.Recording.Permutations

/-!
# Second moments of separating charges
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace Recording

open Probability.Langlands

open Equiv
open scoped BigOperators

variable {I S : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
  (p : S → Perm I)

theorem edgeCharge_sq (s : S) :
    (𝔼 b : I × I → Bool, (edgeCharge p (fun i j => bipolar (b (i,j))) s)^2) = 1 := by
  have hi : Function.Injective (fun i => (i, p s i)) :=
    fun _ _ h => congrArg Prod.fst h
  have hm := bipolar_sum_sq hi (fun _ => 1)
  simp at hm
  simp_rw [edgeCharge, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [← Finset.expect_div, hm, div_self]
  have h : 0 < Fintype.card I := Fintype.card_pos
  positivity

theorem dotCharge_sq {n : ℕ} (hn : 0 < n) (y : I × Fin n → Bool) (s : S) :
    (𝔼 x, (dotCharge p x y s)^2) = 1 := by
  have hm := bipolar_sum_sq Function.injective_id
    (fun a : I × Fin n => bipolar (y (p s a.1, a.2)))
  simp [Fintype.sum_prod_type] at hm
  simp_rw [dotCharge, div_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  rw [← Finset.expect_div, hm, div_self]
  have h : 0 < Fintype.card I := Fintype.card_pos
  positivity

end OAI.NumberTheory.Langlands.Recording
