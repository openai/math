module

public import OAI.NumberTheory.Langlands.Tensor.Support.ResultsBasic

/-! Products of readings by inclusion-exclusion. -/

noncomputable section
public section

namespace OAI.NumberTheory.Langlands.Tensor.Support

open Finset MeasureTheory Filter
open scoped Classical Topology

variable {n : ℕ}

private def sign (b : Bool) : ℝ := if b then 1 else -1

private def weight (k : Fin n → Bool) : ℝ := ∏ i, sign (k i)

private def count (n : ℕ) : ℝ :=
  ∑ g : Fin n → Fin n, if Function.Surjective g then (1 : ℝ) else 0

private lemma count_pos (n : ℕ) : 0 < count n :=
  sum_pos' (fun _ _ => by split; all_goals norm_num)
    ⟨id, mem_univ _, by simp [Function.surjective_id]⟩

private lemma cancel (x : Fin n → ℝ) (g : Fin n → Fin n) :
    (∑ k : Fin n → Bool, weight k * ∏ j, if k (g j) then x (g j) else 0)
      = (if Function.Surjective g then (1 : ℝ) else 0) * ∏ i, x i := by
  let F (i : Fin n) (b : Bool) := sign b * ∏ j ∈ univ.filter (fun j => g j = i),
    if b then x i else 0
  have (k : Fin n → Bool) :
      weight k * (∏ j, if k (g j) then x (g j) else 0) = ∏ i, F i (k i) := by
    rw [← prod_fiberwise' univ g (fun i => if k i then x i else 0), weight, ← prod_mul_distrib]
  simp_rw [this]
  rw [← Fintype.prod_sum F]
  split
  · rename_i h
    have inj := (Finite.surjective_iff_bijective.mp h).injective
    rw [one_mul]
    apply prod_congr rfl
    intro i _
    obtain ⟨j, rfl⟩ := h i
    have e : univ.filter (fun k => g k = g j) = {j} := by ext; simp [inj.eq_iff]
    rw [Fintype.sum_bool]
    simp [F, e, sign]
  · rename_i h
    simp only [Function.Surjective, not_forall, not_exists] at h
    obtain ⟨i, hi⟩ := h
    have e : univ.filter (fun k => g k = i) = ∅ := by ext; simp [hi]
    rw [zero_mul]
    apply prod_eq_zero (mem_univ i)
    rw [Fintype.sum_bool]
    simp [F, e, sign]

private lemma polarization (x : Fin n → ℝ) :
    (∑ k : Fin n → Bool, weight k * (∑ i, if k i then x i else 0)^n)
      = count n * ∏ i, x i := by
  have (k : Fin n → Bool) :
      (∑ i, if k i then x i else 0)^n =
        ∑ g : Fin n → Fin n, ∏ j, if k (g j) then x (g j) else 0 := by
    simpa using Fintype.prod_sum (fun (_ : Fin n) i => if k i then x i else 0)
  simp_rw [this, mul_sum]
  rw [sum_comm]
  simp_rw [cancel]
  exact (sum_mul ..).symm

variable {ι : Type*} (T : Tests ι) (L : Fin n → ι)

/-- Moment polarization. -/
lemma reading_prod :
    ∃ w : (Fin n → Bool) → ℝ, ∀ s, (∏ i, reading T s (L i)) =
      ∑ k : Fin n → Bool, w k * raw T L k (· ^ n) s := by
  refine ⟨fun k => (count n)⁻¹ * weight k, fun s => ?_⟩
  have c : Continuous (fun x : ℝ => x ^ n) := by fun_prop
  simp only [mul_assoc, ← mul_sum, raw_eq T L _ c]
  rw [eq_inv_mul_iff_mul_eq₀ (count_pos n).ne']
  have pol (x : T.Draw L) :
      (∑ k : Fin n → Bool, weight k * (tally T L k x)^n)
        = count n * ∏ i, (x i : ℝ) := polarization _
  have prod :
      (∫ x : T.Draw L, ∏ i, (x i : ℝ) ∂draws T L s) = ∏ i, reading T s (L i) :=
    integral_fin_nat_prod_eq_prod (fun i (x : T.Val (L i)) => (x : ℝ))
  rw [← prod, ← integral_const_mul]
  simp_rw [← pol]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
  · intro k _
    exact compact_integrable (continuous_const.mul ((continuous_tally ..).pow n))

end OAI.NumberTheory.Langlands.Tensor.Support
