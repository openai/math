module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatchRecord.API

import OAI.NumberTheory.Langlands.Recording.CrossMoment

/-! # Signed count comparison when layers have equal lengths -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatchRecord

open Probability.Langlands

open Gap Recording
open scoped BigOperators

/-- Normalized signed count. -/
@[expose] def signedCount {J : Type} [Fintype J] (z : Both J) : ℝ :=
  (∑ i, bipolar (z.left i)) / √(Fintype.card J)

section
variable {J : Type} [Fintype J] [DecidableEq J] (p : Equiv.Perm J)

lemma expect_signedCount : 𝔼 l, signedCount (Both.ask p l) = 0 := by
  simp [signedCount, Both.ask, ← Finset.expect_div, Finset.expect_sum_comm]

lemma expect_squared_signedCount : (𝔼 l, signedCount (Both.ask p l)^2) ≤ 1 := by
  simp only [signedCount, Both.ask, div_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    ← Finset.expect_div]
  refine div_le_one_of_le₀ (le_of_eq ?_) (Nat.cast_nonneg _)
  simpa using bipolar_sum_sq Function.injective_id (fun _ : J => 1)

end

variable {I S K : Type} [Fintype I] [Fintype K]
  {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] {M : Match I S}
  {A : Room (I × K) C} {P : A.PairLayers Bool}

@[expose] def Halves (M : Match I S) (P : A.PairLayers Bool) : Prop :=
  ∀ s i k b, Record.fraction P (i,k) (M.p s i,k) b = 1 / 2

lemma Halves.sum_chance [DecidableEq I] [DecidableEq K] (h : Halves M P)
    (s : S) (f : (I × K → Bool) → ℝ) :
    ∑ l, Record.chance (rep M K) P s l * f l = 𝔼 l, f l := by
  have h' (j : I × K) (b) : Record.fraction P j (rep M K s j) b = 1 / 2 :=
    h s _ _ _
  simp [Record.chance, h', ← Finset.mul_sum, Fintype.expect_eq_sum_div_card, div_eq_inv_mul]

variable [Finite S] [TensorMeasured C] (X : S → C)

lemma Halves.weight_signedCount_sq (h : Halves M P) :
    ∑ z, weight M P X z * signedCount z ^ 2 ≤ 1 := by
  classical
  let := Fintype.ofFinite S
  rw [Record.integrate_record X (rep M K) P (labels M K) (fun z => signedCount z ^ 2)]
  refine le_trans (Finset.sum_le_sum fun s _ => ?_) (bipro.sum_share_le_one X)
  rw [h.sum_chance]
  exact mul_le_of_le_one_right (bipro.share_nonneg X s)
    (expect_squared_signedCount (rep M K s))

variable [LengthComplete C] {X}

lemma Halves.weight_signedCount_mul_conditioned (h : Halves M P)
    (F : Score (Sb (bipro X))) :
    ∑ z, weight M P X z * (signedCount z * conditioned M P F z) = 0 := by
  classical
  let := Fintype.ofFinite S
  have hh (z) : signedCount z * conditioned M P F z =
      ∑ a, bipro.share (out M P X z) a * (signedCount z * guide F a.1.1) := by
    rw [conditioned, finsum_eq_sum_of_fintype, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => mul_left_comm ..
  simp_rw [hh]
  rw [Record.integrate X (rep M K) P (labels M K)
    (fun z s _ => signedCount z * guide F s)]
  simp_rw [h.sum_chance, ← Finset.expect_mul, labels, Both.label, expect_signedCount]
  simp

lemma Close.signed_bound {F : Score (Sb (bipro X))} {ε : ℝ} (h : Close M P F ε)
    (hε : 0 ≤ ε) (hp : Halves M P) :
    |∑ z, weight M P X z * (signedCount z * (grade M P F z).nmean)| ≤ ε := by
  rw [← sub_zero (∑ z, _), ← hp.weight_signedCount_mul_conditioned F,
    ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  exact (CrossMoment.weighted (fun z => Record.weight_nonneg ..)
    (fun z => CrossMoment.prod (signedCount z)
      ((grade M P F z).nmean - conditioned M P F z))).abs_le_of_one hε
        (hp.weight_signedCount_sq X) h

end OAI.NumberTheory.Langlands.FundamentalCurve.MatchRecord
