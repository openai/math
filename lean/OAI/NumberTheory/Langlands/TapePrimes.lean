module

public import OAI.NumberTheory.Langlands.PrimeBasic
public import OAI.NumberTheory.Langlands.IsSparse.SparseDefs
import OAI.NumberTheory.Langlands.PrimeSummable
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.SumPrimeReciprocals

/-! Sparse sets of primes leave unbounded complements. -/

public section

namespace OAI.NumberTheory.Langlands

open Set Filter

lemma exp_logPrime (p : Nat.Primes) : Real.exp (logPrime p) = (p : ℕ) :=
  Real.exp_log (by exact_mod_cast p.prop.pos)

lemma tapeBandwidth_lt_logPrime (p : Nat.Primes) : 0.54 < logPrime p :=
  lt_of_lt_of_le ((by norm_num : (0.54:ℝ) < 0.6931471803).trans Real.log_two_gt_d9)
    (log_two_le_logPrime p)

lemma tendsto_logPrime : Tendsto logPrime cofinite atTop := by
  have hi : Function.Injective (fun p : Nat.Primes ↦ (p,(1:ℕ+))) := fun _ _ h ↦ congrArg Prod.fst h
  simpa only [Function.comp_def, primeTime_one] using tendsto_primeTime.comp hi.tendsto_cofinite

lemma finite_logPrime_le (x : ℝ) : {p | logPrime p ≤ x}.Finite := by
  simpa only [not_lt] using
    eventually_cofinite.mp (tendsto_logPrime.eventually (eventually_gt_atTop x))

variable {s t : Set Nat.Primes}

lemma IsSparse.union (hs : IsSparse s) (ht : IsSparse t) : IsSparse (s ∪ t) := by
  classical
  intro n
  let f := fun p ↦ Real.exp (-logPrime p / 2) * (1 + logPrime p)^n
  have a : Summable (s.indicator f) := summable_subtype_iff_indicator.mp (hs n)
  have b : Summable ((t \ s).indicator f) :=
    summable_subtype_iff_indicator.mp (ht.mono sdiff_subset n)
  refine (summable_subtype_iff_indicator (f := f)).mpr ((a.add b).congr fun p ↦ ?_)
  by_cases h : p ∈ s <;> simp [indicator, h]

lemma not_isSparse_univ : ¬IsSparse univ := by
  intro h
  have hu := h 0
  simp only [pow_zero, mul_one] at hu
  have a : Summable (fun p ↦ Real.exp (-logPrime p / 2)) := by
    rw [← indicator_univ (fun p ↦ Real.exp (-logPrime p / 2))]
    exact summable_subtype_iff_indicator.mp hu
  apply Nat.Primes.not_summable_one_div
  refine a.of_nonneg_of_le (fun p ↦ by positivity) (fun p ↦ ?_)
  rw [← exp_logPrime, one_div, ← Real.exp_neg]
  exact Real.exp_le_exp.mpr (by linarith [logPrime_pos p])

lemma IsSparse.infinite_compl (h : IsSparse s) : sᶜ.Infinite := by
  intro h'
  exact not_isSparse_univ (by simpa using h.union (isSparse_of_finite h'))

lemma infinite_of_isSparse_compl (h : IsSparse sᶜ) : s.Infinite := by
  simpa using h.infinite_compl

lemma exists_large_of_isSparse_compl (h : IsSparse sᶜ) (x : ℝ) :
    ∃ p ∈ s, x < logPrime p := by
  by_contra! h'
  exact infinite_of_isSparse_compl h ((finite_logPrime_le x).subset h')

end OAI.NumberTheory.Langlands
