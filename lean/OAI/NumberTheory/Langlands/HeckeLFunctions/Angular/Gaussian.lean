module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.PID

/-!
# Q(i) facts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Angular

open NumberField InfinitePlace IsCyclotomicExtension.Rat

variable (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]

private theorem tot : Nat.totient 4 = 2 := by decide

theorem nrComplex : nrComplexPlaces K = 1 :=
  (nrComplexPlaces_eq_totient_div_two 4 K).trans (by rw [tot])

theorem discr : NumberField.discr K = -4 := by
  have : IsCyclotomicExtension {2^2} ℚ K :=
    inferInstanceAs (IsCyclotomicExtension {4} ℚ K)
  refine (discr_prime_pow 2 2 K).trans ?_
  norm_num [tot]

theorem single : Subsingleton (InfinitePlace K) := by
  rw [← Fintype.card_le_one_iff_subsingleton, card_eq_nrRealPlaces_add_nrComplexPlaces, nrComplex]
  have : nrRealPlaces K = 0 := nrRealPlaces_eq_zero (n := 4) K (by decide)
  omega

theorem pid : IsPrincipalIdealRing (𝓞 K) := by
  apply RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt
  rw [discr, finrank 4 K, tot, nrComplex]
  norm_num [Nat.factorial]
  nlinarith [Real.pi_gt_three]

variable {K}

theorem complex (v : InfinitePlace K) : v.IsComplex :=
  have : IsTotallyComplex K := isTotallyComplex (n := 4) K (by decide)
  IsTotallyComplex.isComplex _

theorem mult (v : InfinitePlace K) : v.mult = 2 := mult_isComplex ⟨v, complex v⟩

theorem unit_four (x : (𝓞 K)ˣ) : x^4 = 1 := by
  have order : Units.torsionOrder K = 4 := by
    rw [torsionOrder_eq (n := 4), ite_eq_left ⟨2,rfl⟩]
  rw [← mem_rootsOfUnity, ← order, Units.rootsOfUnity_eq_torsion, Units.mem_torsion]
  intro v
  have := single K
  have p := prod_eq_abs_norm (algebraMap (𝓞 K) K x)
  rw [Fintype.prod_subsingleton _ v, mult, Units.norm, Rat.cast_one] at p
  nlinarith [show 0 ≤ v (algebraMap (𝓞 K) K x) by rw [← norm_embedding_eq]; positivity]

/-- The setup for the angular example exists. -/
theorem setup :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : NumberField F, IsCyclotomicExtension {4} ℚ F := by
  refine ⟨CyclotomicField 4 ℚ,inferInstance,inferInstance,?_⟩
  convert! CyclotomicField.isCyclotomicExtension 4 ℚ

end OAI.NumberTheory.Langlands.HeckeLFunctions.Angular
