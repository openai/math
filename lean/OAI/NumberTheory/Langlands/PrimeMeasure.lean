module

public import OAI.NumberTheory.Langlands.BetaDefs
public import OAI.NumberTheory.Langlands.PrimeSummable
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Measure API for prime powers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Complex Filter Set MeasureTheory
open scoped Topology ComplexConjugate

set_option autoImplicit false


variable {S T : Set Nat.Primes}

/-- Powers of primes from a set. -/
abbrev powersOf (S : Set Nat.Primes) :=
  {m : Nat.Primes × ℕ+ // m.1 ∈ S}

lemma integrable_primeMeasure_iff {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} :
    Integrable f (primeMeasure S) ↔
      Summable (fun m : powersOf S ↦ primeWeight m * ‖f (primeTime m)‖) := by
  rw [primeMeasure, integrable_sum_measure_iff, and_iff_right]
  · simp_rw [integral_smul_measure, integral_dirac, smul_eq_mul,
      ENNReal.toReal_ofReal (primeWeight_pos _).le]
  · intro m
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

lemma integral_primeMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf : Integrable f (primeMeasure S)) :
    ∫ x, f x ∂primeMeasure S =
      ∑' m : powersOf S, primeWeight m • f (primeTime m) := by
  unfold primeMeasure at *
  rw [integral_sum_measure hf]
  simp_rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (primeWeight_pos _).le]

lemma primeMeasure_ae_iff {P : ℝ → Prop} :
    (∀ᵐ x ∂primeMeasure S, P x) ↔ ∀ m : powersOf S, P (primeTime m) := by
  simp [primeMeasure, (primeWeight_pos _).not_ge]

lemma primeMeasure_ae_pos (S : Set Nat.Primes) :
    ∀ᵐ x ∂primeMeasure S, 0 < x :=
  primeMeasure_ae_iff.mpr fun _ ↦ primeTime_pos _

lemma primeMeasure_primeTime_of_mem {m : Nat.Primes × ℕ+} (hm : m.1 ∈ S) :
    primeMeasure S {primeTime m} = ENNReal.ofReal (primeWeight m) := by
  rw [primeMeasure, Measure.sum_apply_of_countable, tsum_eq_single (⟨m, hm⟩ : powersOf S)]
  · simp
  · intro n hn
    have h : primeTime n ≠ primeTime m :=
      fun e ↦ hn (Subtype.ext (primeTime_injective e))
    simp [h]

lemma primeMeasure_primeTime_of_notMem {m : Nat.Primes × ℕ+} (hm : m.1 ∉ S) :
    primeMeasure S {primeTime m} = 0 := by
  have h : ∀ᵐ x ∂primeMeasure S, x ≠ primeTime m := by
    rw [primeMeasure_ae_iff]
    exact fun n e ↦ hm (primeTime_injective e ▸ n.2)
  simpa [ae_iff] using h

lemma integrable_prime_exp (S : Set Nat.Primes) {a : ℝ} (ha : 1/2 < a) :
    Integrable (fun x ↦ Real.exp (-a*x)) (primeMeasure S) := by
  rw [integrable_primeMeasure_iff]
  simp_rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (summable_primeWeight_exp ha).comp_injective Subtype.val_injective

lemma primeMeasure_Iic_lt_top (S : Set Nat.Primes) (b : ℝ) :
    primeMeasure S (Iic b) < ⊤ := by
  simpa [Iic] using (integrable_prime_exp S (a := 1) (by norm_num)).measure_ge_lt_top
    (Real.exp_pos (-b))

instance (S : Set Nat.Primes) : IsLocallyFiniteMeasure (primeMeasure S) :=
  ⟨fun x ↦ ⟨_, Iic_mem_nhds (lt_add_one x), primeMeasure_Iic_lt_top S _⟩⟩

lemma IsSparse.finite_primeMeasure (hs : IsSparse S) : IsFiniteMeasure (primeMeasure S) := by
  have h : Integrable (fun _ ↦ (1 : ℝ)) (primeMeasure S) :=
    integrable_primeMeasure_iff.mpr (by simpa using hs.summable_primeWeight)
  exact ⟨by simpa using h.measure_ge_lt_top zero_lt_one⟩

lemma IsSparse.integrable_prime_pow (hs : IsSparse S) (n : ℕ) :
    Integrable (fun x ↦ x^n) (primeMeasure S) := by
  rw [integrable_primeMeasure_iff]
  refine (hs.summable_primeWeight_moment n).of_nonneg_of_le
    (fun m ↦ mul_nonneg (primeWeight_pos _).le (norm_nonneg _)) ?_
  intro m
  have ht := primeTime_pos m
  have hw := primeWeight_pos m
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr
  linarith

lemma primeMeasure_union (h : Disjoint S T) :
    primeMeasure (S ∪ T) = primeMeasure S + primeMeasure T := by
  ext s hs
  rw [Measure.add_apply]
  simp_rw [primeMeasure, Measure.sum_apply_of_countable]
  exact Summable.tsum_union_disjoint
    (f := fun m ↦ (ENNReal.ofReal (primeWeight m) • Measure.dirac (primeTime m)) s)
    (h.preimage Prod.fst) ENNReal.summable ENNReal.summable

lemma primeMeasure_mono (h : S ⊆ T) :
    primeMeasure S ≤ primeMeasure T := by
  rw [← union_sdiff_cancel h, primeMeasure_union disjoint_sdiff_right]
  exact le_add_of_nonneg_right bot_le

lemma primeMeasure_add_compl (S : Set Nat.Primes) :
    primeMeasure S + primeMeasure Sᶜ = primeMeasure univ := by
  rw [← primeMeasure_union disjoint_compl_right, union_compl_self]

end OAI.NumberTheory.Langlands
