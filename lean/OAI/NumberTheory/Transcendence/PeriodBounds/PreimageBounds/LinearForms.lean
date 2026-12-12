module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.Sampling
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Logs
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Mv
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling

open Arith MvPolynomial Real

variable {ι κ : Type}

section
variable {K : Type} [Field K] [Finite ι]

/-- Archimedean: logarithmic Mahler measure of the polynomial obtained via
the given embedding. Finite places: log Gauss (coefficient sup) norm. -/
def localMa (P : MvPolynomial ι K) : Emb K → ℝ
  | ⟨none, σ⟩ => arch (P.map σ)
  | ⟨some p, σ⟩ => (Emb.mk (some p) σ).logs P.coeff

lemma localMa_arch (P : MvPolynomial ι K) (σ : K →+* ℂ) :
    localMa P ⟨none, σ⟩ = arch (P.map σ) := rfl

lemma localMa_finite (P : MvPolynomial ι K) {v : Emb K} (hv : v.base ≠ none) :
    localMa P v = v.logs P.coeff := by
  rcases v with ⟨_|p, σ⟩
  · exact (hv rfl).elim
  · rfl

variable [NumberField K]

-- Adapt `OAI.NumberTheory.Transcendence.PeriodRelations.Specialization.Helpers` supported-cost bound: any weight supported
-- at infinity is light (here on a number field).
private lemma light_at_top {f : Emb K → ℝ} (h : ∀ v, v.base ≠ none → f v = 0) :
    Emb.light f := by
  refine Emb.light_of_supported none (∑ σ, |f ⟨none, σ⟩|) ?_ h
  rintro ⟨_|p, σ⟩
  · exact Finset.single_le_sum (f := fun τ => |f ⟨none, τ⟩|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
  · rw [h _ (by simp), abs_zero]
    positivity

lemma light_localMa (P : MvPolynomial ι K) : Emb.light (localMa P) := by
  have e : Emb.light (fun v => localMa P v - v.logs P.coeff) :=
    light_at_top fun _ hv => sub_eq_zero.mpr (localMa_finite _ hv)
  simpa only [sub_add_cancel] using e.add (Emb.light_logs (finiteRange_mvCoeff P))

lemma ma_eq_mean (P : MvPolynomial ι K) :
    ma P = Emb.mean K (localMa P) := by
  unfold ma
  rw [← Emb.mean_logs (finiteRange_mvCoeff P), ← eq_sub_iff_add_eq', ← Emb.mean_sub]
  rw [Emb.mean_eq_of_supported none
      (fun _ hv => sub_eq_zero.mpr (localMa_finite P hv)),
    Emb.localMean_eq_expect]
  rfl

end

section

/-! ## Linear polynomials -/

variable {R S : Type} [CommRing R] [CommRing S] [Fintype ι]

lemma map_linear (x : ι → R) (f : R →+* S) :
    MvPolynomial.map f (linear x) = linear (f ∘ x) := by simp [linear]

lemma linear_zero : linear (0 : ι → R) = 0 := by simp [linear]

private lemma linear_eq (x : ι → R) : linear x = sumSMulX (Finsupp.equivFunOnFinite.symm x) := by
  simp [linear, sumSMulX, Finsupp.linearCombination_apply, Finsupp.sum_fintype, Algebra.smul_def]

lemma coeff_single_linear (x : ι → R) (i : ι) :
    (linear x).coeff (Finsupp.single i 1) = x i := by
  rw [linear_eq, coeff_sumSMulX]
  simp

lemma linear_ne_zero {x : ι → R} (h : x ≠ 0) : linear x ≠ 0 := fun he => h <|
  funext fun i => by rw [← coeff_single_linear x i, he, AddMonoidAlgebra.coeff_zero]; rfl

lemma irreducible_linear {K : Type} [Field K] {x : ι → K} (h : x ≠ 0) :
    Irreducible (linear x) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have he : (Finsupp.equivFunOnFinite.symm x) i ≠ 0 := by simpa using hi
  rw [linear_eq]
  exact irreducible_sumSMulX _ ⟨i, Finsupp.mem_support_iff.mpr he⟩ fun _ d =>
    (ne_zero_of_dvd_ne_zero he (d i)).isUnit

lemma single_of_coeff_linear_ne {x : ι → R} {d : ι →₀ ℕ} (h : (linear x).coeff d ≠ 0) :
    ∃ i : ι, d = Finsupp.single i 1 := by
  classical
  contrapose! h
  rw [linear, coeff_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [coeff_C_mul, coeff_X, ite_eq_right (Ne.symm (h i)), mul_zero]

end

/-! ## Matching finite-place coefficients of a linear form and its defining point -/

section

variable {K : Type} [Field K]

private lemma coeff_sup_le (v : Emb K) (x : ι → K) (y : κ → K)
    (hy : (Set.range y).Finite) (h : ∀ i, x i ≠ 0 → ∃ j, y j = x i) :
    (⨆ i, v.abv (x i)) ≤ ⨆ j, v.abv (y j) := by
  have h0 : 0 ≤ ⨆ j, v.abv (y j) := Real.iSup_nonneg fun _ => v.abv.nonneg _
  refine Real.iSup_le ?_ h0
  intro i
  rcases eq_or_ne (x i) 0 with e | ne
  · simpa [e] using h0
  obtain ⟨j, hj⟩ := h i ne
  rw [← hj]
  exact le_ciSup (finiteRange_map hy v.abv).bddAbove j

lemma logs_coeff_eq (v : Emb K) (P : MvPolynomial ι K) (x : κ → K)
    (hx : (Set.range x).Finite)
    (h : ∀ d, P.coeff d ≠ 0 → ∃ j, x j = P.coeff d)
    (h' : ∀ j, ∃ d, P.coeff d = x j) :
    v.logs P.coeff = v.logs x :=
  congrArg log ((coeff_sup_le v _ _ hx h).antisymm
    (coeff_sup_le v _ _ (finiteRange_mvCoeff P) (fun j _ => h' j)))

lemma localMa_linear_finite [Fintype ι] (x : ι → K) {v : Emb K} (hv : v.base ≠ none) :
    localMa (linear x) v = v.logs x := by
  rw [localMa_finite _ hv]
  refine logs_coeff_eq _ _ _ (Set.finite_range _) ?_ (fun j => ⟨_, coeff_single_linear x j⟩)
  intro d hd
  obtain ⟨j, rfl⟩ := single_of_coeff_linear_ne hd
  exact ⟨j, (coeff_single_linear x j).symm⟩

end

end OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling
