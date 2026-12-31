module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vol.Algebra
public import OAI.Algebra.Langlands.SegreRecursion

/-!
# Series expression for contact expansion and one-divisor formula
-/

@[expose] public section

noncomputable section

open Finset PowerSeries

namespace OAI.NumberTheory.Langlands.LatticeModifications.Vol

variable {ι : Type*} [Fintype ι] {R S : Type*}
    [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S]

def widthSeries (n : ι → ℕ) (w : ι → ℝ) (s : ι → PowerSeries R) : PowerSeries R :=
  ∏ i, C (algebraMap ℝ R ((w i)⁻¹ ^ n i)) *
    rescale (algebraMap ℝ R (w i)⁻¹) (s i)

def seriesCap (M d : ℕ) (H : R) (s : PowerSeries R) (j : ℝ) : R :=
  ∑ q ∈ range (d+1), dp (M+q) j • (dp (d-q) H * coeff q s)

lemma coeff_piProd {V : Type*} [CommRing V] [DecidableEq ι] (s : ι → PowerSeries V) (d : ℕ) :
    coeff d (∏ i, s i) = ∑ a ∈ (univ : Finset ι).piAntidiag d,
      ∏ i, coeff (a i) (s i) := by
  rw [coeff_prod]
  refine sum_equiv Finsupp.equivFunOnFinite ?_ (fun _ _ => rfl)
  intro a
  simp

lemma seriesCap_eq_expansion [DecidableEq ι] (n : ι → ℕ) (d : ℕ)
    (w : ι → ℝ) (s : ι → PowerSeries R) (H : R) (j : ℝ) :
    seriesCap (∑ i, n i) d H (widthSeries n w s) j =
      expansion n d w (fun r a => dp r H * ∏ i, coeff (a i) (s i)) j := by
  unfold expansion seriesCap widthSeries
  refine sum_congr rfl fun q _ => ?_
  rw [coeff_piProd, mul_sum, Finset.smul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [coeff_C_mul, coeff_rescale]
  simp only [pow_add, Algebra.smul_def,
    map_mul, map_prod, map_pow, prod_mul_distrib]
  ring

lemma cap_vertical (pull : R →ₐ[ℝ] S) (tr : S →ₗ[ℝ] R)
    (proj : ∀ r s, tr (pull r * s) = r * tr s)
    (M d : ℕ) (H : R) (x : S) (small : ∀ i, i < M → tr (x^i) = 0) (j : ℝ) :
    tr (dp (M+d) (pull H + j • x)) =
      seriesCap M d H (mk fun a => tr (x^(M+a))) j := by
  rw [add_comm (pull H), dp_add, add_assoc M d, sum_range_add, map_add, map_sum]
  rw [sum_eq_zero (s := range M), zero_add, seriesCap, map_sum]
  · refine sum_congr rfl fun q hq => ?_
    rw [dp_smul, ← map_dp, smul_mul_assoc, map_smul, mul_comm (x^_), proj, coeff_mk,
      show M+d-(M+q)=d-q by omega]
  · intro i hi
    rw [dp_smul, ← map_dp, smul_mul_assoc, map_smul, mul_comm (x^_), proj,
      small _ (mem_range.mp hi), mul_zero, smul_zero]

end OAI.NumberTheory.Langlands.LatticeModifications.Vol
