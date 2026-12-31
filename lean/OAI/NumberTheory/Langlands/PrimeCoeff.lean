module

public import OAI.NumberTheory.Langlands.Explicit.SpectralDefs
public import OAI.NumberTheory.Langlands.ExplicitData.ExplicitDefs

import OAI.NumberTheory.Langlands.ArchMeasure
import OAI.NumberTheory.Langlands.ExplicitBasic
import OAI.NumberTheory.Langlands.Explicit.Diffuse
import OAI.NumberTheory.Langlands.Explicit.PrimeBump
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Prime coefficients are unique. Example of an explicit distribution.
-/

public section

open Complex Set Filter MeasureTheory
open scoped ContDiff

namespace OAI.NumberTheory.Langlands.Explicit

variable {E : (ℝ → ℂ) → ℂ} {a b : Nat.Primes × ℕ+ → ℂ}

/-- Atom test at an individual prime power. -/
lemma HasPrimeCoeffs.atom (h : HasPrimeCoeffs E a) (m : Nat.Primes × ℕ+)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U, primeTime m ∈ U ∧ IsOpen U ∧ U ⊆ Ioi 0 ∧
      ∀ f, ContDiff ℝ ∞ f → tsupport f ⊆ U → (∀ y, ‖f y‖ ≤ 1) →
        ‖E f - primeWeight m * a m * f (primeTime m)‖ < ε := by
  change Diffuse (fun f ↦ E f - ∑' n, primeWeight n * a n * f (primeTime n)) at h
  obtain ⟨U,hU,hs,w⟩ := h.small (primeTime_pos m) hε
  obtain ⟨V,hsub,ho,hm⟩ := mem_nhds_iff.mp (inter_mem hU (nhds_primeTime m))
  refine ⟨V,hm,ho,hsub.trans (inter_subset_left.trans hs), fun f hf ht hb ↦ ?_⟩
  have he := w f hf (ht.trans (hsub.trans inter_subset_left)) hb
  rwa [tsum_eq_single m] at he
  intro n hn
  have : f (primeTime n) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun e ↦ hn ((hsub (ht e)).2 n rfl))
  rw [this, mul_zero]

lemma HasPrimeCoeffs.unique (ha : HasPrimeCoeffs E a) (hb : HasPrimeCoeffs E b) : a = b := by
  funext m
  apply mul_left_cancel₀ (ofReal_ne_zero.mpr (primeWeight_pos m).ne')
  apply dist_le_zero.mp
  refine le_of_forall_gt_imp_ge_of_dense fun ε hε ↦ ?_
  obtain ⟨U,hu,ho,_,w⟩ := ha.atom m (half_pos hε)
  obtain ⟨V,hv,hv',_,v⟩ := hb.atom m (half_pos hε)
  obtain ⟨f,hf,_,ht,he,h⟩ := exists_bump (inter_mem (ho.mem_nhds hu) (hv'.mem_nhds hv))
  have ea := w f hf (ht.trans inter_subset_left) h
  have eb := v f hf (ht.trans inter_subset_right) h
  rw [he, mul_one, ← dist_eq_norm] at ea eb
  exact (dist_triangle_left _ _ _).trans ((add_lt_add ea eb).le.trans (add_halves ε).le)

private lemma diffuse_archDist (μ : ℂ) (h : -(1/2) < μ.re) : Diffuse (archDist μ) := by
  have hp : 0 < (1/2 + μ).re := by simpa [neg_lt_iff_pos_add, add_comm] using h
  refine ⟨archMeasure (1/2 + μ).re, fun _ _ ↦ measure_singleton _,
    fun _ ↦ archMeasure_Ici_lt_top hp, fun f _ _ hs ↦ ?_⟩
  have hz : f 0 = 0 := image_eq_zero_of_notMem_tsupport (fun e ↦ lt_irrefl (0 : ℝ) (hs e))
  rw [archDist, hz, mul_zero, zero_add, integral_archMeasure]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [archIntegrand_eq, hz, mul_zero, sub_zero, norm_mul, norm_archKernel _ hx]
  rfl

private lemma diffuse_shifts (s : Multiset ℂ) (h : ∀ μ ∈ s, -(1/2) < μ.re) :
    Diffuse (fun f ↦ (s.map (fun μ ↦ archDist μ f)).sum) := by
  induction s using Multiset.induction with
  | empty => simpa using Diffuse.zero
  | cons μ s ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp] at h
    simpa using (diffuse_archDist μ h.1).add (ih h.2)

end OAI.NumberTheory.Langlands.Explicit

namespace OAI.NumberTheory.Langlands.ExplicitData

open Explicit

lemma hasPrimeCoeffs (D : ExplicitData) (h : ∀ μ ∈ D.pos + D.neg, -(1/2) < μ.re) :
    HasPrimeCoeffs D.trace D.coeff := by
  change Diffuse (fun f ↦ D.trace f - ∑' m, D.primeTerm f m)
  have hp := diffuse_shifts D.pos (fun μ hm ↦ h _ (Multiset.mem_add.mpr (.inl hm)))
  have hn := diffuse_shifts D.neg (fun μ hm ↦ h _ (Multiset.mem_add.mpr (.inr hm)))
  refine (hp.sub hn).congr (fun f _ _ hs ↦ ?_)
  have hz (x) (hx : x ≤ 0) : f x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun e ↦ hx.not_gt (hs e))
  rw [D.trace_eq_half hz, half, hz _ le_rfl, mul_zero, sub_zero,
    add_sub_cancel_left, shiftSum]

end OAI.NumberTheory.Langlands.ExplicitData
