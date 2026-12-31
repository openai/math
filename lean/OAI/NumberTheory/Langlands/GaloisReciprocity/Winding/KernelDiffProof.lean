module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.KernelDiff
public import OAI.NumberTheory.Langlands.LFieldContactSum
import OAI.NumberTheory.Langlands.FinPlace.Indices

/-!
# Sum contact by the relative different formula
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections Price
open scoped Classical

variable {F K : GField}

lemma bandKernel_inertiaNum (v : FinPlace K) (g : K.G) :
    bandKernel v g = logPrime v.p * v.inertiaNum g := by
  unfold bandKernel
  by_cases hg : g ∈ v.inertia ℚ
  · have hm : Matched v 0 1 g := by simpa
    simpa using hm.coeff_zero
  · have hm : ¬ Matched v 0 1 g := by simpa
    rw [coeff_off hm, v.inertiaNum_eq_zero hg, mul_zero]

variable [PNT.PDiffLaws]

private lemma local_pDiff (v : FinPlace K) :
    PNT.pDiff K v.p = (absDiffExp v.Comp : ℝ) / v.absRamIdx := by
  rw [PNT.pDiff_eq v, absRamIndex_eq _ v.p.val, FinPlace.ramIndex_padic_comp]

theorem kernelDiffAPI [LocalContactSum] : KernelDiffAPI where
  kernel_diff := by
    intro K v F h
    rw [← Finset.sum_filter]
    simp only [bandKernel_inertiaNum, ← Finset.mul_sum]
    have hh (g : K.G) :
        g ∈ Finset.univ.filter (fun g : K.G => GField.res h g = 1) ↔ g ∈ (GField.res h).ker :=
      by simp
    rw [Finset.sum_subtype _ hh, v.sum_inertiaNum_ker h,
      ← local_pDiff v, ← local_pDiff (v.below h), relDiff, v.p_below h]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
