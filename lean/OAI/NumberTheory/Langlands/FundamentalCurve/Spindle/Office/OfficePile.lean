module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Office.OfficeFuel
import OAI.NumberTheory.Langlands.FuelProfit

/-!
# Heat of centered sum
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open MeasureTheory
namespace Office
variable {L : Type*} [CompleteLattice L] [Ranked L]
variable {ι : Type*} [Fintype ι] {K : ι → Type*} [∀ i, CompleteLattice (K i)]
  [∀ i, Ranked (K i)] [∀ i, CutOK (K i)]
variable {p : Office L} {q : ∀ i, Office (K i)}

lemma pile (raw : ∀ i, (q i).Raw) (call : ∀ t, p.call [] t = ∑ i, (q i).call [] t)
    (size : rk (⊤ : L) = ∑ i, rk (⊤ : K i))
    (total : p.d ⊤ = ∑ i, (q i).d ⊤) :
    p.fuel' = ∑ i, (q i).fuel' := by
  have h (t) : fuelKernel p.reg p.d t = ∑ i, fuelKernel (q i).reg (q i).d t := by
    simp only [fuelKernel,← call_nil,call]
    split
    · simp only [Finset.sum_sub_distrib,total,size,Finset.mul_sum]
    · simp
  simp only [fuel',fuel,h,ENNReal.ofReal_sum_of_nonneg
    (fun i _ => (raw i).kernel_nonneg _)]
  rw [lintegral_finsetSum,Finset.mul_sum]
  exact fun i _ => (raw i).measurable_kernel.ennreal_ofReal

end Office

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
