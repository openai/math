module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Angular.AngularLocal
public import OAI.NumberTheory.Langlands.HeckeChar.HeckeLine
public import OAI.NumberTheory.Langlands.EulerData.AnalyticAPI
public import OAI.NumberTheory.Langlands.EulerData.Spectrum
import OAI.NumberTheory.Langlands.LocalEulerFactors
import OAI.NumberTheory.Langlands.HeckeChar.GlobalNormPow

/-!
# Zeros of the angular L-function
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Angular

open _root_.NumberField InfinitePlace
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]
  (v : InfinitePlace K)

open EulerData
open scoped Classical

/-- Paper 3 §8 Angular example. -/
structure Law : Prop where
  cont : (eta v).euler.HasContinuation
  entire (s : ℂ) : AnalyticAt ℂ (eta v).euler.completedCentered s
  ord (s : ℂ) : s.re ≠ 1/2 → (eta v).euler.L.ord s = if ∃ n : ℕ, s + 2 = -n then 1 else 0

theorem gamma : (eta v).euler.archFactor = MerUnits.Gammaℂ.translate 2 := by
  rw [archFactor, shifts, ← MerUnits.ofShifts_Gammaℂ]
  norm_num

theorem pure_zero (t : ℝ) : (eta v).pure t = 0 := by
  rw [HeckeChar.pure, ite_eq_right]
  intro h
  have e := local_inf v
  rw [h, HeckeChar.localComponent_normPow] at e
  have f := congrArg LocalChar.weight e
  rw [LocalChar.weight_normPow, LocalChar.weight_arch, deg] at f
  norm_num at f

theorem law_of_analytic {m}
    (h : (eta v).euler.AnalyticLaw (signedSpectrum m (eta v).pure)) : Law v where
  cont := h.continuation
  entire s := by
    rw [← MerUnits.ord_nonneg_iff, h.ord_centered, signedSpectrum, pure_zero]
    split_ifs <;> omega
  ord s hs := by
    have eq := ord_completed (eta v).euler s
    rw [gamma, MerUnits.ord_translate, MerUnits.ord_Gammaℂ, h.ord, signedSpectrum, ite_eq_right hs,
      pure_zero] at eq
    simp only [Int.natCast_zero, neg_zero, ite_self] at eq
    split_ifs at eq ⊢ <;> omega

end OAI.NumberTheory.Langlands.HeckeLFunctions.Angular
