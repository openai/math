module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Nu.Read
import OAI.ArithmeticGeometry.Langlands.ArchKernel.LawProof
import OAI.NumberTheory.Langlands.LocalWeil.Topology

/-!
# The radial readings agree on positive boxes
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.Nu

open LocalWeil ArithmeticGeometry.Langlands.ArchKernel _root_.MeasureTheory Set

theorem archMoment : ArchMoment := by
  intro K _ _ _ e a b
  have ha : 0 < a.val := a.property
  have hc : IsCompact (clock K ⁻¹' Icc a.val b.val) :=
    (isProperMap_ntime K).isCompact_preimage (K:=Multiplicative.toAdd ⁻¹' Icc a.val b.val)
      (show IsCompact (Icc a.val b.val) from isCompact_Icc)
  have hi : IntegrableOn (fun w => 1 * e.dual.char w)
      (clock K ⁻¹' Ioc a.val b.val) (archLaw K) := by
    have hs := (continuous_clock K).measurable
    simp only [one_mul]
    refine e.dual.continuous_char.continuousOn.integrableOn_of_subset_isCompact
      hc (hs measurableSet_Ioc) (preimage_mono Ioc_subset_Icc_self) ?_
    refine (lt_of_le_of_lt (measure_mono ?_) (archLaw_tail_lt_top K ha)).ne
    exact fun w hw => hw.1.trans_le (le_abs_self _)
  have cut := integral_cut measurableSet_Ioc e.dual.char (fun _ => 1) hi
  simp only [one_mul, mul_one] at cut
  exact cut.trans (setIntegral_congr_fun measurableSet_Ioc fun x hx =>
    radial_dual e (ha.trans hx.1))

end OAI.NumberTheory.Langlands.FundamentalCurve.Nu
