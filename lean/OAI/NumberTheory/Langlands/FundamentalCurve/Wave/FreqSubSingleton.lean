module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.FreqSub
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Realizes
import OAI.NumberTheory.Langlands.HilbRep.ModeDecomp

/-!
# Reading the frequency measure on singletons (fc:flow:formula)
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wave

open Langlands


open _root_.MeasureTheory
open scoped ENNReal

variable {K : Type*} [Group K] [TopologicalSpace K] [MeasurableSpace K] [Wave K]
    {V : HilbRep (TimeGroup K)} [Realizes V]

theorem freqSub_singleton (D : V.TimeDecomp) (H : OpenSubgroup K)
    (X : URep.Class (TimeGroup H)) (t : ℝ) :
    freqSub H X {t} =
      ∑' m : TimeMode H, (m.rep.homDim X.rep : ℝ≥0∞) *
        ∑' ρ : UDual K,
          (m.1.rep.homDim (ρ.rep.comp H.subtypeₜ.toMonoidHom) : ℝ≥0∞) *
          D.mult ⟨ρ, t + m.2⟩ := by
  unfold freqSub combine
  rw [Measure.sum_apply _ (measurableSet_singleton t)]
  refine tsum_congr (fun m => ?_)
  have h : (· - m.2) ⁻¹' ({t} : Set ℝ) = {t + m.2} := by ext; simp [sub_eq_iff_eq_add]
  rw [Measure.smul_apply, Measure.map_apply (by fun_prop) (measurableSet_singleton _), h,
    nsmul_eq_mul, freqRestricted, Measure.sum_apply _ (measurableSet_singleton _)]
  refine congrArg (_ * ·) (tsum_congr (fun ρ => ?_))
  have hv : V.Unitary := Realizes.unitary
  erw [Measure.smul_apply, nsmul_eq_mul,
    ← D.finrank_from hv, (decomp V).finrank_from hv, ← freq_eq_mult]

end OAI.NumberTheory.Langlands.FundamentalCurve.Wave
