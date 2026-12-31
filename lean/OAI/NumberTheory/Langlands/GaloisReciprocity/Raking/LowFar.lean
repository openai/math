module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Contact.High
public import OAI.NumberTheory.Langlands.FundamentalCurve.Contact.Overlap
import OAI.NumberTheory.Langlands.Profile.InteractionLemmas
import OAI.NumberTheory.Langlands.Profile.Translate

/-!
# Contact overlap with a slot translated far down

The high-time asymptotic, applied to a fixed crossing, with contact
equivariance under stabilizer. We use this for transversality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Raking

open FundamentalCurve.Contact Profile TimeGroup Filter Set _root_.MeasureTheory
open scoped _root_.Topology NNReal ENNReal

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Go to low time inside a stabilizer. -/
def low (D : ClosedSubgroup (TimeGroup G)) : Filter (TimeGroup G) :=
  (highTime D).map fun d : D => (d : TimeGroup G)⁻¹

variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [CompactSpace G] [SecondCountableTopology G]
    {D : ClosedSubgroup (TimeGroup G)} {p : ℝ}
    {μ : Measure (TimeGroup G)} (h : High D p μ) (A B : Profile G)

include h in
theorem low_neBot : (low D).NeBot := by
  have := high_neBot h.period
  unfold low
  infer_instance

private theorem crossing_inv (z x : TimeGroup G) :
    (A.right z⁻¹).crossing B (z * x * z⁻¹) =
      scale (z⁻¹) * (A.crossing B).right z x := by
  have he : z⁻¹ * (z * x * z⁻¹) * (z⁻¹)⁻¹ = x := by simp [← mul_assoc]
  rw [right_apply, crossing_apply, crossing_apply]
  conv_lhs => rw [← B.right_inv_cancel z, interaction_shift, he]
  simp only [interaction, right_apply, mul_assoc]

variable [T2Space G]
include h

theorem low_crossing :
    Tendsto (fun z => ((A.right z).crossing B).fee μ) (low D) (𝓝 0) := by
  have h1 : Tendsto (fun d : D => ENNReal.ofReal (scale (d : TimeGroup G)⁻¹))
      (highTime D) (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using! ENNReal.tendsto_ofReal
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tau_high (D := D)))
  have h2 := h.tendsto_fee_right (A.continuous_crossing B)
  have ht := ENNReal.Tendsto.mul h1 (.inr ENNReal.ofReal_ne_top) h2 (.inr ENNReal.zero_ne_top)
  rw [zero_mul] at ht
  rw [low, tendsto_map'_iff]
  refine ht.congr (fun d => ?_)
  dsimp only [Function.comp, fee]
  conv_rhs => rw [← h.good.conj d d.property]
  rw [lintegral_map (Profile.measurable _ |>.ennreal_ofReal) (by fun_prop)]
  simp_rw [crossing_inv, ENNReal.ofReal_mul (scale_pos _).le]
  exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm

/-- Overlap tends to zero at fixed duration, whenever the mass budget fits. -/
theorem low_overlap {O} {s : ℝ} (ho : OverlapLaw μ s O)
    {w t : ℝ} (hw : A.mass + B.mass ≤ w) (ht : 0 ≤ t)
    (hn : ∀ F, 0 ≤ O w t F B) :
    Tendsto (fun z => O w t (A.right z) B) (low D) (𝓝 0) := by
  have hd : ∀ᶠ z in low D, Disjoint (Function.support (A.right z)) (Function.support B) := by
    rw [low, eventually_map]
    filter_upwards [eventually_disjoint A.hasCompactSupport B] with d h
    refine disjoint_left.mpr fun x hx hx' => ?_
    rw [support_right, mem_preimage, inv_inv] at hx
    refine disjoint_left.mp h (subset_tsupport _ hx)
      (subset_tsupport _ ?_)
    rw [support_right, mem_preimage, mul_inv_cancel_right]
    exact hx'
  have hu : Tendsto (fun z => ENNReal.ofReal (O w t (A.right z) B)) (low D) (𝓝 0) := by
    have hh := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal s) (low_crossing h A B)
      (.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [hd] with z hz
    rw [← ho.length hz (w := w) (by simpa)]
    exact le_iSup₂_of_le t ht le_rfl
  simpa [Function.comp_def, fun F => ENNReal.toReal_ofReal (hn F)] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hu

end OAI.NumberTheory.Langlands.GaloisReciprocity.Raking
