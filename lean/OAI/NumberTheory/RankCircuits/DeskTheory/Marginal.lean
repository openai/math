module

public import OAI.NumberTheory.RankCircuits.Spectrum.Test
public import OAI.NumberTheory.RankCircuits.Momentum.Tails
public import OAI.NumberTheory.RankCircuits.DeskTheory.Band

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectrum.Frame


open MeasureTheory Momentum Set
open scoped RealInnerProductSpace

variable {S : Scene} (F : Frame S)

private theorem meas : Measurable (fun q : F.M => q.fst) := by
  simp_rw [← F.inner_H]
  fun_prop

theorem marginal_pos :
    ((Λ F.M).map (fun q => q.fst)).restrict (Ioi 0) =
      (volume.restrict (Ioi 0)).map (fun t : ℝ => t⁻¹) := by
  have unit : ‖F.H‖ = 1 := by
    have sq : ‖F.H‖ ^ 2 = 1 := (real_inner_self_eq_norm_sq _).symm.trans (F.inner_H _)
    nlinarith only [sq,norm_nonneg F.H]
  have tail (s : ℝ) (hs : 0 < s) :
      ((Λ F.M).map (fun q => q.fst)).restrict (Ioi 0) (Ioi s) = ENNReal.ofReal s⁻¹ := by
    rw [Measure.restrict_apply measurableSet_Ioi, inter_eq_self_of_subset_left
      (Ioi_subset_Ioi hs.le), Measure.map_apply F.meas measurableSet_Ioi]
    simp_rw [← F.inner_H]
    exact (Λ_halfspace F.H hs).trans (by rw [unit,one_div])
  apply Momentum.eq_of_tail
  · exact ae_restrict_mem measurableSet_Ioi
  · exact (ae_map_iff measurable_inv.aemeasurable measurableSet_Ioi).mpr
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ h => inv_pos.mpr h)
  · intro s hs
    rw [tail s hs]
    exact ENNReal.ofReal_lt_top
  · intro s hs
    have e : (fun t : ℝ => t⁻¹) ⁻¹' Ioi s ∩ Ioi 0 = Ioo 0 s⁻¹ := by
      ext t
      constructor
      · rintro ⟨h,g⟩
        exact ⟨g,(lt_inv_comm₀ hs g).mp h⟩
      · rintro ⟨g,h⟩
        exact ⟨(lt_inv_comm₀ hs g).mpr h,g⟩
    rw [tail s hs, Measure.map_apply measurable_inv measurableSet_Ioi,
      Measure.restrict_apply (measurableSet_Ioi.preimage measurable_inv),
      e, Real.volume_Ioo, sub_zero]

theorem marginal_slab (b : Band) :
    ((Λ F.M).restrict (F.slab b)).map (fun q => q.fst) =
      (volume.restrict (Ioo b.b⁻¹ b.a⁻¹)).map (fun t => t⁻¹) := by
  have g := congrArg (fun m => Measure.restrict m (Ioo b.a b.b)) F.marginal_pos
  have z := b.pos.trans b.lt
  have e : (fun t : ℝ => t⁻¹) ⁻¹' Ioo b.a b.b ∩ Ioi 0 = Ioo b.b⁻¹ b.a⁻¹ := by
    ext t
    constructor
    · rintro ⟨⟨l,r⟩,p⟩
      exact ⟨(inv_lt_comm₀ z p).mpr r,(lt_inv_comm₀ p b.pos).mpr l⟩
    · rintro ⟨r,l⟩
      have p := (inv_pos.mpr z).trans r
      exact ⟨⟨(lt_inv_comm₀ b.pos p).mpr l,(inv_lt_comm₀ p z).mpr r⟩,p⟩
  rw [Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_self_of_subset_left (show Ioo b.a b.b ⊆ Ioi 0 from fun _ h => b.pos.trans h.1),
    Measure.restrict_map F.meas measurableSet_Ioo,
    Measure.restrict_map measurable_inv measurableSet_Ioo,
    Measure.restrict_restrict (measurableSet_Ioo.preimage measurable_inv), e] at g
  exact g

theorem measure_slab (b : Band) : Λ F.M (F.slab b) = ENNReal.ofReal b.mu := by
  have g := congrArg (fun m : Measure ℝ => m univ) (F.marginal_slab b)
  simpa only [Measure.map_apply F.meas MeasurableSet.univ,
    Measure.map_apply measurable_inv MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioo, Band.mu] using g

theorem mass_slab (b : Band) : F.mass (F.slab b) = b.mu := by
  rw [mass, Measure.real, measure_slab, ENNReal.toReal_ofReal b.mu_pos.le]

theorem moment_slab (b : Band) : F.moment (F.slab b) = b.ell := by
  have le : b.b⁻¹ ≤ b.a⁻¹ := sub_nonneg.mp b.mu_pos.le
  have pos : 0 < b.b⁻¹ := inv_pos.mpr (b.pos.trans b.lt)
  rw [moment, ← integral_map (f := fun s : ℝ => s)
    F.meas.aemeasurable measurable_id'.aestronglyMeasurable,
    marginal_slab, integral_map measurable_inv.aemeasurable measurable_id'.aestronglyMeasurable,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le le, integral_inv,
    Band.ell, div_eq_mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
  rw [uIcc_of_le le]
  exact fun h => pos.not_ge h.1

end OAI.NumberTheory.RankCircuits.Spectrum.Frame
