module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Postal
import OAI.NumberTheory.Langlands.Slice

/-! Support and Artin projection of normalized parts. -/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Postal

open MeasureTheory.Langlands

open _root_.MeasureTheory Set TimeGroup _root_.Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    {v : FinPlace F} (P : Prolong K ι v) (j : ℕ+)

private def conj (a : P.D × KF K ι) : ZF K ι :=
  (1,a.2) * a.1.val * (1,a.2)⁻¹

omit [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K] in
private theorem cont : Continuous (conj P) := by unfold conj; fun_prop

variable [SliceNorm K]

private theorem part_eq :
    part P j = ((P.primeSlice j).prod (haarProb (KF K ι))).map (conj P) := by
  have h := Measure.map_prod_map (P.primeSlice j) (haarProb (KF K ι))
    measurable_subtype_coe measurable_id
  rw [Measure.map_id] at h
  rw [part, conjAvg, mapOrZero_eq_map (by fun_prop), h, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

public instance prob_part : IsProbabilityMeasure (part P j) := by
  rw [part_eq]
  exact (Measure.isProbabilityMeasure_map_iff (cont P).measurable.aemeasurable).mpr inferInstance

public theorem support_part :
    (part P j).support = placeSlice K ι v (primeTimeK (v,j)) := by
  rw [part_eq]
  refine subset_antisymm ?_ ?_
  · refine Measure.support_subset_of_isClosed isCompact_placeSlice.isClosed ?_
    refine (ae_map_iff (cont P).measurable.aemeasurable
      isCompact_placeSlice.isClosed.measurableSet).mpr ?_
    have h : ∀ᵐ a ∂(P.primeSlice j).prod (haarProb (KF K ι)),
        tau P.D a.1 = primeTimeK (v,j) := by
      exact measurePreserving_fst.quasiMeasurePreserving.ae (P.ae_tau_primeSlice j)
    exact h.mono fun a ha => conj_mem_placeSlice ⟨ha,P.pt,P.place,a.1.prop⟩ _
  · intro z hz
    obtain ⟨k,hk⟩ := exists_conj_mem_DF hz P.place
    let d : P.D := ⟨_,hk⟩
    have hd : d ∈ (P.primeSlice j).support := by
      rw [P.support_primeSlice]
      change d.val.1.toAdd = _
      simpa [d] using hz.1
    have e : conj P (d,k⁻¹) = z := by
      unfold conj
      rw [show ((1,(d,k⁻¹).2) : ZF K ι) = (1,k)⁻¹ by simp]
      simp only [d, inv_inv, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]
    rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨V,hV,hVo,hVz⟩ := mem_nhds_iff.mp hU
    refine lt_of_lt_of_le ?_ (measure_mono hV)
    rw [Measure.map_apply (cont P).measurable hVo.measurableSet]
    obtain ⟨A,B,hAo,hBo,hAd,hBk,hs⟩ := isOpen_prod_iff.mp (hVo.preimage (cont P))
      d k⁻¹ (by rw [mem_preimage, e]; exact hVz)
    refine lt_of_lt_of_le ?_ (measure_mono hs)
    rw [Measure.prod_prod]
    rw [Measure.mem_support_iff_forall] at hd
    exact ENNReal.mul_pos (hd _ (hAo.mem_nhds hAd)).ne'
      (hBo.measure_pos _ ⟨_,hBk⟩).ne'

public theorem gal_part [StabProjection K] [SliceHaar K]
    [MeasurableSpace (AbsGal F)] [BorelSpace (AbsGal F)] :
    (part P j).map (ZF.gal K ι) =
      ((WeilDegree.degHaar (LocalWeil v.Comp) (j:ℕ)).prod (haarProb (KF K ι))).map
        (fun a => KF.gal K ι a.2 * P.loc.galMap (LocalWeil.toGalois _ a.1) * (KF.gal K ι a.2)⁻¹) := by
  have h := Measure.map_prod_map (P.primeSlice j) (haarProb (KF K ι))
    (map_continuous P.toWeil).measurable measurable_id
  rw [Measure.map_id, P.map_primeSlice] at h
  rw [part_eq, Measure.map_map (map_continuous (ZF.gal K ι)).measurable (cont P).measurable, h,
      Measure.map_map ((by fun_prop : Continuous _).measurable) (by fun_prop)]
  congr 1
  funext a
  have e (k : KF K ι) : ZF.gal K ι (1,k) = KF.gal K ι k := rfl
  simp [conj,e]

end OAI.NumberTheory.Langlands.FundamentalCurve.Postal
