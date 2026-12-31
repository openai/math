module

public import OAI.NumberTheory.Langlands.ContactAverage
public import OAI.NumberTheory.Langlands.MotionMeasure
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Contact measurability and averaging over place points. -/

namespace OAI.NumberTheory.Langlands.PlacePt

open MeasureTheory.Langlands

open _root_.MeasureTheory Set
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

omit [HasContact K] in
public lemma measurable_of_orbit {Y : Type*} [MeasurableSpace Y] {f : PlacePt K → Y}
    (h : ∀ x, Measurable (fun z : TimeGroup K => f (z • x))) : Measurable f := by
  intro s hs
  have hu : ⋃ v, placeFiber K (.id ℚ) v = univ :=
    eq_univ_of_forall (fun x => mem_iUnion.mpr ⟨_,rfl⟩)
  rw [← inter_univ (f ⁻¹' s), ← hu, inter_iUnion]
  refine MeasurableSet.iUnion fun v => ?_
  obtain ⟨x,hx⟩ := place_surjective K (.id ℚ) v
  let o := fun z : TimeGroup K => z • x
  have he : range o = placeFiber K (.id ℚ) v := by
    subst v
    ext y
    exact (x.rational_eq y).symm.trans eq_comm
  have ho : Measurable o := by unfold o; fun_prop
  have : PolishSpace (Multiplicative ℝ) := inferInstanceAs (PolishSpace ℝ)
  have : PolishSpace K := by
    let := TopologicalSpace.metrizableSpaceMetric K
    infer_instance
  rw [← he, ← ho.measurableSet_preimage_iff_inter_range
      (he.symm ▸ measurableSet_placeFiber ..)]
  exact h x hs

public lemma measurable_lintegral_contact
    {f : PlacePt K → TimeGroup K → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun x => ∫⁻ z, f x z ∂(x.contact)) := by
  have hm (x) : Measurable (f x) := hf.comp (measurable_const.prodMk measurable_id)
  apply measurable_of_orbit
  intro x
  have hc (z : TimeGroup K) : Measurable (fun y => z*y*z⁻¹) := by fun_prop
  simp_rw [contact_smul, lintegral_map (hm _) (hc _)]
  exact Measurable.lintegral_prod_right
    (hf.comp (show Measurable (fun p : TimeGroup K × TimeGroup K => (p.1 • x, p.1*p.2*p.1⁻¹)) by fun_prop))

public lemma measurable_contact_apply {s} (hs : MeasurableSet s) :
    Measurable (fun x : PlacePt K => x.contact s) := by
  simp_rw [← lintegral_indicator_one hs]
  exact measurable_lintegral_contact ((measurable_const.indicator hs).comp measurable_snd)

public lemma measurable_contact : Measurable (contact (K := K)) :=
  Measure.measurable_of_measurable_coe _ fun _ => measurable_contact_apply

public lemma lintegral_contactAt (v : Place ℚ)
    {f : TimeGroup K → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂contactAt K v = ∫⁻ x, ∫⁻ z, f z ∂x.contact ∂placeProb K v := by
  let F := fun x : PlacePt K => ∫⁻ z, f z ∂x.contact
  have hm : Measurable F := measurable_lintegral_contact (hf.comp measurable_snd)
  let i := fun g : K => ((1,g) : TimeGroup K)
  calc
    _ = ∫⁻ _x, ∫⁻ z, f z ∂contactAt K v ∂placeProb K v := by simp
    _ = ∫⁻ x, ∫⁻ g, F (i g • x) ∂haarProb K ∂placeProb K v := by
      refine lintegral_congr_ae ?_
      filter_upwards [placeProb_ae K v] with x hx
      rw [← hx, ← contactAvg_eq, contactAvg, TimeGroup.lintegral_conjAvg_tilt _ hf]
      refine lintegral_congr fun g => ?_
      rw [show F _ = ∫⁻ z, f z ∂((i g • x).contact) from rfl,
          contact_smul, lintegral_map hf (by fun_prop)]
    _ = ∫⁻ _g, ∫⁻ x, F x ∂placeProb K v ∂haarProb K := by
      rw [lintegral_lintegral_swap]
      · exact lintegral_congr fun g => (measurePreserving_smul _ _).lintegral_comp hm
      · exact (hm.comp (show Measurable
          (fun p : PlacePt K × K => i p.2 • p.1) by unfold i; fun_prop)).aemeasurable
    _ = _ := by simp [F]

end OAI.NumberTheory.Langlands.PlacePt
