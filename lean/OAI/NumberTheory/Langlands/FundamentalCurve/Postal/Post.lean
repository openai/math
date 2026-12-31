module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Postal
import OAI.NumberTheory.Langlands.FundamentalCurve.Postal.ClassUnique
import OAI.NumberTheory.Langlands.Proportion
import OAI.NumberTheory.Langlands.PointRestrict

/-! The conditional prime law is uniform on its class. -/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Postal

open MeasureTheory.Langlands

open _root_.MeasureTheory TimeGroup _root_.Filter _root_.Topology Set
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G]
    (f : K →ₜ* G)
    {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

public instance cond_prob (v : FinPlace F) :
    IsProbabilityMeasure (conditioned K ι v) := by
  constructor
  unfold conditioned
  dsimp only
  rw [Measure.smul_apply, Measure.restrict_apply_univ, placeMeasure_weight, smul_eq_mul,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (Place.weight_pos _)).ne' ENNReal.ofReal_ne_top]

variable {ι} {v : FinPlace F}

theorem cond_inv (z : ZF K ι) :
    (conditioned K ι v).map (ZF.subtype K ι z • ·) = conditioned K ι v := by
  let a (x : PlacePt K) := ZF.subtype K ι z • x
  let S := placeFiber K ι v
  have h : a ⁻¹' S = S := by ext; simp [a,S,PlacePt.place_smul]
  have m := measurePreserving_smul (μ := placeMeasure K) (ZF.subtype K ι z)
  have r : ((placeMeasure K).restrict S).map a = (placeMeasure K).restrict S := by
    nth_rw 1 [← h]
    exact (m.restrict_preimage (measurableSet_placeFiber K ι v)).map_eq
  unfold conditioned
  dsimp only
  rw [Measure.map_smul _ m.measurable.aemeasurable, r]

omit [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] in
public theorem rat {x : PlacePt K} (hx : x ∈ placeFiber K ι v) :
    x.rational = FinPlace.ratEquiv.symm v.p := by
  rw [← x.restrict_rational ι, (mem_placeFiber ..).mp hx,
      Place.restrict_finite, v.restrict_rat]

omit [SecondCountableTopology K] in
theorem cond_ae : ∀ᵐ x ∂conditioned K ι v, x ∈ placeFiber K ι v := by
  unfold conditioned
  rw [ae_iff]
  dsimp only
  rw [Measure.smul_apply, ae_iff.mp (ae_restrict_mem (measurableSet_placeFiber K ι v)), smul_zero]

omit [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
    [MeasurableSpace G] [BorelSpace G] [IsCompactLie G] in
public theorem motion_cont {p} (hg : Good f p) :
    ContinuousOn (motion f) (placeFiber K (.id ℚ) (FinPlace.ratEquiv.symm p)) :=
  goodPrime.continuousOn_displacement hg

omit [SecondCountableTopology K] in
theorem ae_motion (hg : Good f v.p) (j : ℕ) :
    AEMeasurable (fun x => motion f x ^ j) (conditioned K ι v) := by
  have hc : ContinuousOn (fun x => motion f x ^ j) (placeFiber K ι v) :=
    ((motion_cont f hg).mono (fun _ hx => rat hx)).pow _
  rw [← Measure.restrict_eq_self_of_ae_mem cond_ae]
  exact hc.aemeasurable (measurableSet_placeFiber ..)

omit [SecondCountableTopology K] in
public theorem post_eq_map (hg : Good f v.p) (j : ℕ+) :
    post f ι v j = (conditioned K ι v).map (fun x => motion f x ^ (j:ℕ)) :=
  mapOrZero_eq_map (ae_motion f hg _)

variable (ι) in
public theorem post_prob (hg : Good f v.p) (j) :
    IsProbabilityMeasure (post f ι v j) := by
  rw [post_eq_map f hg]
  exact (Measure.isProbabilityMeasure_map_iff (ae_motion f hg _)).mpr inferInstance

omit [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
    [MeasurableSpace G] [BorelSpace G] [IsCompactLie G] in
theorem covary (hg : Good f v.p) (j : ℕ) (z : ZF K ι)
    {x} (hx : x ∈ placeFiber K ι v) :
    motion f (ZF.subtype K ι z • x) ^ j = f z.2 * motion f x ^ j * (f z.2)⁻¹ := by
  rw [motion, goodPrime.displacement_smul hg (rat hx), conj_pow]
  rfl

public theorem single_class (hg : Good f v.p) (j : ℕ+) (x) (hx : x ∈ placeFiber K ι v) :
    post f ι v j = classLaw f ι (motion f x ^ (j:ℕ)) := by
  have := post_prob f ι hg j
  apply class_unique
  · intro k
    rw [post_eq_map f hg]
    let a (y : PlacePt K) := ZF.subtype K ι (1,k) • y
    have ha : Measurable a := (continuous_const.smul continuous_id).measurable
    let b (y : PlacePt K) := motion f y ^ (j:ℕ)
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) (ae_motion f hg _)]
    have eq : (conditioned K ι v).map (b ∘ a) = (conditioned K ι v).map b := by
      have hb : AEMeasurable b ((conditioned K ι v).map a) := by
        rw [cond_inv]
        exact ae_motion f hg _
      rw [← AEMeasurable.map_map_of_aemeasurable hb ha.aemeasurable, cond_inv]
    refine (Measure.map_congr ?_).trans eq
    exact cond_ae.mono fun y hy => (covary f hg _ (1,k) hy).symm
  · rw [post_eq_map f hg]
    have hm : MeasurableSet (classOf f ι (motion f x ^ (j:ℕ))) :=
      (isCompact_range (by fun_prop)).isClosed.measurableSet
    refine (ae_map_iff (ae_motion f hg _) hm).mpr (cond_ae.mono fun y hy => ?_)
    obtain ⟨z,rfl⟩ := (x.place_eq_place ι y).mp
      (((mem_placeFiber ..).mp hx).trans ((mem_placeFiber ..).mp hy).symm)
    exact ⟨z.2, (covary f hg _ z hx).symm⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Postal
