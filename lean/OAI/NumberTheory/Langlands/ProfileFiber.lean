module

public import OAI.NumberTheory.Langlands.TimeGroup.Orbit
public import OAI.NumberTheory.Langlands.Profile.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Fiber mass of a profile

For an action of the time group on X and a fixed origin x, integrate a profile
along fibers of the orbit map. Particularly useful for compact orbits.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

open TimeGroup _root_.MeasureTheory Set _root_.Topology
open scoped ENNReal Pointwise

variable (G : Type*) [Group G] [TopologicalSpace G]
  {X : Type*} [TopologicalSpace X] [T2Space X]
  [MulAction (TimeGroup G) X] [ContinuousSMul (TimeGroup G) X]
  (x y : X)

/-- Stabilizer as closed subgroup. -/
def TimeGroup.stab : ClosedSubgroup (TimeGroup G) :=
  ⟨MulAction.stabilizer _ x, isClosed_eq (continuous_id.smul continuous_const) continuous_const⟩

lemma TimeGroup.smul_stab (d : stab G x) : (d : TimeGroup G) • x = x := d.2

namespace Profile

open Analysis.Langlands

variable {G} [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Fiber mass of A with origin x, zero off the orbit. -/
def fiber (A : Profile G) (x y : X) : ℝ :=
  open scoped Classical in
  if h : ∃ z : TimeGroup G, z • x = y then
    ∫ d : stab G x, A (h.choose * d) ∂beta _
  else 0

variable (A B : Profile G) (x y : X)

lemma fiber_nonneg : 0 ≤ A.fiber x y := by
  unfold fiber
  split
  · exact integral_nonneg fun _ => A.nonneg _
  · exact le_rfl

lemma fiber_off (hy : y ∉ MulAction.orbit (TimeGroup G) x) : A.fiber x y = 0 :=
  dite_eq_right hy

variable [SecondCountableTopology G]

lemma fiber_smul (z : TimeGroup G) :
    A.fiber x (z • x) = ∫ d : stab G x, A (z * d) ∂beta _ := by
  let h : ∃ t, t • x = z • x := ⟨z, rfl⟩
  let w : stab G x := ⟨z⁻¹ * h.choose, by
    change _ • x = x
    rw [mul_smul, h.choose_spec, inv_smul_smul]⟩
  rw [fiber, dite_eq_left h, ← integral_mul_left_eq_self (fun d : stab G x => A (z * d)) w]
  simp [w,mul_assoc]

lemma fiber_self : A.fiber x x = ∫ d : stab G x, A d ∂beta _ := by
  simpa using A.fiber_smul x 1

lemma integrable_coset (D : ClosedSubgroup (TimeGroup G)) (z : TimeGroup G) :
    Integrable (fun d : D => A (z * d)) (beta D) :=
  have hc : IsClosed (D : Set (TimeGroup G)) := D.isClosed'
  have he := (Homeomorph.mulLeft z).isClosedEmbedding.comp hc.isClosedEmbedding_subtypeVal
  have hs : IsSignal (fun d : D => A (z*d)) := A.isSignal.comp he.continuous.measurable
    (A.hasCompactSupport.comp_isClosedEmbedding he)
  hs.integrable

lemma ofReal_fiber (z : TimeGroup G) :
    ENNReal.ofReal (A.fiber x (z • x)) = ∫⁻ d : stab G x, ENNReal.ofReal (A (z * d)) ∂beta _ := by
  rw [fiber_smul]
  exact ofReal_integral_eq_lintegral_ofReal (A.integrable_coset ..)
    (.of_forall fun _ => A.nonneg _)

lemma fiber_add : (A+B).fiber x = A.fiber x + B.fiber x := by
  funext y; rw [Pi.add_apply]
  by_cases hy : y ∈ MulAction.orbit (TimeGroup G) x
  · obtain ⟨z,rfl⟩ := hy
    simp_rw [fiber_smul, add_apply]
    exact integral_add (A.integrable_coset ..) (B.integrable_coset ..)
  simp only [fiber_off _ _ _ hy, add_zero]

lemma fiber_mono {A B : Profile G} (h : A ≤ B) : A.fiber x ≤ B.fiber x := by
  obtain ⟨C,rfl⟩ := exists_add_of_le h
  rw [fiber_add]
  exact le_add_of_nonneg_right (C.fiber_nonneg x)


lemma fiber_support :
    Function.support (A.fiber x) ⊆ (· • x) '' (Function.support A) := by
  intro y hy
  by_cases hyn : y ∈ MulAction.orbit (TimeGroup G) x
  · obtain ⟨z,rfl⟩ := hyn
    by_contra hn
    have h (d : stab G x) : A (z * d) = 0 := by
      by_contra h
      exact hn ⟨_,h,by dsimp; rw [mul_smul, smul_stab]⟩
    exact hy (by simp [fiber_smul,h])
  exact (hy (A.fiber_off x y hyn)).elim

lemma fiber_hasCompactSupport : HasCompactSupport (A.fiber x) :=
  .of_support_subset_isCompact
    (A.hasCompactSupport.image (continuous_id'.smul continuous_const))
    ((A.fiber_support x).trans (image_mono (subset_tsupport _)))

lemma fiber_bdd : ∃ C : ℝ, ∀ y, ‖A.fiber x y‖ ≤ C := by
  obtain ⟨C,hC,hA⟩ := A.isSignal.bdd_pos
  have hc : IsClosed (stab G x : Set (TimeGroup G)) := (stab G x).isClosed'
  let K := (Subtype.val : stab G x → _) ⁻¹' ((tsupport A)⁻¹ * tsupport A)
  have hK : IsCompact K := hc.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage
    (A.hasCompactSupport.inv.mul A.hasCompactSupport)
  refine ⟨C * (beta (stab G x)).real K, fun y => ?_⟩
  by_cases hy : A.fiber x y = 0
  · rw [hy,norm_zero]
    positivity
  obtain ⟨z,hz,rfl⟩ := A.fiber_support x hy
  rw [fiber_smul, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)]
  · exact norm_setIntegral_le_of_norm_le_const hK.measure_lt_top (fun _ _ => hA _)
  intro d hd
  by_contra hn
  exact hd ⟨z⁻¹, by simpa using subset_tsupport _ hz, _, subset_tsupport _ hn, inv_mul_cancel_left ..⟩

variable [T2Space G]

section
variable [MeasurableSpace X] [BorelSpace X]

lemma fiber_measurable : Measurable (A.fiber x) := by
  let f (z : TimeGroup G) := z • x
  have hf : Continuous f := continuous_id'.smul continuous_const
  have hr : MeasurableSet (range f) := by
    obtain ⟨K,hK,he⟩ := isSigmaCompact_range hf
    rw [← he]
    exact .iUnion fun n => (hK n).measurableSet
  let g := rangeFactorization f
  let m (y : range f) := A.fiber x y
  have hg : Continuous g := hf.subtype_mk _
  have hz : Measurable (m ∘ g) := by
    change Measurable fun z : TimeGroup G => A.fiber x (z • x)
    simp_rw [fiber_smul]
    exact (A.measurable.comp (measurable_fst.mul
      (measurable_subtype_coe.comp measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable
  have ha {s : Set ℝ} (hs : MeasurableSet s) : AnalyticSet (m ⁻¹' s) := by
    have : PolishSpace (TimeGroup G) := by
      let := TopologicalSpace.metrizableSpaceMetric G
      exact inferInstanceAs (PolishSpace (ℝ × G))
    have := (hz hs).analyticSet.image_of_continuous hg
    rw [preimage_comp, (show Function.Surjective g from rangeFactorization_surjective).image_preimage] at this
    exact this
  refine measurable_of_restrict_of_restrict_compl hr
    (fun _ hs => (ha hs).measurableSet_of_compl (ha hs.compl)) ?_
  rw [show (range f)ᶜ.domRestrict (A.fiber x) = fun _ => 0 from funext fun y => A.fiber_off _ _ y.prop]
  exact measurable_const

lemma fiber_isSignal : IsSignal (A.fiber x) :=
  ⟨A.fiber_measurable _, A.fiber_hasCompactSupport _, A.fiber_bdd _⟩

lemma fiber_integral {p : ℝ} (hp : HasPeriod (stab G x) p)
    {μ : Measure X} [IsProbabilityMeasure μ] [SMulInvariantMeasure (TimeGroup G) X μ]
    (hae : ∀ᵐ y ∂μ, y ∈ MulAction.orbit (TimeGroup G) x) :
    ∫ y, A.fiber x y ∂μ = A.mass := by
  rw [mass, integral_eq_lintegral_of_nonneg_ae (.of_forall (A.fiber_nonneg _))
        (A.fiber_measurable _).aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (.of_forall A.nonneg) A.measurable.aestronglyMeasurable,
      hp.orbit_disintegration x hae (A.fiber_measurable x).ennreal_ofReal A.measurable.ennreal_ofReal
        (A.ofReal_fiber _)]

omit [T2Space G] in
lemma fiber_restrict {s : Set X} (hs : MeasurableSet s) :
    (A.restrict (hs.preimage (show Measurable (fun z : TimeGroup G => z • x) by fun_prop))).fiber x =
      s.indicator (A.fiber x) := by
  funext y
  by_cases hy : y ∈ MulAction.orbit (TimeGroup G) x
  · obtain ⟨z,rfl⟩ := hy
    rw [fiber_smul, coe_restrict]
    by_cases hz : z • x ∈ s <;> simp [indicator, mul_smul, smul_stab, hz, fiber_smul]
  · simp [indicator, fiber_off _ _ _ hy]
end

lemma fiber_right {p : ℝ} (hp : HasPeriod (stab G x) p) (z : TimeGroup G) :
    (A.right z).fiber x = A.fiber (z • x) := by
  funext y
  by_cases hy : y ∈ MulAction.orbit (TimeGroup G) (z • x)
  · obtain ⟨w,rfl⟩ := hy
    dsimp
    rw [A.fiber_smul, ← mul_smul, fiber_smul]
    let q : stab G x →ₜ* stab G (z • x) :=
      { toFun := fun d => ⟨z*d*z⁻¹, by
          change _ • (z • x) = _
          rw [mul_smul, inv_smul_smul, mul_smul, smul_stab]⟩
        map_one' := by apply Subtype.ext; simp
        map_mul' := by intro; intros; apply Subtype.ext; simp [mul_assoc]
        continuous_toFun := by fun_prop }
    have hq : Function.Surjective q := by
      intro d
      refine ⟨⟨z⁻¹*d*z, by
        change _ • x = _
        rw [mul_smul, mul_smul, smul_stab, inv_smul_smul]⟩, ?_⟩
      apply Subtype.ext
      change z*(z⁻¹*d*z)*z⁻¹ = _
      simp [mul_assoc]
    have ht (d) : tau _ (q d) = tau _ d := by
      change z.1.toAdd + tau _ d + -z.1.toAdd = _
      abel
    rw [← (beta_preserving q hq ht hp).map_eq,
      integral_map (show Measurable q from q.continuous.measurable).aemeasurable]
    · apply integral_congr_ae; exact .of_forall fun d => by
        change A (w * z * d * z⁻¹) = A (w * (z*d*z⁻¹))
        simp [mul_assoc]
    · exact (A.measurable.comp (measurable_const.mul measurable_subtype_coe)).aestronglyMeasurable
  · rw [fiber_off _ _ _ hy, fiber_off]
    rintro ⟨w,rfl⟩
    exact hy ⟨w*z⁻¹, by simp [mul_smul]⟩

lemma fiber_smul_continuous (hA : Continuous A) :
    Continuous (fun z : TimeGroup G => A.fiber x (z • x)) := by
  rw [continuous_iff_continuousAt]
  simp_rw [fiber_smul]
  intro z
  obtain ⟨U,hU,hz⟩ := exists_compact_mem_nhds z
  let K := (Subtype.val : stab G x → _) ⁻¹' (U⁻¹ * tsupport A)
  have hc : IsClosed (stab G x : Set (TimeGroup G)) := (stab G x).isClosed'
  have hK : IsCompact K := hc.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage
    (hU.inv.mul A.hasCompactSupport)
  obtain ⟨C,hC⟩ := A.bdd
  apply continuousAt_of_dominated (bound := K.indicator fun _ => C)
  · exact .of_forall fun _ => (A.integrable_coset ..).1
  · filter_upwards [hz] with z hz
    apply Filter.Eventually.of_forall; intro d
    by_cases hd : d ∈ K
    · simpa only [indicator_of_mem hd] using hC _
    · have : A (z * d) = 0 := by
        by_contra hn
        exact hd ⟨z⁻¹, by simpa, _, subset_tsupport _ hn, inv_mul_cancel_left ..⟩
      simp [this,hd]
  · exact (IsSignal.indicator_const C hK.measurableSet hK.closure).integrable
  · exact .of_forall fun _ => (hA.comp (by fun_prop)).continuousAt

lemma fiber_continuousOn {p : ℝ} (hp : HasPeriod (stab G x) p) (hA : Continuous A) :
    ContinuousOn (A.fiber x) (MulAction.orbit (TimeGroup G) x) := by
  let K : Set (TimeGroup G) := {z | z.1.toAdd ∈ Icc 0 (span (stab G x))}
  have hK : IsCompact K :=
    (show IsProperMap (fun z : TimeGroup G => z.1.toAdd) from
      isProperMap_fst_of_compactSpace).isCompact_preimage isCompact_Icc
  have := isCompact_iff_compactSpace.mp hK
  let q (z : K) : MulAction.orbit (TimeGroup G) x := ⟨z.1 • x, ⟨_,rfl⟩⟩
  have hq : Continuous q := (continuous_subtype_val.smul continuous_const).subtype_mk _
  have hs : Function.Surjective q := by
    rintro ⟨_,z,rfl⟩
    have : ∃ d : stab G x, z * d ∈ K := by
      by_contra! hn
      have ht (d : stab G x) : tile (stab G x) (z * d) = 0 :=
        indicator_of_notMem (fun h => hn d (Ico_subset_Icc_self h)) _
      simpa only [ht,lintegral_zero,zero_ne_one] using hp.fiber_tile z
    obtain ⟨d,hd⟩ := this
    exact ⟨⟨_,hd⟩, Subtype.ext (by simp [q,mul_smul,smul_stab])⟩
  rw [continuousOn_iff_continuous_domRestrict,
    (hq.isClosedMap.isQuotientMap hq hs).continuous_iff]
  exact (A.fiber_smul_continuous x hA).comp continuous_subtype_val

end OAI.NumberTheory.Langlands.Profile
