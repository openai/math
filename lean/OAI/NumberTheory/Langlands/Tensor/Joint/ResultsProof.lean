module

public import OAI.NumberTheory.Langlands.Tensor.Joint.ResultsDefs
import OAI.NumberTheory.Langlands.Tensor.Joint.Stage
import OAI.NumberTheory.Langlands.MeanLimit
import OAI.NumberTheory.Langlands.Mean.RMK

/-! Compactness by an ultralimit of means, then RMK. -/

noncomputable section
public section

namespace OAI.NumberTheory.Langlands.Tensor.Joint

open Finset _root_.NumberField MeasureTheory
open scoped Classical BigOperators


open Filter Topology

variable {X A : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [Field A] [CharZero A] [IsAlgClosure ℚ A] {H : Price X A}

private theorem means [WidthAPI] (h : H.IsAdelic .all (translations X)) :
    ∃ m, ∀ {K : Type} [Field K] [NumberField K] (j : K →+* A), Good H j m := by
  -- As in ../TowerProof: exhaustion by finite subsets.
  let E (i : Finset A) := IntermediateField.adjoin ℚ (i : Set A)
  have num (i : Finset A) : NumberField (E i) := by
    have : FiniteDimensional ℚ (E i) :=
      IntermediateField.finiteDimensional_adjoin
        (S := (i : Set A)) (fun x _ => Algebra.IsIntegral.isIntegral x)
    exact {}
  choose m stage using fun i => stage h (E i).val.toRingHom
  let u : Ultrafilter (Finset A) := Ultrafilter.of atTop
  let n p := Mean.lim u (fun i => m i p)
  have lim (p) {f} (hf : Continuous f) :
      Tendsto (fun i => m i p f) (u : Filter _) (𝓝 (n p f)) :=
    Mean.tendsto_lim _ _ (isCompact_range hf).isBounded
  refine ⟨n,?_⟩
  intro K _ _ j
  have good : ∀ᶠ i in (u : Filter (Finset A)), Good H j (m i) := by
    apply Eventually.filter_mono (Ultrafilter.of_le _)
    obtain ⟨x,hx⟩ := Field.exists_primitive_element ℚ K
    filter_upwards [eventually_ge_atTop ({j x} : Finset A)] with i hi
    have sub : ⊤ ≤ (E i).comap j.toRatAlgHom := by
      rw [← hx, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact IntermediateField.subset_adjoin ℚ _ (hi (mem_singleton_self (j x)))
    let k : K →+* E i :=
      j.codRestrict (E i) (fun y => sub (show y ∈ (⊤ : IntermediateField ℚ K) from trivial))
    have eq : j = (E i).val.toRingHom.comp k := RingHom.ext (fun _ => rfl)
    rw [eq]
    exact stage i k
  constructor
  · intro p v hp
    exact tendsto_nhds_unique_of_eventuallyEq
      (lim p ((clopen j v).continuous_indicator continuous_const)) tendsto_const_nhds
      (good.mono (fun i hi => hi.marginal p v hp))
  intro α _ F t ht hint r hr
  have hc p := continuous_loss (p := p) H hr F (post_ne j ht)
  constructor
  · intro p
    exact tendsto_nhds_unique_of_eventuallyEq
      (lim p (continuous_const.min (hc p))) tendsto_const_nhds
      (good.mono (fun i hi => (hi.budget F t ht hint r hr).1 p))
  · intro s
    exact le_of_tendsto (tendsto_finsetSum s (fun p _ => lim p (hc p)))
      (good.mono (fun i hi => (hi.budget F t ht hint r hr).2 s))

private theorem nonneg {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] {f : Y → ℝ} (hc : Continuous f)
    (h : ∫ y, min 0 (f y) ∂μ = 0) :
    0 ≤ ∫ y, f y ∂μ ∧ ∀ y ∈ μ.support, 0 ≤ f y := by
  let g y := -(min 0 (f y))
  have i : Integrable g μ :=
    (continuous_const.min hc).neg.integrable_of_hasCompactSupport (.of_compactSpace _)
  have ae : ∀ᵐ y ∂μ, 0 ≤ f y := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg
      (fun _ => neg_nonneg.mpr (min_le_left ..)) i).mp
        (by rw [integral_neg,h,neg_zero])] with y hy
    exact (min_le_right ..).trans' (neg_eq_zero.mp hy).ge
  exact ⟨integral_nonneg_of_ae ae, fun _ hy =>
    Measure.support_subset_of_isClosed (isClosed_le continuous_const hc) ae hy⟩

set_option backward.isDefEq.respectTransparency.types false in
private theorem comparison [WidthAPI] (h : H.IsAdelic .all (translations X)) :
    ∃ μ, Comparison H μ := by
  obtain ⟨m,good⟩ := means h
  choose μ prob reg agree using fun p => (m p).exists_regular
  refine ⟨fun p => ⟨μ p, prob p⟩, ?_, ?_⟩
  · intro p
    refine ⟨inferInstance, reg p, ?_, fun j => induces j, ?_⟩
    · intro s
      obtain ⟨τ,a,b,c,law⟩ := basic s
      exact ⟨τ,a,b,c,law.gaussianLaw c,fun r hr =>
        (scaled law hr).gaussianLaw (by rw [Tariff.times_side,c,mul_zero])⟩
    · intro K _ _ j v hp
      have hc := clopen (X := X) (p := p) j v
      refine ⟨hc, (integral_indicator_one hc.isClosed.measurableSet).symm.trans ?_⟩
      exact (agree p _ (hc.continuous_indicator continuous_const)).trans
        ((good j).marginal p v hp)
  · intro K _ _ j α _ F t ht hint r hr
    obtain ⟨zero,le⟩ := (good j).budget F t ht hint r hr
    have hc p := continuous_loss (p := p) H hr F (post_ne j ht)
    have nn p := nonneg (μ p) (hc p)
      ((agree p _ (continuous_const.min (hc p))).trans (zero p))
    constructor
    · exact fun p => ⟨(hc p).integrable_of_hasCompactSupport (.of_compactSpace _),
        fun s hs => (loss_nonneg h.toMetricLaw hr _ (post_ne j ht) s).mp ((nn p).2 s hs)⟩
    · let f p := ∫ s, loss H r F (j ∘ t) s ∂(μ p)
      have bound u : ∑ p ∈ u, f p ≤ r * ceilingArch t := by
        apply le_trans _ (le u)
        exact sum_le_sum (fun p _ => (agree p _ (hc p)).le)
      have hs := (summable_of_sum_le (fun p => (nn p).1) bound).hasSum
      exact ⟨_, le_of_tendsto' hs bound, hs⟩

theorem of_euclidean [WidthAPI] (h : EuclideanAdelic) : Target := by
  intro X _ _ _ A _ _ _
  obtain ⟨H,hh⟩ := h X A
  obtain ⟨μ,comp⟩ := comparison hh
  exact ⟨H,μ,hh.toMetricLaw.gaussianLaw rfl,hh.homogeneous,hh.invariant,comp⟩

end OAI.NumberTheory.Langlands.Tensor.Joint
