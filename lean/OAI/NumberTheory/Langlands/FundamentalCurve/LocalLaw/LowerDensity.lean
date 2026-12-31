module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.LocalMeasure
public import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Differentiation on open sets and singular parts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open Set Metric Filter Topology MeasureTheory
open scoped ENNReal

variable {X : Type} [MetricSpace X] [MeasurableSpace X]
variable {μ ν : Measure X} {U V : Set X} {x : X}

/-- Lower density (second measure serves as volume). -/
def low (μ ν : Measure X) (x : X) : ℝ≥0∞ :=
  liminf (fun r => μ (closedBall x r) / ν (closedBall x r)) (𝓝[>] 0)

lemma low_mono {ρ : Measure X} (h : μ ≤ ρ) : low μ ν x ≤ low ρ ν x :=
  liminf_le_liminf (.of_forall fun _ => ENNReal.div_le_div_right (h _) _)

omit [MeasurableSpace X] in
lemma eventually_closedBall {a : ℝ} (n : U ∈ 𝓝 x) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), closedBall x (a*r) ⊆ U := by
  obtain ⟨δ,d,s⟩ := nhds_basis_closedBall.mem_iff.mp n
  have h : Tendsto (fun r => a*r) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id'.tendsto (0:ℝ))).const_mul a
  filter_upwards [h.eventually (ge_mem_nhds d)] with r hr
  exact (closedBall_subset_closedBall hr).trans s

omit [MeasurableSpace X] in
lemma eventually_closedBall' (n : U ∈ 𝓝 x) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), closedBall x r ⊆ U := by
  simpa using eventually_closedBall (a:=1) n

variable [BorelSpace X]

lemma low_restrict (n : V ∈ 𝓝 x) : low (μ.restrict V) ν x = low μ ν x := by
  apply liminf_congr
  filter_upwards [eventually_closedBall' n] with r hr
  rw [Measure.restrict_apply measurableSet_closedBall, inter_eq_self_of_subset_left hr]

lemma low_restrict_of_compl (n : Vᶜ ∈ 𝓝 x) : low (μ.restrict V) ν x = 0 := by
  apply Tendsto.liminf_eq
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_closedBall' n] with r hr
  simp [Measure.restrict_apply measurableSet_closedBall,
    (disjoint_left.mpr (fun _ hx => hr hx)).inter_eq]

variable [SecondCountableTopology X] [HasBesicovitchCovering X]
variable [IsLocallyFiniteMeasure ν]

lemma low_ae [IsLocallyFiniteMeasure μ] :
    low μ ν =ᵐ[ν] μ.rnDeriv ν :=
  (Besicovitch.ae_tendsto_rnDeriv μ ν).mono fun _ e => e.liminf_eq

variable [ProperSpace X]

lemma ac_of_low [ν.IsOpenPosMeasure] [IsLocallyFiniteMeasure μ] (h : ∀ x, low μ ν x < ∞) : μ ≪ ν := by
  refine (withDensity_absolutelyContinuous' (ν.measurable_rnDeriv μ).aemeasurable
    ?_).trans (Measure.absolutelyContinuous_of_le (ν.withDensity_rnDeriv_le μ))
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv ν μ] with x t
  have eq : low μ ν x = (ν.rnDeriv μ x)⁻¹ := by
    apply Tendsto.liminf_eq
    apply t.inv.congr'
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact ENNReal.inv_div (.inr (isCompact_closedBall x r).measure_lt_top.ne)
      (.inr (ν.measure_pos_of_mem_nhds (closedBall_mem_nhds x hr)).ne')
  intro e
  exact (h x).ne (eq.trans (by rw [e, ENNReal.inv_zero]))

lemma LocalOn.ac_of_low [ν.IsOpenPosMeasure] (l : LocalOn U μ) (o : IsOpen U)
    (h : ∀ x ∈ U, low μ ν x < ∞) : μ ≪ ν := by
  have := l.sigmaFinite o
  refine Measure.AbsolutelyContinuous.mk (fun B b z => ?_)
  rw [← l.restrict_eq, Measure.restrict_apply b,
    (b.inter o.measurableSet).measure_eq_iSup_isCompact]
  simp only [ENNReal.iSup_eq_zero]
  intro K s c
  have : IsFiniteMeasure (μ.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact l.fin c (s.trans inter_subset_right)⟩
  have ac : μ.restrict K ≪ ν := LocalLaw.ac_of_low fun x => by
    by_cases hx : x ∈ K
    · exact (low_mono Measure.restrict_le_self).trans_lt (h x (s hx).2)
    · rw [low_restrict_of_compl (c.isClosed.isOpen_compl.mem_nhds hx)]
      exact ENNReal.zero_lt_top
  have := ac z
  rwa [Measure.restrict_apply b, inter_eq_self_of_subset_right (s.trans inter_subset_left)] at this

lemma LocalOn.low_ae (l : LocalOn U μ) (o : IsOpen U) :
    low μ ν =ᵐ[ν.restrict U] μ.rnDeriv ν := by
  have := l.sigmaFinite o
  have := o.locallyCompactSpace
  obtain ⟨K,c,e⟩ := (show IsSigmaCompact U from
    isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance)
  have h (n) : ∀ᵐ x ∂ν, x ∈ K n → low μ ν x = μ.rnDeriv ν x := by
    obtain ⟨V,k,s,t⟩ := exists_compact_between (c n) o (e ▸ subset_iUnion K n)
    have : IsFiniteMeasure (μ.restrict V) := ⟨by rw [Measure.restrict_apply_univ]; exact l.fin k t⟩
    filter_upwards [μ.rnDeriv_restrict ν k.measurableSet, LocalLaw.low_ae (μ:=μ.restrict V) (ν:=ν)]
      with x e₁ e₂ hx
    rw [← low_restrict (mem_interior_iff_mem_nhds.mp (s hx)), e₂, e₁,
      indicator_of_mem (interior_subset (s hx))]
  apply (ae_restrict_iff' o.measurableSet).mpr
  filter_upwards [ae_all_iff.mpr h] with x hx k
  obtain ⟨n,hn⟩ := mem_iUnion.mp (show x ∈ ⋃ n, K n from e.symm ▸ k)
  exact hx n hn

lemma LocalOn.low_measurable (l : LocalOn U μ) (o : IsOpen U) :
    AEMeasurable (low μ ν) (ν.restrict U) :=
  (μ.measurable_rnDeriv ν).aemeasurable.congr (l.low_ae o).symm

lemma LocalOn.low_le (l : LocalOn U μ) (o : IsOpen U) :
    (ν.restrict U).withDensity (low μ ν) ≤ μ := by
  rw [withDensity_congr_ae (l.low_ae o), ← restrict_withDensity o.measurableSet]
  exact Measure.restrict_le_self.trans (μ.withDensity_rnDeriv_le ν)

lemma LocalOn.eq_low [ν.IsOpenPosMeasure] (l : LocalOn U μ) (o : IsOpen U)
    (h : ∀ x ∈ U, low μ ν x < ∞) :
    μ = (ν.restrict U).withDensity (low μ ν) := by
  have := l.sigmaFinite o
  rw [withDensity_congr_ae (l.low_ae o), ← restrict_withDensity o.measurableSet,
    μ.withDensity_rnDeriv_eq ν (l.ac_of_low o h), l.restrict_eq]

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
