module

public import OAI.NumberTheory.Langlands.Profile.Crossing
public import OAI.NumberTheory.Langlands.Profile.Tightening
public import OAI.NumberTheory.Langlands.FiniteOffOne
import OAI.NumberTheory.Langlands.Profile.InteractionLemmas
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Interaction limits as covers shrink, or along tightenings. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.Profile

open Filter Function TimeGroup _root_.MeasureTheory Set Topology TopologicalSpace
open scoped NNReal ENNReal

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [T2Space G]

omit [T2Space G] [BorelSpace G] in
lemma fee_lt_top [Group G] {μ : Measure (TimeGroup G)}
    (hf : FiniteOffOne μ) {A : Profile G} (ha : 1 ∉ tsupport A) :
    A.fee μ < ∞ := by
  rw [← integrable_iff_fee, ← integrableOn_iff_integrable_of_support_subset (subset_closure : _ ⊆ tsupport A)]
  have : IsFiniteMeasure (μ.restrict (tsupport A)) :=
    isFiniteMeasure_restrict.mpr (hf.lt_top A.hasCompactSupport ha).ne
  change Integrable A (μ.restrict (tsupport A))
  obtain ⟨C,hC⟩ := A.bdd
  exact Integrable.of_bound A.measurable.aestronglyMeasurable C (.of_forall hC)

variable [CompactSpace G] [Group G] [IsTopologicalGroup G] [SecondCountableTopology G]
  {A B : Profile G} {F G' : ℕ → Profile G}

omit [T2Space G] in
lemma tendsto_interaction_of_dominated
    (ha : ∀ᵐ x ∂kappa G, Tendsto (fun n => F n x) atTop (𝓝 (A x)))
    (hb : ∀ᵐ x ∂kappa G, Tendsto (fun n => G' n x) atTop (𝓝 (B x)))
    {U V : Profile G} (hU : ∀ᶠ n in atTop, F n ≤ U) (hV : ∀ᶠ n in atTop, G' n ≤ V)
    (z : TimeGroup G) :
    Tendsto (fun n => (F n).interaction (G' n) z) atTop (𝓝 (A.interaction B z)) := by
  unfold interaction
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun n => (integrable_interaction_row ..).aestronglyMeasurable)
      ?_ (integrable_interaction_row U V z) ?_
  · filter_upwards [hU,hV] with n hu hv
    refine .of_forall fun a => ?_
    simp only [norm_mul, norm_apply, Real.norm_of_nonneg (scale_pos _).le]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hu _) (scale_pos _).le) (hv _)
      (nonneg_apply ..) (mul_nonneg (nonneg_apply ..) (scale_pos _).le)
  · filter_upwards [ha,(measurePreserving_mul_right _ z).quasiMeasurePreserving.ae hb] with a h h'
    exact (h.mul_const _).mul h'

omit [T2Space G] in
lemma Tightening.tendsto_crossing {u : ℕ → ℝ≥0} (ha : Tightening A (kappa G) u F)
    (hb : Tightening B (kappa G) u G') (μ : Measure (TimeGroup G)) :
    Tendsto (fun n => ((F n).crossing (G' n)).fee μ)
      atTop (𝓝 ((A.crossing B).fee μ)) :=
  tendsto_fee_mono (fun _ _ hn => interaction_mono (ha.mono hn) (hb.mono hn))
    (.of_forall fun z => tendsto_interaction_of_dominated ha.limit hb.limit
      (.of_forall ha.le) (.of_forall hb.le) z)

lemma StrictCover.tendsto_crossing {P} {S T}
    (hs : StrictCover P S F) (ht : StrictCover P T G')
    {μ : Measure (TimeGroup G)} (hf : FiniteOffOne μ)
    {m} (hd : Disjoint (tsupport (F m)) (tsupport (G' m))) :
    Tendsto (fun n => ((F n).crossing (G' n)).fee μ)
      atTop (𝓝 ((hs.roof.profile.crossing ht.roof.profile).fee μ)) := by
  have hfin : ((F m).crossing (G' m)).fee μ < ∞ :=
    fee_lt_top hf (one_notMem_tsupport_interaction _ _ hd)
  refine tendsto_lintegral_filter_of_dominated_convergence' _
    (.of_forall fun n => (measurable _).ennreal_ofReal.aemeasurable) ?_ hfin.ne ?_
  · filter_upwards [hs.eventually_le m, ht.eventually_le m] with n hF hG
    exact .of_forall fun z => ENNReal.ofReal_le_ofReal (interaction_mono hF hG z)
  · exact .of_forall fun z => ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_interaction_of_dominated (.of_forall hs.pointwise) (.of_forall ht.pointwise)
        (hs.eventually_le m) (ht.eventually_le m) z)

end OAI.NumberTheory.Langlands.Profile
