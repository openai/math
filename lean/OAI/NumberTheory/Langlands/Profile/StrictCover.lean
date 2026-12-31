module

public import OAI.NumberTheory.Langlands.Profile.ShadowCover
public import OAI.NumberTheory.Langlands.Profile.Fee
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Shrinking strict covers

Continuity of lengths and fees on approach to closed "roofs" from above.
Also "fills roofs": a family of tests rich enough to do this.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Profile

open Set Topology Filter _root_.MeasureTheory TimeGroup TopologicalSpace

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G]
  {S : Set (TimeGroup G × ℝ)}

/-- Approximation of compact nonnegative downward sets from above. -/
structure StrictCover (P : Profile G → Prop)
    (S : Set (TimeGroup G × ℝ)) (A : ℕ → Profile G) : Prop where
  roof : IsRoof S
  covers : ∀ n, (A n).Covers S
  shrinks : ShrinksTo (fun n => (A n).shadow) atTop S
  lsc : ∀ n, LowerSemicontinuous (A n)
  good : ∀ n, P (A n)

/-- A core P of profiles rich enough to approximate all roofs from above. -/
def FillsRoofs (P : Profile G → Prop) : Prop :=
  ∀ ⦃S⦄, IsRoof S → ∃ A, StrictCover P S A

variable [T2Space G] [BorelSpace G]

namespace IsRoof

variable (hS : IsRoof S)

def profile : Profile G where
  toFun := roof S
  nonneg := hS.roof_nonneg
  isSignal := by
    refine ⟨hS.usc_roof.measurable, ?_, ?_⟩
    · apply HasCompactSupport.of_support_subset_isCompact (hS.compact.image continuous_fst)
      intro x hx
      exact ⟨_, hS.roof_mem ((hS.roof_nonneg x).lt_of_ne hx.symm), rfl⟩
    · obtain ⟨c,hc⟩ := (hS.compact.image continuous_snd).bddAbove
      refine ⟨max c 0, fun x => ?_⟩
      rw [Real.norm_of_nonneg (hS.roof_nonneg x)]
      rcases lt_or_ge 0 (roof S x) with h|h
      · exact le_max_of_le_left (hc ⟨_, hS.roof_mem h, rfl⟩)
      · exact le_max_of_le_right h

lemma profile_le (A : Profile G) :
    hS.profile ≤ A ↔ ∀ p ∈ S, p.2 ≤ A p.1 :=
  ⟨fun h _ hp => (hS.le_roof hp).trans (h _),
    fun h x => if hx : 0 < roof S x then h _ (hS.roof_mem hx)
      else (not_lt.mp hx).trans (A.nonneg _)⟩

lemma tsupport_profile : tsupport hS.profile ⊆ Prod.fst '' S :=
  closure_minimal (fun x hx => ⟨_, hS.roof_mem ((hS.roof_nonneg x).lt_of_ne hx.symm),rfl⟩)
    (hS.compact.image continuous_fst).isClosed

lemma le_of_covers {A : Profile G} (h : A.Covers S) : hS.profile ≤ A :=
  (hS.profile_le A).mpr (fun _ hp => (h _ hp).le)

end IsRoof

lemma StrictCover.le {P} {A : ℕ → Profile G} (h : StrictCover P S A) (n) :
    h.roof.profile ≤ A n :=
  h.roof.le_of_covers (h.covers _)

variable [CompactSpace G] {P : Profile G → Prop}

omit [BorelSpace G] in
lemma FillsRoofs.of_exists_cover [SecondCountableTopology G]
    (h : ∀ S U, IsRoof S → IsOpen U → S ⊆ U →
      ∃ A : Profile G, LowerSemicontinuous A ∧ P A ∧ A.Covers S ∧ A.shadow ⊆ U) :
    FillsRoofs P := by
  intro S hs
  let : MetricSpace (TimeGroup G × ℝ) := TopologicalSpace.metrizableSpaceMetric _
  obtain ⟨u, -, hu, hu'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose A hl hp hc hv using fun n =>
    h _ _ hs Metric.isOpen_thickening (Metric.self_subset_thickening (hu n) S)
  refine ⟨A,hs,hc,?_,hl,hp⟩
  intro U ho hsub
  obtain ⟨δ, hp, hd⟩ := hs.compact.exists_thickening_subset_open ho hsub
  filter_upwards [hu'.eventually_le_const hp] with n hn
  exact (hv n).trans ((Metric.thickening_mono hn S).trans hd)

lemma fillsRoofs_continuous [SecondCountableTopology G] :
    FillsRoofs (fun A : Profile G => Continuous A) := by
  intro S hS
  obtain ⟨A, hc, hcov, hshr⟩ := hS.shrinksTo
  exact ⟨A,hS,hcov,hshr,fun n => (hc n).lowerSemicontinuous,hc⟩

namespace StrictCover

variable {A : ℕ → Profile G} (h : StrictCover P S A)

omit [CompactSpace G] in
lemma pointwise (x : TimeGroup G) :
    Tendsto (fun n => A n x) atTop (𝓝 (h.roof.profile x)) :=
  h.shrinks.tendsto_eval (.of_forall h.covers) h.roof x

include h

omit [T2Space G] [BorelSpace G] [CompactSpace G] in
lemma eventually_covers {B : Profile G} (hc : LowerSemicontinuous B) (hcov : B.Covers S) :
    ∀ᶠ n in atTop, B.Covers (A n).shadow :=
  h.shrinks.covers hc hcov

omit [T2Space G] [BorelSpace G] [CompactSpace G] in
lemma eventually_le (m) : ∀ᶠ n in atTop, A n ≤ A m := by
  filter_upwards [h.eventually_covers (h.lsc m) (h.covers m)] with n hn x
  rcases lt_or_ge 0 (A n x) with hx|hx
  · exact (hn _ ((A n).shadow_mem hx)).le
  exact hx.trans ((A m).nonneg _)

omit [BorelSpace G] [CompactSpace G] in
lemma eventually_tsupport {U} (hu : IsOpen U) (hsub : Prod.fst '' S ⊆ U) :
    ∀ᶠ n in atTop, tsupport (A n) ⊆ U := by
  filter_upwards [(h.shrinks.image continuous_fst) U hu hsub] with n hn
  refine subset_trans ?_ hn
  refine closure_minimal ?_ ((A n).isRoof_shadow.compact.image continuous_fst).isClosed
  intro x hx
  exact ⟨_, (A n).shadow_mem (((A n).nonneg x).lt_of_ne hx.symm), rfl⟩

omit [CompactSpace G] in
lemma tendsto_fee {μ} (m) (hm : (A m).fee μ < ⊤) :
    Tendsto (fun n => (A n).fee μ) atTop (𝓝 (h.roof.profile.fee μ)) := by
  refine tendsto_lintegral_filter_of_dominated_convergence' (fun x => ENNReal.ofReal (A m x))
    (.of_forall fun _ => (A _).measurable.ennreal_ofReal.aemeasurable) ?_ hm.ne
      (.of_forall fun x => ENNReal.continuous_ofReal.continuousAt.tendsto.comp (h.pointwise x))
  exact (h.eventually_le m).mono fun _ h => .of_forall fun x => ENNReal.ofReal_le_ofReal (h x)

variable [Group G] [IsTopologicalGroup G]

lemma tendsto_mass :
    Tendsto (fun n => (A n).mass) atTop (𝓝 h.roof.profile.mass) := by
  have hh := h.tendsto_fee (μ := kappa G) 0 (by simp [fee_kappa])
  simpa only [Function.comp_def, fee_kappa, ENNReal.toReal_ofReal (mass_nonneg _)]
    using (ENNReal.tendsto_toReal (by simp [fee_kappa])).comp hh

lemma tendsto : Tendsto A atTop (𝓝 h.roof.profile) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [dist_comm _ h.roof.profile, dist_of_le (h.le _)]
  simpa using h.tendsto_mass.sub_const h.roof.profile.mass

end StrictCover
end OAI.NumberTheory.Langlands.Profile
