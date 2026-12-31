module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Native

/-!
# Time masks for profiles
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric

open TimeGroup _root_.MeasureTheory Set

variable {K : Type} [TopologicalSpace K] [MeasurableSpace K]

theorem inf_restrict (p q : Profile K) {s : Set (TimeGroup K)} (hs : MeasurableSet s) :
    p ⊓ q.restrict hs = (p ⊓ q).restrict hs := by
  ext z
  by_cases hz : z ∈ s <;> simp [hz, p.nonneg_apply]

theorem restrict_inf_compl (p : Profile K) {s : Set (TimeGroup K)} (hs : MeasurableSet s) :
    p.restrict hs ⊓ p.restrict hs.compl = 0 := by
  ext z
  by_cases hz : z ∈ s <;> simp [hz, indicator, p.nonneg_apply]

theorem restrict_sup_compl (p : Profile K) {s : Set (TimeGroup K)} (hs : MeasurableSet s) :
    p.restrict hs ⊔ p.restrict hs.compl = p := by
  ext z
  by_cases hz : z ∈ s <;> simp [hz, indicator, p.nonneg_apply]

variable [BorelSpace K]

theorem measurable_gt (t : ℝ) : MeasurableSet {z : TimeGroup K | t < scale z} :=
  measurableSet_lt measurable_const (by fun_prop)

abbrev hot (p : Profile K) (t : ℝ) : Profile K :=
  p.restrict (measurable_gt t)

theorem hot_anti (p : Profile K) : Antitone (hot p) := by
  intro a b h z
  simp [hot, indicator]
  split
  · rw [ite_eq_left (h.trans_lt ‹_›)]
  · split
    · exact p.nonneg_apply z
    · rfl

theorem hot_tail (p : Profile K) : ∃ C : ℝ, ∀ t ≥ C, hot p t = 0 := by
  obtain ⟨C,h⟩ := (p.hasCompactSupport.image (show Continuous (@scale K) by fun_prop)).bddAbove
  refine ⟨C,fun t ht => ?_⟩
  ext z
  simp [hot, indicator]
  intro hz
  by_contra k
  exact hz.not_ge ((h (mem_image_of_mem _ (subset_closure k))).trans ht)

variable [Group K] [IsTopologicalGroup K] [CompactSpace K]

set_option backward.isDefEq.respectTransparency.types false in
theorem hot_inflate (q : LieQuotient K) (p : Profile q.G) (t : ℝ) :
    hot (inflate q p) t = inflate q (hot p t) := by
  ext z
  simp [hot, indicator, inflate, Profile.pull_apply]

theorem moment_cake (p : Profile K) :
    (∫ t in Ioi (0 : ℝ), (hot p t).mass) = p.moment := by
  have ht (z) : (fun t => hot p t z) = (Iio (scale z)).indicator (fun _ => p z) := by
    ext t
    simp [hot, indicator]
  have h (z) : (∫ t in Ioi (0 : ℝ), hot p t z) = p.weight 1 z := by
    rw [ht, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, setIntegral_const,
      Real.volume_real_Ioo, sub_zero, max_eq_left (scale_pos z).le, smul_eq_mul,
      Profile.weight_apply, one_mul]
    rfl
  rw [Profile.moment_eq_mass_weight]
  unfold Profile.mass
  simp_rw [← h]
  symm
  apply integral_integral_swap
  have m : Measurable (Function.uncurry (fun z t => hot p t z)) := by
    simp only [hot,Profile.coe_restrict,indicator,mem_ofPred]
    exact Measurable.ite (measurableSet_lt measurable_snd (by fun_prop))
      (p.measurable.comp measurable_fst) measurable_const
  rw [integrable_prod_iff m.aestronglyMeasurable]
  simp only [Function.uncurry, Real.norm_eq_abs, abs_of_nonneg (Profile.nonneg_apply ..), h]
  refine ⟨Filter.Eventually.of_forall fun z => ?_, (p.weight 1).integrable⟩
  change IntegrableOn _ _ _
  rw [ht, integrableOn_indicator_iff measurableSet_Iio, inter_comm, Ioi_inter_Iio]
  exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric
