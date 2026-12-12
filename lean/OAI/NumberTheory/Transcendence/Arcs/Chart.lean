module

public import OAI.NumberTheory.Transcendence.Arcs.Scene

/-!
# Period charts

* Quotient π and π1: locally isometric; measurable sets; compact lifts.
* `S.IsChart U C` charts open upstairs, convex periods, bilip. These form a basis.
* `S.HasChart x r C`: there is such a chart with room r, both metrics.
  Uniformly on any compact.
* Compact estimates, in particular KZ matrix (`S.ρ`) on compact returns.
* Radial product homeos.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arcs.Scene

open OAI.NumberTheory.Transcendence.SL2 Matrix
open Filter Function Set Topology
open scoped Matrix.Norms.Elementwise

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
variable (S : Scene ι I)

open Metric

/-! ## Quotient -/

section general

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {f : A → B}

lemma compact_lift_of_quotient [WeaklyLocallyCompactSpace A] [T2Space B]
    (hf : IsOpenQuotientMap f) {K} (hK : IsCompact K) :
    ∃ L, IsCompact L ∧ f '' L = K := by
  have h (y : B) : ∃ L, IsCompact L ∧ f '' L ∈ 𝓝 y := by
    obtain ⟨x,rfl⟩ := hf.surjective y
    obtain ⟨L,hL,hx⟩ := exists_compact_mem_nhds x
    exact ⟨_,hL,hf.isOpenMap.image_mem_nhds hx⟩
  choose L hc hL using h
  obtain ⟨s,_,hs⟩ := hK.elim_nhds_subcover _ (fun y _ => hL y)
  refine ⟨(⋃ y ∈ s, L y) ∩ f ⁻¹' K,
    (s.finite_toSet.isCompact_biUnion fun y _ => hc y).inter_right
      (hK.isClosed.preimage hf.continuous),?_⟩
  rw [image_inter_preimage]
  simp only [image_iUnion]
  exact inter_eq_self_of_subset_right hs

lemma local_of_open (hc : Continuous f) (ho : IsOpenMap f)
    (hi : IsLocallyInjective f) : IsLocalHomeomorph f := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro x
  obtain ⟨U,hU,hx,hUi⟩ := hi x
  exact ⟨_,hU.mem_nhds hx,.of_continuous_injective_isOpenMap
    (hc.comp continuous_subtype_val)
    hUi.injective
    (ho.comp hU.isOpenMap_subtype_val)⟩

variable [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
  [MeasurableSpace B] [BorelSpace B]

lemma measurableSet_image_of_local (h : IsLocalHomeomorph f)
    {s} (hs : MeasurableSet s) : MeasurableSet (f '' s) := by
  choose e hx he using h
  obtain ⟨t,ht,hcover⟩ := TopologicalSpace.isOpen_iUnion_countable _
    (fun x => (e x).open_source)
  have : (⋃ x, (e x).source) = univ := eq_univ_of_forall fun x => mem_iUnion.mpr ⟨_,hx x⟩
  rw [← univ_inter s, ← this, ← hcover]
  simp only [iUnion_inter, image_iUnion]
  refine MeasurableSet.biUnion ht (fun x _ => ?_)
  rw [he x, ← Subtype.image_preimage_coe, image_image]
  exact (e x).isOpenEmbedding_restrict.measurableEmbedding.measurableSet_image.mpr
    (hs.preimage measurable_subtype_coe)

lemma measurableSet_preimage_of_local (h : IsLocalHomeomorph f) (hf : Surjective f)
    {s} : MeasurableSet (f ⁻¹' s) ↔ MeasurableSet s := by
  refine ⟨fun hs => ?_, fun hs => hs.preimage h.continuous.measurable⟩
  rw [← image_preimage_eq s hf]
  exact measurableSet_image_of_local h hs

end general

lemma exists_dist_π (x : S.Marked) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U, dist (S.π y) (S.π z) = dist y z := by
  obtain ⟨U,hU,h⟩ := ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self S.Γ x
  obtain ⟨ε,hε,hUε⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨_,ball_mem_nhds x (show 0 < ε/3 by positivity),?_⟩
  intro y hy z hz
  rw [mem_ball] at hy hz
  refine le_antisymm (S.dist_π_le ..) (S.le_dist_π_iff.mpr ?_)
  intro w hw
  by_contra! hn
  obtain ⟨γ,hγ⟩ := S.π_eq.mp hw
  have hzU := hUε (mem_ball.mpr (show dist z x < ε by linarith))
  have hwU := hUε (mem_ball.mpr (show dist w x < ε by
    linarith [dist_triangle w y x, dist_comm w y, dist_triangle y x z, dist_comm z x]))
  have hγ' := S.free γ x (h γ ⟨z,⟨_,hwU,hγ⟩,hzU⟩)
  rw [hγ',one_smul] at hγ
  rw [hγ] at hn
  exact lt_irrefl _ hn

lemma local_π : IsLocalHomeomorph S.π := by
  refine local_of_open S.continuous_π S.isOpenMap_π (fun x => ?_)
  obtain ⟨U,hU,h⟩ := S.exists_dist_π x
  exact ⟨_,isOpen_interior, mem_interior_iff_mem_nhds.mpr hU,
    fun y hy z hz he => dist_eq_zero.mp (by
      rw [← h y (interior_subset hy) z (interior_subset hz),he,dist_self])⟩

lemma compact_lift {K} (hK : IsCompact K) :
    ∃ L, IsCompact L ∧ S.π '' L = K :=
  compact_lift_of_quotient S.isOpenQuotientMap_π hK

lemma measurableSet_image_π {U} (hU : MeasurableSet U) :
    MeasurableSet (S.π '' U) :=
  measurableSet_image_of_local S.local_π hU

lemma measurableSet_π_iff {s} : MeasurableSet s ↔ MeasurableSet (S.π ⁻¹' s) :=
  (measurableSet_preimage_of_local S.local_π S.surjective_π).symm

lemma measurable_π_iff {A : Type*} [MeasurableSpace A] {f : S.Cone → A} :
    Measurable f ↔ Measurable (f ∘ S.π) :=
  ⟨fun h => h.comp S.continuous_π.measurable,
    fun h _ hs => S.measurableSet_π_iff.mpr (h hs)⟩

lemma local_π1 : IsLocalHomeomorph S.π1 := by
  refine local_of_open S.continuous_π1 S.isOpenMap_π1 (fun x => ?_)
  obtain ⟨U,h,hx,hi⟩ := S.local_π.isLocallyInjective x
  exact ⟨_, h.preimage continuous_subtype_val,hx, fun y hy z hz e =>
    Subtype.ext (hi hy hz (congrArg Subtype.val e))⟩

lemma compact_lift1 {K} (hK : IsCompact K) :
    ∃ L, IsCompact L ∧ S.π1 '' L = K :=
  compact_lift_of_quotient S.isOpenQuotientMap_π1 hK

lemma measurableSet_image_π1 {U} (hU : MeasurableSet U) :
    MeasurableSet (S.π1 '' U) :=
  measurableSet_image_of_local S.local_π1 hU

lemma measurableSet_π1_iff {s} : MeasurableSet s ↔ MeasurableSet (S.π1 ⁻¹' s) :=
  (measurableSet_preimage_of_local S.local_π1 S.surjective_π1).symm

lemma measurable_π1_iff {A : Type*} [MeasurableSpace A] {f : S.Space → A} :
    Measurable f ↔ Measurable (f ∘ S.π1) :=
  ⟨fun h => h.comp S.continuous_π1.measurable,
    fun h _ hs => S.measurableSet_π1_iff.mpr (h hs)⟩

/-! ## Charts -/

structure IsChart (U : Set S.Marked) (C : ℝ) : Prop where
  isOpen : IsOpen U
  pos : 1 ≤ C
  convex : Convex ℝ (S.p '' U)
  compact : IsCompact (closure U)
  dist_p_le : ∀ ⦃x⦄, x ∈ U → ∀ ⦃y⦄, y ∈ U → dist (S.p x) (S.p y) ≤ C * dist x y
  dist_le : ∀ ⦃x⦄, x ∈ U → ∀ ⦃y⦄, y ∈ U → dist x y ≤ C * dist (S.p x) (S.p y)
  dist_π : ∀ ⦃x⦄, x ∈ U → ∀ ⦃y⦄, y ∈ U → dist (S.π x) (S.π y) = dist x y

namespace IsChart

variable {S} {U : Set S.Marked} {C : ℝ} (h : S.IsChart U C)
include h

lemma mono {D} (hD : C ≤ D) : S.IsChart U D :=
  { h with
    pos := h.pos.trans hD
    dist_p_le := fun _ hx _ hy =>
      (h.dist_p_le hx hy).trans (mul_le_mul_of_nonneg_right hD dist_nonneg)
    dist_le := fun _ hx _ hy =>
      (h.dist_le hx hy).trans (mul_le_mul_of_nonneg_right hD dist_nonneg) }

lemma injOn : InjOn S.p U := by
  intro x hx y hy e
  apply dist_le_zero.mp
  simpa [e] using h.dist_le hx hy

lemma injOn_pSub : InjOn S.pSub U :=
  fun _ hx _ hy e => h.injOn hx hy (congrArg Subtype.val e)

lemma injOn_π : InjOn S.π U :=
  fun _ hx _ hy e => dist_eq_zero.mp (by rw [← h.dist_π hx hy,e,dist_self])

lemma isOpen_image : IsOpen (S.pSub '' U) := S.local_pSub.isOpenMap _ h.isOpen

lemma embedding : IsOpenEmbedding (U.domRestrict S.pSub) :=
  (S.local_pSub.comp h.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
    |>.isOpenEmbedding_of_injective h.injOn_pSub.injective

lemma embedding_π : IsOpenEmbedding (U.domRestrict S.π) :=
  (S.local_π.comp h.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
    |>.isOpenEmbedding_of_injective h.injOn_π.injective

lemma isPreconnected_iff {T} (hT : T ⊆ U) :
    IsPreconnected T ↔ IsPreconnected (S.p '' T) := by
  have hind : IsInducing (U.domRestrict S.p) :=
    IsInducing.subtypeVal.comp h.embedding.isInducing
  rw [← inter_eq_self_of_subset_right hT, ← Subtype.image_preimage_coe, image_image,
    IsInducing.subtypeVal.isPreconnected_image, ← hind.isPreconnected_image]
  rfl

lemma isPreconnected : IsPreconnected U :=
  (h.isPreconnected_iff Subset.rfl).mpr h.convex.isPreconnected

lemma convex_pSub : Convex ℝ (S.pSub '' U) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
  obtain ⟨z,hz,e⟩ := h.convex (mem_image_of_mem S.p hx) (mem_image_of_mem S.p hy) ha hb hab
  exact ⟨z,hz,Subtype.ext e⟩

variable [Nonempty S.Marked]

def homeo : OpenPartialHomeomorph S.Marked S.V :=
  .ofContinuousOpen (h.injOn_pSub.toPartialEquiv _ _) S.continuous_pSub.continuousOn
    S.local_pSub.isOpenMap h.isOpen

@[simp] lemma homeo_apply (x) : h.homeo x = S.pSub x := rfl
@[simp] lemma homeo_source : h.homeo.source = U := rfl
@[simp] lemma homeo_target : h.homeo.target = S.pSub '' U := rfl

end IsChart

lemma exists_chart_basis {x} {T} (hT : T ∈ 𝓝 x) :
    ∃ U C, S.IsChart U C ∧ x ∈ U ∧ U ⊆ T := by
  obtain ⟨D,hxD,hD⟩ := S.exists_dist_π x
  obtain ⟨A,hxA,C,_,hA⟩ := S.bilip x
  obtain ⟨K,hK,hxK⟩ := exists_compact_mem_nhds x
  obtain ⟨O,hO,hOo,hxO⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (inter_mem hT hxK) (inter_mem hxA hxD))
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp
    (S.local_pSub.isOpenMap.image_mem_nhds (hOo.mem_nhds hxO))
  let U := O ∩ (S.pSub ⁻¹' ball (S.pSub x) r)
  refine ⟨U,max 1 C,⟨hOo.inter (isOpen_ball.preimage S.continuous_pSub), le_max_left ..,?_,
    ?_,?_,?_,fun _ hy _ hz => hD _ (hO hy.1).2.2 _ (hO hz.1).2.2⟩,
    ⟨hxO,mem_ball_self hr⟩, fun _ hy => (hO hy.1).1.1⟩
  · rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ a b ha hb hab
    have hv := convex_ball (S.pSub x) r hy.2 hz.2 ha hb hab
    obtain ⟨v,hvO,e⟩ := h hv
    exact ⟨v, ⟨hvO,by rw [mem_preimage,e]; exact hv⟩, congrArg Subtype.val e⟩
  · exact hK.of_isClosed_subset isClosed_closure
      (closure_minimal (fun _ hy => (hO hy.1).1.2) hK.isClosed)
  · exact fun _ hy _ hz => (hA _ (hO hy.1).2.1 _ (hO hz.1).2.1).1.trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) dist_nonneg)
  · exact fun _ hy _ hz => (hA _ (hO hy.1).2.1 _ (hO hz.1).2.1).2.trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) dist_nonneg)

lemma exists_chart (x) : ∃ U C, S.IsChart U C ∧ x ∈ U := by
  obtain ⟨U,C,h,hx,_⟩ := S.exists_chart_basis (x := x) univ_mem
  exact ⟨_,_,h,hx⟩

lemma eqOn_of_p_eq {A : Type*} [TopologicalSpace A] {T : Set A} {f g : A → S.Marked}
    (h : IsPreconnected T) (hf : ContinuousOn f T) (hg : ContinuousOn g T)
    (he : EqOn (S.p ∘ f) (S.p ∘ g) T) {a} (ha : a ∈ T) (hea : f a = g a) : EqOn f g T :=
  (T2Space.isSeparatedMap S.pSub).eqOn_of_comp_eqOn S.local_pSub.isLocallyInjective
    h hf hg (fun _ hx => Subtype.ext (he hx)) ha hea

variable {S} in
lemma IsChart.continuation {U C} (h : S.IsChart U C) {T}
    (hc : IsPreconnected T) {x} (hx : x ∈ T) (hxU : x ∈ U)
    (hp : ∀ y ∈ T, S.p y ∈ S.p '' U) : T ⊆ U := by
  have : Nonempty S.Marked := ⟨x⟩
  have hm : MapsTo S.pSub T h.homeo.target := by
    intro y hy
    obtain ⟨z,hz,e⟩ := hp y hy
    exact ⟨z,hz,Subtype.ext e⟩
  have he : EqOn (h.homeo.symm ∘ S.pSub) id T :=
    S.eqOn_of_p_eq hc
      (h.homeo.symm.continuousOn.comp S.continuous_pSub.continuousOn hm) continuousOn_id
      (fun y hy => congrArg Subtype.val (h.homeo.right_inv (hm hy))) hx
      (h.homeo.left_inv hxU)
  intro y hy
  change id y ∈ U
  rw [← he hy]
  exact h.homeo.map_target (hm hy)

/-! ## Buffered charts -/

def HasChart (x : S.Marked) (r C : ℝ) : Prop :=
  ∃ U, S.IsChart U C ∧ ball x r ⊆ U ∧
    ∀ v ∈ S.V, dist v (S.p x) < r → v ∈ S.p '' U

namespace HasChart

variable {S} {x y z : S.Marked} {r C : ℝ} (h : S.HasChart x r C)
include h

lemma mono {r' D} (hr : r' ≤ r) (hD : C ≤ D) : S.HasChart x r' D := by
  obtain ⟨U,h,hb,hv⟩ := h
  exact ⟨_,h.mono hD,(ball_subset_ball hr).trans hb,
    fun v h1 h2 => hv v h1 (h2.trans_le hr)⟩

lemma pos : 1 ≤ C := by obtain ⟨U,h,_⟩ := h; exact h.pos

lemma dist_p_le (hy : dist y x < r) (hz : dist z x < r) :
    dist (S.p y) (S.p z) ≤ C * dist y z := by
  obtain ⟨_,h,hb,_⟩ := h
  exact h.dist_p_le (hb hy) (hb hz)

lemma dist_le (hy : dist y x < r) (hz : dist z x < r) :
    dist y z ≤ C * dist (S.p y) (S.p z) := by
  obtain ⟨_,h,hb,_⟩ := h
  exact h.dist_le (hb hy) (hb hz)

lemma dist_π (hy : dist y x < r) (hz : dist z x < r) :
    dist (S.π y) (S.π z) = dist y z := by
  obtain ⟨_,h,hb,_⟩ := h
  exact h.dist_π (hb hy) (hb hz)

lemma injOn : InjOn S.p (ball x r) := by
  obtain ⟨_,h,hb,_⟩ := h
  exact h.injOn.mono hb

lemma injOn_π : InjOn S.π (ball x r) := by
  obtain ⟨_,h,hb,_⟩ := h
  exact h.injOn_π.mono hb

lemma lift {v} (hv : v ∈ S.V) (hr : dist v (S.p x) < r) :
    ∃ y, S.p y = v ∧ dist y x ≤ C * dist v (S.p x) := by
  obtain ⟨U,h,hb,hl⟩ := h
  obtain ⟨y,hy,rfl⟩ := hl v hv hr
  exact ⟨y,rfl,h.dist_le hy (hb (mem_ball_self (dist_nonneg.trans_lt hr)))⟩

lemma continuation {T} (hc : IsPreconnected T) (hx : x ∈ T)
    (hp : ∀ y ∈ T, dist (S.p y) (S.p x) < r) :
    ∀ y ∈ T, dist y x ≤ C * dist (S.p y) (S.p x) := by
  obtain ⟨U,h,hb,hl⟩ := h
  have hxU := hb (mem_ball_self (dist_nonneg.trans_lt (hp _ hx)))
  have hT := h.continuation hc hx hxU (fun y hy => hl _ (S.p_mem y) (hp y hy))
  exact fun y hy => h.dist_le (hT hy) hxU

end HasChart

lemma hasChart_compact {K} (hK : IsCompact K) :
    ∃ r > 0, ∃ C, 1 ≤ C ∧ ∀ x ∈ K, S.HasChart x r C := by
  refine hK.induction_on (p := fun K => ∃ r > 0, ∃ C, 1 ≤ C ∧ ∀ x ∈ K, S.HasChart x r C) ?_ ?_ ?_ ?_
  · exact ⟨1,zero_lt_one,1,le_rfl,by simp⟩
  · rintro s t h ⟨_,hr,_,hC,ht⟩
    exact ⟨_,hr,_,hC,fun x hx => ht x (h hx)⟩
  · rintro s t ⟨_,hr,_,hC,hs⟩ ⟨_,hr',D,_,ht⟩
    refine ⟨_,lt_min hr hr',_,hC.trans (le_max_left _ D),?_⟩
    rintro x (hx|hx)
    · exact (hs x hx).mono (min_le_left ..) (le_max_left ..)
    · exact (ht x hx).mono (min_le_right ..) (le_max_right ..)
  · intro x _
    obtain ⟨U,C,h,hx⟩ := S.exists_chart x
    obtain ⟨a,ha,hb⟩ := Metric.isOpen_iff.mp h.isOpen x hx
    obtain ⟨b,hb',hi⟩ := Metric.isOpen_iff.mp h.isOpen_image _ (mem_image_of_mem _ hx)
    refine ⟨_,mem_nhdsWithin_of_mem_nhds (inter_mem (ball_mem_nhds x (half_pos ha))
      (S.continuous_p.continuousAt (ball_mem_nhds (S.p x) (half_pos hb')))),
      _,lt_min (half_pos ha) (half_pos hb'),_,h.pos,?_⟩
    rintro y ⟨hy,hpy⟩
    refine ⟨_,h,?_,?_⟩
    · intro z hz
      exact hb ((dist_triangle z y x).trans_lt ((add_lt_add
        ((mem_ball.mp hz).trans_le (min_le_left ..)) (mem_ball.mp hy)).trans_eq
          (add_halves _)))
    · intro v hv hv'
      obtain ⟨z,hz,e⟩ := hi (a := ⟨v,hv⟩) ((dist_triangle v (S.p y) (S.p x)).trans_lt
        ((add_lt_add (hv'.trans_le (min_le_right ..)) (mem_ball.mp hpy)).trans_eq
          (add_halves _)))
      exact ⟨z,hz,congrArg Subtype.val e⟩

/-! ## Compact estimates -/

section homogeneous

variable {A E : Type*} [TopologicalSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {K : Set A}

/-- Uniform comparison of two parameterized homogeneous functions. -/
lemma compact_homogeneous_le (hK : IsCompact K) (f g : A → E → ℝ)
    (hf : ContinuousOn (uncurry f) (K ×ˢ univ))
    (hg : ContinuousOn (uncurry g) (K ×ˢ univ))
    (hfs : ∀ x ∈ K, ∀ t ≥ (0:ℝ), ∀ u, f x (t • u) = t * f x u)
    (hgs : ∀ x ∈ K, ∀ t ≥ (0:ℝ), ∀ u, g x (t • u) = t * g x u)
    (hgp : ∀ x ∈ K, ∀ u, u ≠ 0 → 0 < g x u) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ u, f x u ≤ C * g x u := by
  have sub : K ×ˢ sphere (0:E) 1 ⊆ K ×ˢ univ := prod_mono Subset.rfl (subset_univ _)
  obtain ⟨C,hC⟩ := (hK.prod (isCompact_sphere _ _)).exists_bound_of_continuousOn
    ((hf.mono sub).div (hg.mono sub)
      (fun _ h => (hgp _ h.1 _ (Metric.ne_of_mem_sphere h.2 one_ne_zero)).ne'))
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left ..), fun x hx u => ?_⟩
  obtain rfl|hu := eq_or_ne u 0
  · rw [← zero_smul ℝ (0:E), hfs _ hx 0 le_rfl,hgs _ hx 0 le_rfl]
    simp
  · have hn := norm_pos_iff.mpr hu
    let v := ‖u‖⁻¹ • u
    have hv : v ∈ sphere (0:E) 1 := by simp [v,norm_smul,hn.ne']
    have h : f x v ≤ C * g x v :=
      (div_le_iff₀ (hgp x hx _ (Metric.ne_of_mem_sphere hv one_ne_zero))).mp
        ((le_abs_self _).trans (hC (x,v) ⟨hx,hv⟩))
    rw [show u = ‖u‖ • v from (smul_inv_smul₀ hn.ne' u).symm, hfs _ hx _ hn.le,
      hgs _ hx _ hn.le, ← mul_left_comm ‖u‖]
    exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right
      (le_max_right ..) (hgp x hx _ (Metric.ne_of_mem_sphere hv one_ne_zero)).le)) hn.le

lemma compact_homogeneous_bound (hK : IsCompact K) (f : A → E → ℝ)
    (hf : ContinuousOn (uncurry f) (K ×ˢ univ))
    (hfs : ∀ x ∈ K, ∀ t ≥ (0:ℝ), ∀ u, f x (t • u) = t * f x u) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ u, f x u ≤ C * ‖u‖ :=
  compact_homogeneous_le hK f (fun _ => norm) hf continuous_snd.norm.continuousOn hfs
    (fun _ _ t ht u => by rw [norm_smul,Real.norm_of_nonneg ht])
    (fun _ _ _ => norm_pos_iff.mpr)

lemma compact_homogeneous_equiv (hK : IsCompact K) (f : A → E → ℝ)
    (hf : ContinuousOn (uncurry f) (K ×ˢ univ))
    (hfs : ∀ x ∈ K, ∀ t ≥ (0:ℝ), ∀ u, f x (t • u) = t * f x u)
    (hfp : ∀ x ∈ K, ∀ u, u ≠ 0 → 0 < f x u) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ u, f x u ≤ C * ‖u‖ ∧ ‖u‖ ≤ C * f x u := by
  obtain ⟨C,hC,a⟩ := compact_homogeneous_bound hK f hf hfs
  obtain ⟨D,hD,b⟩ := compact_homogeneous_le hK (fun _ => norm) f
    continuous_snd.norm.continuousOn hf
    (fun _ _ t ht u => by rw [norm_smul,Real.norm_of_nonneg ht]) hfs hfp
  refine ⟨max C D, hC.trans_le (le_max_left ..), fun x hx u => ?_⟩
  have hp : 0 ≤ f x u := nonneg_of_mul_nonneg_right ((norm_nonneg u).trans (b x hx u)) hD
  exact ⟨(a x hx u).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _)),
    (b x hx u).trans (mul_le_mul_of_nonneg_right (le_max_right ..) hp)⟩

end homogeneous

section seminorm

variable {A E : Type*} [TopologicalSpace A] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [ProperSpace E] {K : Set A}

/-- Special case, complex seminorms. -/
lemma compact_seminorm_equiv (hK : IsCompact K) (f : A → Seminorm ℂ E)
    (hf : ContinuousOn (fun z => f z.1 z.2) (K ×ˢ univ))
    (hfp : ∀ x ∈ K, ∀ u, u ≠ 0 → 0 < f x u) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ u, f x u ≤ C * ‖u‖ ∧ ‖u‖ ≤ C * f x u := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  refine compact_homogeneous_equiv hK _ hf (fun x _ t ht u => ?_) hfp
  change f x ((t : ℂ) • u) = _
  rw [map_smul_eq_mul,Complex.norm_real,Real.norm_of_nonneg ht]

end seminorm

lemma compact_agy {K} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ u, S.agy x u ≤ C * ‖u‖ ∧ ‖u‖ ≤ C * S.agy x u :=
  compact_seminorm_equiv hK S.agy S.continuous_agy.continuousOn (fun x _ _ => S.agy_pos x)

lemma compact_mulVec {K : Set S.Marked} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ (g : G) (γ : S.Γ), γ • g • x ∈ K → ∀ u,
      ‖S.ρ γ *ᵥ u‖ ≤ C * stretch g * ‖u‖ := by
  obtain ⟨B,hB,h⟩ := S.compact_agy hK
  refine ⟨B^2, pow_pos hB _, fun x hx g γ hy u => (h _ hy _).2.trans ?_⟩
  rw [agy_deck,show B^2 * stretch g * ‖u‖ = B * (stretch g * (B * ‖u‖)) by ring]
  exact mul_le_mul_of_nonneg_left ((S.agy_stretch g x u).trans
    (mul_le_mul_of_nonneg_left (h x hx u).1 (stretch_pos g).le)) hB.le

lemma compact_ρ {K : Set S.Marked} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ (g : G) (γ : S.Γ), γ • g • x ∈ K →
      ‖S.ρ γ‖ ≤ C * stretch g ∧ ‖S.ρ γ⁻¹‖ ≤ C * stretch g := by
  obtain ⟨C,hC,h⟩ := S.compact_mulVec hK
  have aux (x : S.Marked) (hx : x ∈ K) (g : G) (γ : S.Γ) (hy : γ • g • x ∈ K) :
      ‖S.ρ γ‖ ≤ C * stretch g := by
    rw [Matrix.norm_le_iff (mul_pos hC (stretch_pos _)).le]
    intro i j
    apply (norm_le_pi_norm ((S.ρ γ).col j) i).trans
    simpa only [mulVec_single_one,Pi.norm_single,norm_one,mul_one] using
      h x hx g γ hy (Pi.single j 1)
  refine ⟨C,hC,fun x hx g γ hy => ⟨aux x hx g γ hy,?_⟩⟩
  rw [← stretch_inv]
  apply aux _ hy
  rw [smul_comm g⁻¹ γ,inv_smul_smul,inv_smul_smul]
  exact hx

lemma compact_mulVec1 {K : Set S.Marked1} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ (g : G) (γ : S.Γ), γ • g • x ∈ K → ∀ u,
      ‖S.ρ γ *ᵥ u‖ ≤ C * stretch g * ‖u‖ := by
  obtain ⟨C,hC,h⟩ := S.compact_mulVec (hK.image continuous_subtype_val)
  exact ⟨C,hC,fun x hx g γ hy => h x ⟨x,hx,rfl⟩ g γ ⟨_,hy,rfl⟩⟩

lemma compact_ρ1 {K : Set S.Marked1} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ (g : G) (γ : S.Γ), γ • g • x ∈ K →
      ‖S.ρ γ‖ ≤ C * stretch g ∧ ‖S.ρ γ⁻¹‖ ≤ C * stretch g := by
  obtain ⟨C,hC,h⟩ := S.compact_ρ (hK.image continuous_subtype_val)
  exact ⟨C,hC,fun x hx g γ hy => h x ⟨x,hx,rfl⟩ g γ ⟨_,hy,rfl⟩⟩

/-! ## Radial product -/

def polar : S.Marked ≃ₜ S.Marked1 × (I → Radius) where
  toFun x := (S.unit x,S.radius x)
  invFun xr := xr.2 • (xr.1 : S.Marked)
  left_inv := radius_unit S
  right_inv xr := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp] lemma polar_apply (x) : S.polar x = (S.unit x,S.radius x) := rfl
@[simp] lemma polar_symm_apply (xr) :
    S.polar.symm xr = xr.2 • (xr.1 : S.Marked) := rfl

def polarQ : S.Cone ≃ₜ S.Space × (I → Radius) where
  toFun x := (S.unitQ x,S.radiusQ x)
  invFun xr := xr.2 • (xr.1 : S.Cone)
  left_inv := radiusQ_unitQ S
  right_inv xr := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp] lemma polarQ_apply (x) : S.polarQ x = (S.unitQ x,S.radiusQ x) := rfl
@[simp] lemma polarQ_symm_apply (xr) :
    S.polarQ.symm xr = xr.2 • (xr.1 : S.Cone) := rfl

lemma isOpenQuotientMap_unit : IsOpenQuotientMap S.unit :=
  ⟨S.surjective_unit,S.continuous_unit,isOpenMap_fst.comp S.polar.isOpenMap⟩

lemma isOpenQuotientMap_unitQ : IsOpenQuotientMap S.unitQ :=
  ⟨S.surjective_unitQ,S.continuous_unitQ,isOpenMap_fst.comp S.polarQ.isOpenMap⟩

instance [ConnectedSpace S.Marked] : ConnectedSpace S.Marked1 :=
  S.surjective_unit.connectedSpace S.continuous_unit

instance [ConnectedSpace S.Marked] : ConnectedSpace S.Cone :=
  S.surjective_π.connectedSpace S.continuous_π

instance [ConnectedSpace S.Cone] : ConnectedSpace S.Space :=
  S.surjective_unitQ.connectedSpace S.continuous_unitQ

end OAI.NumberTheory.Transcendence.Arcs.Scene
