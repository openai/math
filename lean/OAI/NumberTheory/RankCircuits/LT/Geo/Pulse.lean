module

public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open MeasureTheory MeasureTheory.Measure Filter Topology Set
open scoped ENNReal

variable {X Y Z : Type}
  [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y]
  [TopologicalSpace Z] [MeasurableSpace Z]

/-- Jacobian on one chart. -/
structure Tide (μ : Measure X) (ν : Measure Y) (e : OpenPartialHomeomorph X Y)
    (j : X → ℝ) : Prop where
  pos : ∀ x ∈ e.source, 0 < j x
  cont : ContinuousOn j e.source
  image : ∀ {s}, MeasurableSet s → s ⊆ e.source →
    ν (e '' s) = ∫⁻ x in s, ENNReal.ofReal (j x) ∂μ

/-- Change of variables near a point, with given Jacobian value there. -/
def Pulse (μ : Measure X) (ν : Measure Y) (f : X → Y) (x : X) (r : ℝ) : Prop :=
  ∃ (e : OpenPartialHomeomorph X Y) (j : X → ℝ),
    Tide μ ν e j ∧ x ∈ e.source ∧ j x = r ∧ EqOn f e e.source

variable {μ : Measure X} {ν : Measure Y} {ξ : Measure Z}
  {e : OpenPartialHomeomorph X Y} {j : X → ℝ}

theorem Tide.restr (h : Tide μ ν e j) (s : Set X) :
    Tide μ ν (e.restr s) j :=
  ⟨fun x hx => h.pos x hx.1, h.cont.mono inter_subset_left,
    fun hs hsub => h.image hs (hsub.trans inter_subset_left)⟩

section
variable [BorelSpace X] [BorelSpace Y]

theorem tide_image_measurable {s} (hs : MeasurableSet s) (hsub : s ⊆ e.source) :
    MeasurableSet (e '' s) := by
  have h := e.isOpenEmbedding_restrict.measurableEmbedding.measurableSet_image'
    (hs.preimage (measurable_subtype_coe (p := (· ∈ e.source))))
  rwa [Set.domRestrict_eq, image_comp, Subtype.image_preimage_coe, inter_eq_self_of_subset_right hsub] at h

private theorem Tide.map_symm (h : Tide μ ν e j) {s} (hs : MeasurableSet s) (hsub : s ⊆ e.source) :
    Measure.map e.symm (ν.restrict (e '' s)) =
      (μ.restrict s).withDensity fun x => ENNReal.ofReal (j x) := by
  have ms := tide_image_measurable hs hsub
  ext t ht
  rw [withDensity_apply _ ht, restrict_restrict ht, ← h.image (ht.inter hs)
      (inter_subset_right.trans hsub), map_apply_of_aemeasurable _ ht, restrict_apply' ms]
  · congr 1
    ext y
    constructor
    · rintro ⟨hy, x, hx, rfl⟩
      exact ⟨x, ⟨by simpa [e.left_inv (hsub hx)] using hy, hx⟩, rfl⟩
    · rintro ⟨x, ⟨ht',hx⟩, rfl⟩
      simp [e.left_inv (hsub hx), ht', mem_image_of_mem _ hx]
  · exact (e.continuousOn_symm.mono ((image_mono hsub).trans e.image_source_subset)).aemeasurable ms

theorem Tide.map (h : Tide μ ν e j) {s} (hs : MeasurableSet s) (hsub : s ⊆ e.source) :
    Measure.map e ((μ.restrict s).withDensity fun x => ENNReal.ofReal (j x)) =
      ν.restrict (e '' s) := by
  rw [← h.map_symm hs hsub, AEMeasurable.map_map_of_aemeasurable]
  · nth_rw 2 [← Measure.map_id (μ := ν.restrict (e '' s))]
    exact map_congr <| (ae_restrict_mem (tide_image_measurable hs hsub)).mono
      fun y hy => e.right_inv ((image_mono hsub).trans e.image_source_subset hy)
  · rw [h.map_symm hs hsub]
    exact ((e.continuousOn.mono hsub).aemeasurable hs).mono_ac (withDensity_absolutelyContinuous ..)
  · exact (e.continuousOn_symm.mono ((image_mono hsub).trans e.image_source_subset)).aemeasurable
      (tide_image_measurable hs hsub)

theorem Tide.lint (h : Tide μ ν e j) {s} (hs : MeasurableSet s) (hsub : s ⊆ e.source)
    {g : Y → ℝ≥0∞} (hg : ContinuousOn g (e '' s)) :
    ∫⁻ y in e '' s, g y ∂ν = ∫⁻ x in s, ENNReal.ofReal (j x) * g (e x) ∂μ := by
  rw [← h.map hs hsub, lintegral_map']
  · exact lintegral_withDensity_eq_lintegral_mul₀
      ((h.cont.mono hsub).aemeasurable hs).ennreal_ofReal
      ((hg.comp (e.continuousOn.mono hsub) (mapsTo_image _ _)).aemeasurable hs)
  · rw [h.map hs hsub]
    exact hg.aemeasurable (tide_image_measurable hs hsub)
  · exact ((e.continuousOn.mono hsub).aemeasurable hs).mono_ac (withDensity_absolutelyContinuous ..)

theorem Tide.integral (h : Tide μ ν e j) {g : Y → ℂ} (hg : Continuous g) :
    ∫ y in e.target, g y ∂ν = ∫ x in e.source, (j x : ℂ) * g (e x) ∂μ := by
  have hs := e.open_source.measurableSet
  rw [← e.image_source_eq_target, ← h.map hs subset_rfl, integral_map,
    integral_withDensity_eq_integral_toReal_smul₀ (h.cont.aemeasurable hs).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  · refine setIntegral_congr_fun hs fun x hx => ?_
    rw [ENNReal.toReal_ofReal (h.pos _ hx).le, Complex.real_smul]
  · exact (e.continuousOn.aemeasurable hs).mono_ac (withDensity_absolutelyContinuous ..)
  · exact hg.aestronglyMeasurable

theorem Tide.trans (h : Tide μ ν e j) {e' : OpenPartialHomeomorph Y Z} {k}
    (h' : Tide ν ξ e' k) :
    Tide μ ξ (e.trans e') (fun x => j x * k (e x)) where
  pos _ hx := mul_pos (h.pos _ hx.1) (h'.pos _ hx.2)
  cont := (h.cont.mono inter_subset_left).mul (h'.cont.comp (e.continuousOn.mono inter_subset_left)
    fun _ hx => hx.2)
  image {s} hs hsub := by
    have sl : s ⊆ e.source := hsub.trans inter_subset_left
    have sr : e '' s ⊆ e'.source := image_subset_iff.mpr (hsub.trans inter_subset_right)
    rw [OpenPartialHomeomorph.coe_trans, image_comp, h'.image (tide_image_measurable hs sl) sr,
      h.lint hs sl]
    exact setLIntegral_congr_fun hs (fun x hx => (ENNReal.ofReal_mul (h.pos x (sl hx)).le).symm)
    exact ENNReal.continuous_ofReal.comp_continuousOn (h'.cont.mono sr)

theorem Tide.symm (h : Tide μ ν e j) :
    Tide ν μ e.symm (fun y => (j (e.symm y))⁻¹) := by
  have pj (y) (hy : y ∈ e.symm.source) : 0 < j (e.symm y) := h.pos _ (e.map_target hy)
  have cj : ContinuousOn (fun y => (j (e.symm y))⁻¹) e.symm.source :=
    (h.cont.comp e.continuousOn_symm e.mapsTo_symm).inv₀ (fun y hy => (pj _ hy).ne')
  refine ⟨fun y hy => inv_pos.mpr (pj _ hy), cj, ?_⟩
  intro t ht hsub
  have ms := tide_image_measurable ht hsub
  have ss : e.symm '' t ⊆ e.source := (image_mono hsub).trans e.symm.image_source_subset
  have eq : e '' (e.symm '' t) = t := by
    rw [← image_comp]
    exact (EqOn.image_eq (show EqOn (e ∘ e.symm) id t from e.rightInvOn.mono hsub)).trans (image_id _)
  conv_rhs => rw [← eq]
  rw [h.lint ms ss, ← setLIntegral_one]
  · refine setLIntegral_congr_fun ms (fun x hx => ?_)
    rw [e.left_inv (ss hx), ← ENNReal.ofReal_mul (h.pos x (ss hx)).le,
      mul_inv_cancel₀ (h.pos x (ss hx)).ne', ENNReal.ofReal_one]
  · rw [eq]
    exact ENNReal.continuous_ofReal.comp_continuousOn (cj.mono hsub)

end

variable {f : X → Y} {x : X} {r : ℝ}

theorem Pulse.unique [BorelSpace X] [SigmaFinite μ] [μ.IsOpenPosMeasure]
    (h : Pulse μ ν f x r) {r'} (h' : Pulse μ ν f x r') : r = r' := by
  obtain ⟨e,j,h,hx,rfl,he⟩ := h
  obtain ⟨d,k,h',hx',rfl,hd⟩ := h'
  refine (ENNReal.ofReal_eq_ofReal_iff (h.pos _ hx).le (h'.pos _ hx').le).mp ?_
  have ms := e.open_source.inter d.open_source
  have cj := ENNReal.continuous_ofReal.comp_continuousOn
    (h.cont.mono (inter_subset_left (t := d.source)))
  have ck := ENNReal.continuous_ofReal.comp_continuousOn
    (h'.cont.mono (inter_subset_right (s := e.source)))
  refine Measure.eqOn_of_ae_eq (μ := μ) ?_ cj ck (by rw [ms.interior_eq]; exact subset_closure)
    (show x ∈ _ from ⟨hx,hx'⟩)
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀ (cj.aemeasurable ms.measurableSet)
    (ck.aemeasurable ms.measurableSet) ?_
  intro t ht _
  have m := ht.inter ms.measurableSet
  simp only [Function.comp_apply]
  rw [restrict_restrict ht,
    ← h.image m (inter_subset_right.trans inter_subset_left),
    ← h'.image m (inter_subset_right.trans inter_subset_right)]
  exact congrArg ν (EqOn.image_eq (fun _ hy => (he hy.2.1).symm.trans (hd hy.2.2)))

theorem Pulse.pos (h : Pulse μ ν f x r) : 0 < r := by
  obtain ⟨_,_,h,hx,rfl,_⟩ := h
  exact h.pos x hx

theorem Pulse.small (h : Pulse μ ν f x r) {s : Set X} (hs : s ∈ 𝓝 x) :
    ∃ (e : OpenPartialHomeomorph X Y) (j : X → ℝ),
      Tide μ ν e j ∧ x ∈ e.source ∧ j x = r ∧ EqOn f e e.source ∧ e.source ⊆ s := by
  obtain ⟨e,j,h,hx,rfl,he⟩ := h
  exact ⟨_,_,h.restr s,⟨hx,mem_interior_iff_mem_nhds.mpr hs⟩,rfl,he.mono inter_subset_left,
    inter_subset_right.trans interior_subset⟩

theorem Pulse.congr (h : Pulse μ ν f x r) {g} (he : g =ᶠ[𝓝 x] f) :
    Pulse μ ν g x r := by
  obtain ⟨e,j,ht,hx,rfl,hf,hsub⟩ := h.small he
  exact ⟨e,j,ht,hx,rfl,(show EqOn g f _ from fun _ hy => hsub hy).trans hf⟩

theorem Pulse.trans [BorelSpace X] [BorelSpace Y] (h : Pulse μ ν f x r)
    {g t} (h' : Pulse ν ξ g (f x) t) : Pulse μ ξ (g ∘ f) x (r*t) := by
  obtain ⟨e,_,h,hx,rfl,hf⟩ := h
  rw [hf hx] at h'
  obtain ⟨d,_,h',hx',rfl,hg⟩ := h'
  exact ⟨_,_,h.trans h', ⟨hx,hx'⟩,rfl,fun y hy => (congrArg g (hf hy.1)).trans (hg hy.2)⟩

theorem Pulse.smul (h : Pulse μ ν f x r) (c : ℝ≥0∞) :
    Pulse (c • μ) (c • ν) f x r := by
  obtain ⟨e,j,h,hx,rfl,hf⟩ := h
  refine ⟨e,j,⟨h.pos,h.cont,?_⟩,hx,rfl,hf⟩
  intro s hs hsub
  rw [restrict_smul, lintegral_smul_measure, Measure.smul_apply, h.image hs hsub]

theorem Pulse.continuousAt (h : Pulse μ ν f x r) : ContinuousAt f x := by
  obtain ⟨e,_,_,hx,_,hf⟩ := h
  exact (e.continuousAt hx).congr (hf.symm.eventuallyEq_of_mem (e.open_source.mem_nhds hx))

theorem Tide.of_gen [BorelSpace X] [BorelSpace Y] {C : Set (Set X)}
    (hj : ∀ x ∈ e.source, 0 < j x) (hc : ContinuousOn j e.source)
    (hf : ν e.target < ∞)
    (hg : ‹MeasurableSpace X› = MeasurableSpace.generateFrom C) (hp : IsPiSystem C)
    (hj' : ∀ s, s ∈ C ∨ s = univ →
      ν (e '' (e.source ∩ s)) = ∫⁻ x in e.source ∩ s, ENNReal.ofReal (j x) ∂μ) :
    Tide μ ν e j := by
  let lhs := Measure.map e.symm (ν.restrict e.target)
  let rhs := (μ.restrict e.source).withDensity fun x => ENNReal.ofReal (j x)
  have iff' (s : Set X) (hs : MeasurableSet s) :
      lhs s = rhs s ↔ ν (e '' (e.source ∩ s)) =
        ∫⁻ x in e.source ∩ s, ENNReal.ofReal (j x) ∂μ := by
    unfold lhs rhs
    rw [e.image_source_inter_eq', map_apply_of_aemeasurable
        (e.continuousOn_symm.aemeasurable e.open_target.measurableSet) hs,
      restrict_apply' e.open_target.measurableSet, withDensity_apply _ hs,
      restrict_restrict hs, inter_comm _ e.target, inter_comm _ e.source]
  have : IsFiniteMeasure (ν.restrict e.target) := ⟨by rwa [restrict_apply_univ]⟩
  have eq : lhs = rhs := by
    refine ext_of_generate_finite C hg hp ?_ ((iff' _ MeasurableSet.univ).mpr (hj' _ (.inr rfl)))
    intro s hs
    exact (iff' s (by rw [hg]; exact MeasurableSpace.measurableSet_generateFrom hs)).mpr
      (hj' s (.inl hs))
  refine ⟨hj,hc,?_⟩
  intro s hs hsub
  simpa only [inter_eq_self_of_subset_right hsub] using (iff' s hs).mp (by rw [eq])

section pi
variable {ι : Type} [Fintype ι] {A B : ι → Type}
  [∀ i, TopologicalSpace (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)]
  [∀ i, SecondCountableTopology (A i)]
  [∀ i, TopologicalSpace (B i)] [∀ i, MeasurableSpace (B i)] [∀ i, BorelSpace (B i)]
  [∀ i, SecondCountableTopology (B i)]
  {α : ∀ i, Measure (A i)} {β : ∀ i, Measure (B i)}
  [∀ i, SigmaFinite (α i)] [∀ i, SigmaFinite (β i)]

private theorem Tide.pi {d : ∀ i, OpenPartialHomeomorph (A i) (B i)} {k : ∀ i, A i → ℝ}
    (h : ∀ i, Tide (α i) (β i) (d i) (k i)) (hf : ∀ i, β i (d i).target < ∞) :
    Tide (Measure.pi α) (Measure.pi β) (.pi d) (fun x => ∏ i, k i (x i)) := by
  refine Tide.of_gen ?_ ?_ ?_ generateFrom_pi.symm isPiSystem_pi ?_
  · intro x hx
    exact Finset.prod_pos fun i _ => (h i).pos _ (hx i trivial)
  · exact continuousOn_finsetProd _ fun i _ => (h i).cont.comp
      (continuous_apply i).continuousOn (fun x hx => hx i trivial)
  · change Measure.pi β (univ.pi (fun i => (d i).target)) < ∞
    rw [pi_pi]
    exact ENNReal.prod_lt_top (fun i _ => hf i)
  intro s hs
  obtain ⟨S,ms,rfl⟩ : ∃ S, (∀ i, MeasurableSet (S i)) ∧ univ.pi S = s := by
    rcases hs with ⟨S,hS,rfl⟩ | rfl
    · exact ⟨S,mem_univ_pi.mp hS,rfl⟩
    exact ⟨_,fun _ => MeasurableSet.univ,pi_univ _⟩
  let T i := (d i).source ∩ S i
  have m (i) : MeasurableSet (T i) := (d i).open_source.measurableSet.inter (ms i)
  have p (i) : 0 ≤ᵐ[(α i).restrict (T i)] k i := by
    exact (ae_restrict_mem (m i)).mono fun x hx => ((h i).pos _ hx.1).le
  have hint (i) : Integrable (k i) ((α i).restrict (T i)) := by
    refine ⟨(((h i).cont.mono inter_subset_left).aemeasurable (m i)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (p i), ← (h i).image (m i) inter_subset_left]
    exact (measure_mono ((image_mono inter_subset_left).trans (d i).image_source_subset)).trans_lt (hf i)
  rw [show (OpenPartialHomeomorph.pi d).source ∩ univ.pi S = univ.pi T
        from (pi_inter_distrib ..).symm,
    show (OpenPartialHomeomorph.pi d) '' univ.pi T = _ from
      piMap_image_univ_pi (fun i => ⇑(d i)) T,
    pi_pi, restrict_pi_pi, ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod_dep hint),
    integral_fintype_prod_eq_prod k,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg_of_ae (p i))]
  · exact Finset.prod_congr rfl fun i _ =>
      ((h i).image (m i) inter_subset_left).trans
        (ofReal_integral_eq_lintegral_ofReal (hint i) (p i)).symm
  · rw [← restrict_pi_pi]
    exact (ae_restrict_mem (MeasurableSet.univ_pi m)).mono fun x hx =>
      Finset.prod_nonneg fun i _ => ((h i).pos _ (hx i trivial).1).le

theorem Pulse.pi [∀ i, IsLocallyFiniteMeasure (β i)]
    {g : ∀ i, A i → B i} {y : ∀ i, A i} {t : ι → ℝ}
    (h : ∀ i, Pulse (α i) (β i) (g i) (y i) (t i)) :
    Pulse (Measure.pi α) (Measure.pi β) (fun x i => g i (x i)) y (∏ i, t i) := by
  choose s hs sf using fun i => (β i).finiteAt_nhds (g i (y i))
  choose d k hdk hy ht hg hsub using fun i => (h i).small ((h i).continuousAt (hs i))
  have hf (i) : β i (d i).target < ∞ := by
    rw [← (d i).image_source_eq_target, ← (hg i).image_eq]
    exact (measure_mono (image_subset_iff.mpr (hsub i))).trans_lt (sf i)
  exact ⟨_,_,Tide.pi hdk hf, mem_univ_pi.mpr hy,
    Finset.prod_congr rfl (fun i _ => ht i), fun _ hx => funext fun i => hg i (hx i trivial)⟩

end pi

end OAI.NumberTheory.RankCircuits.LT.Geo
